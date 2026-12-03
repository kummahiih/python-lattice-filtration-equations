"""Candidate gated MDL measurement over ordered proof records.

Review evidence here is a release gate, not a machine proof of equivalence.
The caller supplies four independently assembled packets from a reviewed
snapshot; these helpers do not score repository drafts automatically.
"""
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
import json
import re
from unicodedata import unidata_version

from .mdl_codec import MAGIC, _read_u, decode, encode
from .mdl_records import RECORD_VERSION, Record, packet_sections

LANES = ("original", "conventional", "category", "hybrid")
DIGEST = re.compile(r"[0-9a-f]{64}\Z")
COMMIT = re.compile(r"[0-9a-f]{40}\Z")


@dataclass(frozen=True)
class Review:
    target: str
    reviewer: str
    source_span: str
    lane_evidence: tuple[tuple[str, str], ...]
    decision: str


@dataclass(frozen=True)
class Freeze:
    status: str
    corpus: str
    source_blob: str
    review_commit: str
    protocol: str
    unicode_version: str
    targets: tuple[str, ...]
    common: tuple[str, ...]
    digests: tuple[tuple[str, str], ...]
    reviews: tuple[Review, ...]


@dataclass(frozen=True)
class Measurement:
    bits: int
    framing_bits: int
    dictionary_bits: int
    reference_bits: int
    tokens: int
    body_tokens: int
    payload_sha256: str


def proof_digest(records):
    """Fingerprint ordered logical records, not rendered text or token counts."""
    fields = [(r.kind, r.name, r.refs, r.body) for r in records]
    payload = json.dumps(fields, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return sha256(payload).hexdigest()


def _measure_sections(sections, *, body_tokens=None):
    packet = encode(sections)
    if decode(packet) != sections:
        raise ArithmeticError("canonical packet changed the reviewed token sections")

    reader = BytesIO(packet)
    reader.read(len(MAGIC))
    dictionary_size = _read_u(reader)
    dictionary_start = reader.tell()
    for _ in range(dictionary_size):
        token_bytes = _read_u(reader)
        reader.read(token_bytes)
    dictionary_bytes = reader.tell() - dictionary_start
    section_count = _read_u(reader)
    reference_bytes = 0
    tokens = 0
    for _ in range(section_count):
        token_count = _read_u(reader)
        start = reader.tell()
        for _ in range(token_count):
            _read_u(reader)
        reference_bytes += reader.tell() - start
        tokens += token_count
    framing_bytes = len(packet) - dictionary_bytes - reference_bytes
    return Measurement(8 * len(packet), 8 * framing_bytes, 8 * dictionary_bytes,
                       8 * reference_bytes, tokens, tokens if body_tokens is None else body_tokens,
                       sha256(packet).hexdigest())


def measure_frozen(freeze, inputs):
    """Validate all release gates before tokenizing any of the four packets."""
    if freeze.status != "accepted" or freeze.protocol != RECORD_VERSION:
        raise ValueError("the protocol and proof review must be frozen before scoring")
    if freeze.unicode_version != unidata_version:
        raise ValueError("the frozen Unicode version must match this runtime")
    if not COMMIT.fullmatch(freeze.source_blob) or not COMMIT.fullmatch(freeze.review_commit):
        raise ValueError("expected exact source and review revisions")
    if not freeze.corpus or not freeze.targets or len(set(freeze.targets)) != len(freeze.targets):
        raise ValueError("invalid target roster")
    if tuple(r.target for r in freeze.reviews) != freeze.targets or any(
        r.decision != "pass" or not r.reviewer.strip() or not r.source_span.strip()
        or tuple(lane for lane, _ in r.lane_evidence) != LANES
        or any(not evidence.strip() for _, evidence in r.lane_evidence)
        for r in freeze.reviews
    ):
        raise ValueError("every target needs reviewed evidence")
    if tuple(name for name, _ in freeze.digests) != LANES or set(inputs) != set(LANES):
        raise ValueError("expected all four presentation digests and inputs")
    if not freeze.common or len(set(freeze.common)) != len(freeze.common):
        raise ValueError("expected a declared common register")

    packets, common_records = {}, None
    for lane, digest in freeze.digests:
        records = tuple(inputs[lane])
        by_id = {}
        for record in records:
            if not isinstance(record, Record) or record.name in by_id:
                raise ValueError(f"{lane} duplicate or malformed record")
            if len(set(record.refs)) != len(record.refs) or not set(record.refs) <= by_id.keys():
                raise ValueError(f"{lane} unresolved dependency")
            by_id[record.name] = record
        if not DIGEST.fullmatch(digest) or proof_digest(records) != digest:
            raise ValueError(f"{lane} proof records differ from the accepted digest")
        for target in freeze.targets:
            entry = by_id.get(target)
            if entry is None or entry.kind not in {"definition", "statement", "lemma"}:
                raise ValueError(f"{lane} target lacks an admitted statement")
            if entry.kind == "statement" and not any(
                entry.name in row.refs and row.kind == "proof" for row in records
            ):
                raise ValueError(f"{lane} statement lacks a proof record")
        shared = tuple(row for row in records if row.name in freeze.common)
        if tuple(row.name for row in shared) != freeze.common:
            raise ValueError(f"{lane} missing or reordered common register")
        if common_records is not None and shared != common_records:
            raise ValueError("common record bodies or dependencies changed across lanes")
        common_records = shared
        packets[lane] = records

    sections = {lane: packet_sections(records, freeze.targets,
                                      unicode_version=freeze.unicode_version)
                for lane, records in packets.items()}
    return {lane: _measure_sections(value, body_tokens=sum(
                len(section) - 3 - int(section[2]) for section in value[2:]
            )) for lane, value in sections.items()}
