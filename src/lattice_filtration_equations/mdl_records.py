"""Experimental ordered proof packet for Corpus A; no scoring side effects.

The body is plain Unicode proof text. Its lexical rules are shared by all
lanes and deliberately make no semantic substitutions. Record metadata
that carries logical information counts in the serialized stream.
"""
from dataclasses import dataclass
import re
import unicodedata as ud

KINDS = frozenset({"import", "definition", "notation", "rule", "statement",
                   "lemma", "proof", "certificate"})
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]*\Z")
LAYOUT = frozenset(" \t\r\n")
# Match longer mathematical operator spellings before their substrings.
ASCII_OPERATORS = ("<->", "<=", ">=", "!=", "->", ":=")
RECORD_VERSION = "proof-record-v2-draft"


def tokenize(text):
    """NFC; ignore ASCII layout outside strings, not mathematical signs.

    Commands start with a backslash followed by ASCII letters. Decimal
    digits stay in the surrounding identifier after a leading letter.
    The declared multi-character operators use longest match; underscores
    and other punctuation remain independent symbols.
    Double-quoted strings preserve spaces and an explicit escaped glyph.
    """
    s = ud.normalize("NFC", text)
    i = 0
    tokens = []
    while i < len(s):
        start = i
        c = s[i]
        i += 1
        if c in LAYOUT:
            continue
        operator = next((op for op in ASCII_OPERATORS if s.startswith(op, start)), None)
        if operator is not None:
            tokens.append(operator)
            i = start + len(operator)
            continue
        category = ud.category(c)
        if category.startswith("C"):
            raise ValueError("control or unassigned character in proof text")
        if c == '"':
            while i < len(s):
                if s[i] == '"':
                    i += 1
                    break
                if s[i] == "\\":
                    if i + 1 == len(s) or s[i + 1] not in '"\\':
                        raise ValueError("unsupported string escape")
                    i += 2
                else:
                    if ud.category(s[i]).startswith("C"):
                        raise ValueError("control character in string")
                    i += 1
            else:
                raise ValueError("unterminated string")
        elif c == "\\":
            while i < len(s) and s[i].isascii() and s[i].isalpha():
                i += 1
        elif category.startswith("L"):
            while i < len(s) and (ud.category(s[i])[0] in "LM" or ud.category(s[i]) == "Nd"):
                i += 1
        elif category == "Nd":
            while i < len(s) and ud.category(s[i]) == "Nd":
                i += 1
        tokens.append(s[start:i])
    return tuple(tokens)


@dataclass(frozen=True)
class Record:
    kind: str
    name: str
    refs: tuple[str, ...]
    body: str


def packet_sections(records, targets, *, unicode_version):
    """Construct canonical token sections and require a closed, ordered DAG.

    An import is a record naming the admitted result and its applicable
    assumptions, not an unchecked reference to a nonexistent node.
    Semantic equivalence/target review is a separate human gate.
    """
    if unicode_version != ud.unidata_version:
        raise ValueError("unexpected Unicode database version")
    records, targets = tuple(records), tuple(targets)
    if not targets or len(set(targets)) != len(targets):
        raise ValueError("duplicate or empty target register")
    seen = {}
    sections = [(RECORD_VERSION, unicode_version), ("targets", *targets)]
    for record in records:
        if record.kind not in KINDS or not NAME.fullmatch(record.name) or record.name in seen:
            raise ValueError("invalid or duplicate proof record")
        if len(set(record.refs)) != len(record.refs) or any(r not in seen for r in record.refs):
            raise ValueError("invalid or forward dependency")
        body = tokenize(record.body)
        if not body:
            raise ValueError("empty proof record")
        sections.append((record.kind, record.name, str(len(record.refs)), *record.refs, *body))
        seen[record.name] = record.kind
    if any(seen.get(name) not in {"definition", "statement", "lemma"} for name in targets):
        raise ValueError("target lacks a statement")
    return tuple(sections)
