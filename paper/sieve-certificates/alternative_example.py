"""One of two possible fault types. Run with Python 3.10+."""
from checksum import correct_alternatives


def demonstrate():
    plan = correct_alternatives(16, 3, [(2, 0), (0, 3)])
    sent = bytes.fromhex("A6 3C")
    damaged = bytes.fromhex("6A 3C")  # two windows, positions 0,1 and 4,5
    tag = plan.layout.tag(sent)
    fixed = plan.decode(damaged, tag)
    print("Trusted bits", plan.layout.redundancy, "packed as", tag.hex(" "))
    print("Hamming minimizers", plan.layout.nearest(damaged, tag)[2])
    print("Restored bytes", fixed.hex(" "))
    if fixed != sent:
        raise ValueError("Unexpected decoding result")

    # Five equal pages. Each event is two bursts OR three scattered flips.
    width = 7 * 1024 * 8
    plan = correct_alternatives(5*width, width, [(2, 0), (0, 3)])
    page = bytes(range(256)) * 28
    data = page * 5
    tag = plan.layout.tag(data)
    broken = bytes(len(page)) + page * 3 + bytes(len(page))
    if plan.decode(broken, tag) != data:
        raise ValueError("Failed to restore the two outside pages")
    print("35 KiB record, trusted bytes", len(tag))


if __name__ == "__main__":
    demonstrate()
