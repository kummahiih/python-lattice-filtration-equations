"""CCVII. Run with python paper/sieve-certificates/window_example.py."""
from checksum import correct_circular


def report(layout, original, received, erased=()):
    sent = bytes.fromhex(original)
    trusted = layout.tag(sent)
    record = bytes.fromhex(received)
    fixed, distance, count = layout.nearest(record, trusted, erased=erased)
    if count != 1 or fixed != sent:
        raise ValueError("Unexpected decoding result")
    print(f"{record.hex(' ')}  ->  {fixed.hex(' ')}   "
          f"tag {trusted.hex(' ')}   changed surviving bits {distance}")


if __name__ == "__main__":
    report(correct_circular(24, 8), "A63C91", "563C9E")
    report(correct_circular(40, 8, extra=1), "A63C917E52", "563D917E5D")
    report(correct_circular(32, 8, erased_bursts=1), "A63C917E", "00C3917E", range(8))
