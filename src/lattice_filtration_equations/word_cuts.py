"""Category subtraction at hidden b positions in a binary word.

Small explicit examples. Rank a's and b's separately from zero.
"""
from .categorical_foundations import Frame
from .discard_roots import raw_product, seal


def _counts(word):
    if type(word) is not str or set(word) != {"a", "b"}:
        raise ValueError("Use a binary word containing both a and b")
    return word.count("a"), word.count("b")


def cut_term(word, selected=None, *, tagged=True):
    """Seal the sum of right-to-left products for selected a-ranks.

    A tagged endpoint is (b-rank, a-rank). Without the b-rank,
    several hidden positions may contribute the same edge.
    """
    a, b = _counts(word)
    if type(tagged) is not bool:
        raise ValueError("Expected a Boolean tag choice")
    ranks = tuple(range(a)) if selected is None else tuple(selected)
    if (any(type(i) is not int or not 0 <= i < a for i in ranks)
            or len(set(ranks)) != len(ranks)):
        raise ValueError("Choose distinct zero-based a-ranks")
    frame = Frame(((j, i) for j in range(b) for i in range(a)) if tagged else range(a))
    total = frame.bottom
    before = j = 0
    for letter in word:
        if letter == "a":
            before += 1
            continue
        labels = [(j, i) for i in range(a)] if tagged else list(range(a))
        x = frame.C(*(labels[i] for i in ranks))
        left, right = frame.C(*labels[:before]), frame.C(*labels[before:])
        total = total + raw_product(frame, x, left, right)
        j += 1
    return seal(frame, total)


def cut_count(word, selected=None):
    """Count scattered aba triples whose two a-ranks are selected."""
    return len(cut_term(word, selected).operations)


def gap_counts(word):
    """Ask one two-rank question per internal gap."""
    a, _ = _counts(word)
    return tuple(cut_count(word, (i, i+1)) for i in range(a-1))


def run_blocks(word):
    """Return all maximal selections with zero tagged edges."""
    start = 0
    blocks = []
    for stop, gap in enumerate(gap_counts(word), 1):
        if gap:
            blocks.append(tuple(range(start, stop)))
            start = stop
    blocks.append(tuple(range(start, word.count("a"))))
    return tuple(blocks)


def reconstruct(a_count, b_count, ab_count, gaps):
    """Recover the word from the letter totals, ab count and internal gaps."""
    if any(type(n) is not int or n < 1 for n in (a_count, b_count)):
        raise ValueError("Both letters must occur")
    gaps = tuple(gaps)
    if (len(gaps) != a_count-1 or type(ab_count) is not int
            or any(type(g) is not int or g < 0 for g in gaps)):
        raise ValueError("Use an integer ab count and one nonnegative count per gap")
    # Each b in gap i follows i a's. Each trailing b follows every a.
    interior = sum(i*g for i, g in enumerate(gaps, 1))
    trailing, rem = divmod(ab_count - interior, a_count)
    leading = b_count - sum(gaps) - trailing
    if rem or min(leading, trailing) < 0:
        raise ValueError("No word has these counts")
    return "b"*leading + "a" + "".join("b"*g + "a" for g in gaps) + "b"*trailing


def main():
    for word in ("abbaaab", "baaabba"):
        gaps = gap_counts(word)
        print(word, cut_count(word), gaps, run_blocks(word), reconstruct(4, 3, 6, gaps))


if __name__ == "__main__":
    main()
