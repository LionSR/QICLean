"""Check the shift/reset channel over the rationals, without enumerating words.

Run with `python3 docs/conjectures/wielandt_shift_reset.py`. Only the standard
library is used. The Kraus operators are A and B / sqrt(2). Dropping the
normalization of B does not change a span. Matrices are stored by rows.
"""

from math import gcd


def basis(rows):
    """Return a basis for the row span over Q by integer elimination."""
    pivots = {}
    for row in rows:
        while any(row):
            j = next(j for j, x in enumerate(row) if x)
            if j not in pivots:
                pivots[j] = row
                break
            b = pivots[j]
            row = tuple(b[j] * x - row[j] * y for x, y in zip(row, b))
            s = gcd(*row)
            if s > 1:
                row = tuple(x // s for x in row)
    return list(pivots.values())


def transpose(a):
    return tuple(zip(*a))


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(r, c)) for c in transpose(b)) for r in a)


def twice_first_plus_second(a, b):
    return tuple(tuple(2 * x + y for x, y in zip(r, s)) for r, s in zip(a, b))


def check(n):
    identity = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    zero = (0,) * n
    a = identity[1:] + (zero,)
    b = (zero,) * (n - 2) + (tuple(-x for x in identity[0]), identity[0])
    gram = twice_first_plus_second(mul(transpose(a), a), mul(transpose(b), b))
    assert gram == tuple(tuple(2 * x for x in row) for row in identity)

    length = n * (n - 1) + 1
    words = [identity]
    for k in range(1, length + 1):
        flat = basis(sum(mul(letter, w), ()) for letter in (a, b) for w in words)
        words = [tuple(row[j:j + n] for j in range(0, n * n, n)) for row in flat]
        if k < length:
            assert len(words) < n * n
        if k == length - 1:
            previous_rank = len(words)
            assert previous_rank == n * n - 1
            assert all(sum(r[-1] for r in w) == 0 for w in words)
            assert len(basis([tuple(r[-1] for r in w) for w in words])) == n - 1
    assert len(words) == n * n
    print(f"n={n:2}  first full span={k:3}  previous rank={previous_rank:3}")

    if n == 2:
        # Work with twice the channel and its adjoint to keep integer entries.
        x = (zero, identity[-1])
        y = ((1, 1), (1, 1))
        for step in range(1, 4):
            x = twice_first_plus_second(mul(mul(a, x), transpose(a)), mul(mul(b, x), transpose(b)))
            y = twice_first_plus_second(mul(mul(transpose(a), y), a), mul(mul(transpose(b), y), b))
            assert len(basis(x)) == len(basis(y)) == (1 if step < 3 else 2)
            print(f"  step {step}  scaled output={x}  scaled adjoint output={y}")


if __name__ == "__main__":
    for dimension in range(2, 9):
        check(dimension)
