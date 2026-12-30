#!/usr/bin/env python3
"""Exhaust finite sign words, including the twisted closing edge.

Positive combinations of two samples have the signs attained by the six
factor choices below (all entries normalized to -1,0,+1). This finite test is
a consistency check of the elementary operations, not the all-length proof.
"""
from itertools import product


def cost(word, delta):
    a = tuple(x for x in word if x)
    if not a:
        return int(delta < 0)
    changes = sum(x*y < 0 for x, y in zip(a, a[1:]))
    return changes+int(a[0]*a[-1]*delta < 0)


def check(n, delta):
    words = deletions = insertions = reversals = 0
    for w in product((-1, 0, 1), repeat=n):
        words += 1
        original = cost(w, delta)
        if (-1)**original != delta or cost(tuple(-u for u in w), delta) != original:
            raise AssertionError("parity and sign reversal")
        for i, x in enumerate(w):
            if cost(w[:i]+w[i+1:], delta) > original:
                raise AssertionError("deletion")
            deletions += 1
            if cost(w[i:]+tuple(delta*a for a in w[:i]), delta) != original:
                raise AssertionError("rotation")
            y = w[i+1] if i+1 < n else delta*w[0]
            for a, b in ((0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)):
                v = a*x+b*y
                ext = w[:i+1]+(v,)+w[i+1:]
                if cost(ext, delta) != original:
                    raise AssertionError("nonnegative interpolation")
                if cost(w[:i]+(v,)+w[i+1:], delta) > original:
                    raise AssertionError("endpoint replacement")
                insertions += 1
            if x == y and x != 0:
                if cost(w[:i+1]+(-x,)+w[i+1:], delta) != original+2:
                    raise AssertionError("strict increment")
                reversals += 1
    return n, delta, words, deletions, insertions, reversals


def main():
    print("length\tdelta\twords\tdeletions\tinterpolations\tstrict increments")
    for n in range(1, 8):
        for delta in (-1, 1):
            print(*check(n, delta), sep="\t")


if __name__ == "__main__":
    main()
