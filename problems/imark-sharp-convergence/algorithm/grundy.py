"""Compute nim-values for i-Mark({1, 3}, {2, 3}) by bounded windows."""
from __future__ import annotations

import argparse
from collections.abc import Callable, Iterator


def mex(values: set[int]) -> int:
    value = 0
    while value in values:
        value += 1
    return value


def initial_values(limit: int) -> list[int]:
    values = [0]
    for n in range(1, limit + 1):
        options = {values[n - step] for step in (1, 3) if n >= step}
        options.update(values[n // divisor] for divisor in (2, 3) if n % divisor == 0)
        values.append(mex(options))
    return values


_BASE = initial_values(64)


def _start(n: int) -> int:
    return 54 * ((n - 11) // 54) + 6


def _dependencies(n: int) -> Iterator[int]:
    start = _start(n)
    yield (start + 4) // 2
    for x in range(start + 6, n + 1):
        for divisor in (2, 3):
            if x % divisor == 0:
                yield x // divisor


def _window(n: int, known: Callable[[int], int]) -> int:
    start = _start(n)
    last_three = (0, mex({0, known((start + 4) // 2)}), 0)
    for x in range(start + 6, n + 1):
        old, mid, recent = last_three
        options = {old, recent}
        options.update(known(x // divisor) for divisor in (2, 3) if x % divisor == 0)
        last_three = (mid, recent, mex(options))
    return last_three[-1]


def grundy(n: int) -> int:
    """Return the exact Grundy value of the nonnegative heap n."""
    if n < 0:
        raise ValueError("heap size must be nonnegative")
    if n < len(_BASE):
        return _BASE[n]

    needed = {n}
    pending = [n]
    while pending:
        current = pending.pop()
        for child in _dependencies(current):
            if child >= len(_BASE) and child not in needed:
                needed.add(child)
                pending.append(child)

    values = dict(enumerate(_BASE))
    for current in sorted(needed):
        values[current] = _window(current, values.__getitem__)
    return values[n]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("heap", type=int)
    print(grundy(parser.parse_args().heap))
