"""Enclose the value of product differentiation using rational arithmetic."""
import argparse
from fractions import Fraction
from pathlib import Path

from verify import bounds, print_interval


def diagonal_profit(a, cells=16384):
    """Darboux bounds, using exact score-bin masses and monotone quality."""
    lower = Fraction(0)
    upper = Fraction(0)
    previous_probability = Fraction(0)
    previous_floor = Fraction(0)
    scale = 10**12
    for j in range(1, 2 * cells + 1):
        s = Fraction(j, cells)
        if s <= 1:
            probability = s * s / 2
            offset = 3 * s / 4 - 1 / (2 * s)
        else:
            probability = 1 - (2 - s) ** 2 / 2
            offset = 3 * s / 4 - Fraction(1, 2)
        quality_squared = max(a + offset, Fraction(0)) ** 2
        mass = probability - previous_probability
        current_floor = Fraction((scale * quality_squared).__floor__(), scale)
        current_ceiling = Fraction((scale * quality_squared).__ceil__(), scale)
        lower += mass * previous_floor
        upper += mass * current_ceiling
        previous_floor = current_floor
        previous_probability = probability
    assert previous_probability == 1
    return lower, upper


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    arguments = parser.parse_args()
    shift, profit_lower, profit_upper = bounds(arguments.certificate)
    diag_lower, diag_upper = diagonal_profit(shift)
    print("shift", shift)
    print("full optimum", print_interval(profit_lower, profit_upper))
    print("equal-bundle optimum", print_interval(diag_lower, diag_upper))
    print(
        "differentiation premium including analytic lower bound",
        print_interval(max(Fraction(1, 54), profit_lower - diag_upper),
                       profit_upper - diag_lower),
    )
