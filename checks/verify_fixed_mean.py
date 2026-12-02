#!/usr/bin/env python3
"""Replay the two fixed-mean warm-channel checks."""

from flint import arb, ctx, fmpq


ctx.prec = 256
P = fmpq(4681, 10240)
NU = fmpq(1, 20)
OCCUPATIONS = (fmpq(19, 100), fmpq(18819416449, 10**11))
LN2 = arb(2).log()


def entropy(weights):
    if not all(weight > 0 for weight in weights) or not sum(weights).contains(1):
        raise ArithmeticError("entropy weights failed positivity or normalization")
    return -sum(weight * weight.log() for weight in weights) / LN2


def direct_window(ground):
    up, down = P * NU, P * (1 - NU)
    excited_out = arb(ground * up + (1 - ground) * (1 - down))
    raised, lowered = ground * up, (1 - ground) * down
    trace = 1 - raised - lowered
    determinant = ground * (1 - ground) * up * down

    # The other two bath eigenvalues come from the no-jump block.
    discriminant = arb(trace**2 - 4 * determinant).sqrt()
    large = (arb(trace) + discriminant) / 2
    small = arb(determinant) / large
    return entropy((excited_out, 1 - excited_out)) - entropy(
        (arb(raised), arb(lowered), small, large)
    )


def fixed_mean_rate(ground):
    return 4 * (1 - P) * ground * (1 - ground) / (
        P * ((1 - NU) * ground + NU * (1 - ground))
    )


def assisted_ceiling():
    root_sum = arb(NU).sqrt() + arb(1 - NU).sqrt()
    return arb(4 * (1 - P) / P) / root_sum**2


def main():
    ceiling = assisted_ceiling()
    print(f"p = {P}, nu = {NU}, Arb precision = {ctx.prec} bits")
    print(f"Unrestricted assisted ceiling (FI per qubit) = {ceiling.str(42)}")
    root = arb(NU).sqrt()
    maximizing_ground = root / (root + arb(1 - NU).sqrt())
    optimal_window = direct_window(maximizing_ground)
    if not optimal_window < arb(fmpq(-4606, 100000000)):
        raise ArithmeticError("negative window at the assisted optimizer not certified")
    print(f"Direct window at the assisted optimizer (bits per qubit) = {optimal_window.str(42)}")
    for ground in OCCUPATIONS:
        gap = direct_window(ground)
        rate = arb(fixed_mean_rate(ground))
        fraction = rate / ceiling
        headroom = ceiling - rate
        if not gap > 0:
            raise ArithmeticError(f"strict positive window not certified at h = {ground}")
        if not headroom > 0:
            raise ArithmeticError(f"ceiling comparison not certified at h = {ground}")
        if ground == OCCUPATIONS[1] and not fraction > arb(fmpq(49999, 50000)):
            raise ArithmeticError("fraction exceeds 99.998% comparison not certified")

        print(f"\nh = {ground}")
        print(f"  Direct window (bits per qubit) = {gap.str(42)}")
        print(f"  Fixed-mean rate (FI per qubit) = {rate.str(42)}")
        print(f"  Fraction of assisted ceiling = {fraction.str(42)}")
        print(f"  Assisted headroom (FI per qubit) = {headroom.str(42)}")


if __name__ == "__main__":
    main()
