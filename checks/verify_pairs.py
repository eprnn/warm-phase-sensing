"""Outward-enclosed tilted-pair signed-score rates at one fixed bath point."""
from fractions import Fraction

from flint import arb, ctx, fmpq

ctx.prec = 220
M = 10_000
P, NU = Fraction(2, 5), Fraction(1, 20)
MU, SIN_TILT = Fraction(1, 600), Fraction(1, 4)
UP, DOWN, ETA = P * NU, P * (1 - NU), 1 - P
T0, T1 = ((1 - x)**2 + x**2 for x in (UP, DOWN))


def enclosure(value):
    """Enclose an exact rational without conversion through binary64."""
    value = Fraction(value)
    return arb(fmpq(value.numerator, value.denominator))


def verify_interval(label, value, lower, upper):
    if not enclosure(lower) < value < enclosure(upper):
        raise ArithmeticError(f"{label} failed its directed bound: {value}")
    print(f"{label}: ({lower}, {upper})")


def spin_moments():
    mu = enclosure(MU)
    polarization = (mu / 2).cos()**(M - 1)
    vz = enclosure(Fraction(M, 4))
    a = 1 - mu.cos()**(M - 2)
    b = 4 * (mu / 2).sin() * (mu / 2).cos()**(M - 2)
    vy = vz + enclosure(Fraction(M * (M - 1), 8)) * a
    cov = enclosure(Fraction(M * (M - 1), 16)) * b
    discriminant = ((vy - vz)**2 + 4 * cov**2).sqrt()
    squeezed = 2 * (vy * vz - cov**2) / (vy + vz + discriminant)
    if not squeezed > 0:
        raise ArithmeticError("The squeezed variance must be positive")
    # Equivalent smaller-eigenvalue expressions must enclose the same value.
    direct = (vy + vz - discriminant) / 2
    dimensionless = vz * (1 - enclosure(Fraction(M - 1, 4)) *
                          b**2 / (a + (a**2 + b**2).sqrt()))
    if not (squeezed.overlaps(direct) and squeezed.overlaps(dimensionless)):
        raise ArithmeticError("Covariance eigenvalue formulas disagree")
    return polarization, squeezed


def finite_rate():
    polarization, squeezed = spin_moments()
    eta = enclosure(ETA)
    sin_tilt = enclosure(SIN_TILT)
    excited = (1 + polarization * sin_tilt) / 2
    slope = M * eta * polarization * (1 - sin_tilt**2).sqrt()
    channel_noise = M * ((1 - excited) * enclosure(T0)
                         + excited * enclosure(T1) - eta**2) / 4
    variance = eta**2 * squeezed + channel_noise
    if not (slope > 0 and channel_noise > 0 and variance > 0):
        raise ArithmeticError("Expected positive slope and variance")
    return slope, variance, slope**2 / (2 * M * variance)


def limiting_rate():
    a, b = enclosure(T0 - ETA**2), enclosure(T1 - ETA**2)
    if not (a > 0 and b > 0):
        raise ArithmeticError("Both input populations must have positive added variance")
    root_sum = a.sqrt() + b.sqrt()
    excited = a.sqrt() / root_sum
    rate = enclosure(8 * ETA**2) / root_sum**2
    exact_form = 3600 / (arb(751).sqrt() + arb(211).sqrt())**2
    if not rate.overlaps(exact_form):
        raise ArithmeticError("The exact limiting expression disagrees")
    return excited, rate


def main():
    slope, variance, finite = finite_rate()
    excited, limiting = limiting_rate()
    print("Bath: p=2/5, nu=1/20. Rates divide by the number of exposed wires.")
    verify_interval("Finite slope", slope, "5789.340218878428", "5789.340218878429")
    verify_interval("Finite variance", variance, "840.076621248012", "840.076621248013")
    verify_interval("Finite rate (10000 pairs)", finite, "1.99484542970208", "1.99484542970209")
    verify_interval("Limiting optimal excited fraction", excited, "0.65357110814905", "0.65357110814906")
    verify_interval("Limiting tilted-pair rate", limiting, "2.04761477532070", "2.04761477532072")


if __name__ == "__main__":
    main()
