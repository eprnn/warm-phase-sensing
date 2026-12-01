"""Standard-library consistency checks for the exact bath-entropy rate formula."""

from math import hypot, log, log2, log1p, sqrt


def binary_entropy(x):
    return -(x * log2(x) + (1 - x) * log1p(-x) / log(2))


def bounds(p, nu):
    eta = 1 - p
    h = sqrt(nu) / (sqrt(nu) + sqrt(1 - nu))
    u, d = p * nu, p * (1 - nu)
    s = eta + 2 * u * d
    e = u * d / (2 * s)
    memory_entropy = -(1 - 3 * e) * log2(1 - 3 * e) - 3 * e * log2(e)
    q = s - 0.5 - s * memory_entropy / 2
    assert q > 0

    # These are the diagonal and off-diagonal entries of the no-jump block
    # obtained by mixing the two unnormalized no-jump bath vectors.
    a = (1 - nu) * ((1 - h) * eta + h)
    b = nu * ((1 - h) + h * eta)
    c = sqrt(nu * (1 - nu) * eta)
    large = (a + b + hypot(a - b, 2 * c)) / 2
    small = h * (1 - h) * u * d / large
    weights = (h * u, (1 - h) * d, small, large)
    assert min(weights) > 0 and abs(sum(weights) - 1) < 1e-14
    entropy = -sum(x * log2(x) for x in weights)
    chi = entropy - h * binary_entropy(u) - (1 - h) * binary_entropy(d)
    assert 0 < chi <= binary_entropy(h)

    t = 2 * sqrt(nu * (1 - nu))
    converse = t / (1 + t)
    achievable = converse + (1 - converse) * chi / (q + chi)
    assert 0 < converse < achievable < 1
    return q, chi, converse, achievable


def main():
    for p in (0.2, 0.4, 0.49):
        coeff = 2 + 2 * log2(1 / (1 - p)) / (1 - 2 * p)
        print(f"p={p:.2f}: predicted lower and upper coefficients 2 and {coeff:.6f}")
        previous_error = float("inf")
        for nu in (1e-6, 1e-8, 1e-10, 1e-12):
            q, chi, lower, upper = bounds(p, nu)
            scale = sqrt(nu)
            error = abs(upper / scale - coeff) / coeff
            assert error < previous_error
            previous_error = error
            print(f"  nu={nu:.0e}: chi/sqrt(nu)={chi/scale:.6f}, "
                  f"lower/sqrt(nu)={lower/scale:.6f}, upper/sqrt(nu)={upper/scale:.6f}")
        assert previous_error < 0.002
        assert abs(lower / scale - 2) < 0.00001
        assert abs(q - (1 - 2 * p) / 2) < 1e-8
        assert abs(chi / scale - log2(1 / (1 - p))) < 0.00005

    q, chi, lower, upper = bounds(0.4, 0.05)
    print(f"Plot endpoint: q={q:.9f}, chi={chi:.9f}, loss bracket [{lower:.9f}, {upper:.9f}]")
    print("Sampled formula checks only; coding, metrology bounds and limits require the proof.")


if __name__ == "__main__":
    main()
