"""Outward certificate of the one-site coding window and a closed bias band."""

from flint import arb, ctx

ctx.prec = 256
LN2 = arb(2).log()


def entropy(*weights):
    assert all(weight > 0 for weight in weights)
    return -sum(weight * weight.log() for weight in weights) / LN2


def rates(h, up, down):
    receiver_excited = h * up + (1 - h) * (1 - down)
    sensor_entropy = entropy(receiver_excited, 1 - receiver_excited)
    conditional_entropy = h * entropy(up, 1 - up) + (1 - h) * entropy(down, 1 - down)

    # In the purified complement, the no-jump block retains coherence
    # between the two diagonal Kraus labels. The other eigenvalues
    # are the separate upward and downward jump weights.
    flags = (h * up, (1 - h) * down)
    trace = 1 - sum(flags)
    determinant = h * (1 - h) * up * down
    eigen_large = (trace + (trace**2 - 4 * determinant).sqrt()) / 2
    eigen_small = determinant / eigen_large
    bath_entropy = entropy(*flags, eigen_small, eigen_large)

    # A pure basis input gives equal conditional entropies for the sensor
    # and bath. The sensor states also commute in the measurement basis.
    return sensor_entropy - conditional_entropy, bath_entropy - conditional_entropy


def certify_interval(name, value, lower, upper):
    assert value > arb(lower) and value < arb(upper), (name, value, lower, upper)
    print(f"{lower} < {name} < {upper}")


def main():
    p, nu = arb(2) / 5, arb(1) / 20
    up, down = p * nu, p * (1 - nu)
    center = 1 / (1 + arb(19).sqrt())
    receiver, bath = rates(center, up, down)

    print("p=2/5, nu=1/20. Rates in bits per wire. Outward Arb precision: 256 bits.")
    certify_interval("ground population h*", center,
                     "0.18660549686337075", "0.18660549686337076")
    certify_interval("receiver mutual information I", receiver,
                     "0.19415393136425737", "0.19415393136425738")
    certify_interval("purified bath Holevo information chi", bath,
                     "0.13696269251735186", "0.13696269251735187")
    certify_interval("window W=I-chi", receiver - bath,
                     "0.05719123884690550", "0.05719123884690551")

    count = 1000
    for j in range(count):
        # The exact rational offsets cover the full band, including endpoints.
        left = arb(2 * j - count) / (200 * count)
        right = arb(2 * (j + 1) - count) / (200 * count)
        receiver, bath = rates(center + left.union(right), up, down)
        assert receiver > arb(9) / 50 and bath < arb(3) / 20, j
    assert arb(3) / 20 < arb(4) / 25 < arb(7) / 40 < arb(9) / 50
    print("Band: |h-h*| <= 1/200, 1000 contiguous closed cells.")
    print("Each cell: chi < 3/20 < R=4/25 < gamma=7/40 < 9/50 < I.")


if __name__ == "__main__":
    main()
