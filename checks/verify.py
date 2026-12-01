"""Exact matrix-unit check of the counted logical memory channel for dual-rail storage."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

RAIL = ((0,1), (1,0))
WIRES = ((0,0), (0,1), (1,0), (1,1))
I, X, Y, Z = range(4)
P = Q(2,5)
ETA = 1-P
RATE = Q(1,10)
TYPICAL_SLACK = Q(1,50)


def physical_matrix_unit(a, b, u, d):
    # A logical diagonal matrix unit is a single physical population.
    # An off-diagonal unit toggles both wires, hence multiplies by
    # sqrt(ETA)*sqrt(ETA)=ETA, with no populations mixed in.
    left, right = RAIL[a], RAIL[b]
    if a != b:
        return {(left, right): ETA}
    transition = ((1-u,u),(d,1-d))
    return {(wire,wire): transition[left[0]][wire[0]]*transition[left[1]][wire[1]]
            for wire in WIRES}


def pauli_matrix_unit(a, b, pauli):
    flipped = pauli in (X,Y)
    sign = (-1)**(a+b) if pauli in (Y,Z) else 1
    return (RAIL[a^flipped], RAIL[b^flipped]), sign


def check(nu):
    u, d = P*nu, P*(1-nu)
    survive = ETA+2*u*d
    erase00, erase11 = d*(1-u), u*(1-d)
    assert survive+erase00+erase11 == 1
    q = u*d/(2*survive)
    pauli = (1-3*q,q,q,q)
    assert min(pauli) >= 0 and sum(pauli) == 1
    for a,b in product(range(2),repeat=2):
        actual = physical_matrix_unit(a,b,u,d)
        expected = defaultdict(Q)
        for label, weight in enumerate(pauli):
            pair, sign = pauli_matrix_unit(a,b,label)
            expected[pair] += survive*weight*sign
        if a == b:
            for flag, weight in (((0,0),erase00),((1,1),erase11)):
                expected[flag,flag] = weight
        assert all(actual.get((wire,other),0) == expected[wire,other]
                   for wire,other in product(WIRES,repeat=2))
    # Erasure outputs replaced by I/2 induce the uniform Pauli channel.
    for a,b in product(range(2),repeat=2):
        replaced = defaultdict(Q)
        for label in (I,X,Y,Z):
            pair,sign = pauli_matrix_unit(a,b,label)
            replaced[pair] += Q(sign,4)
        assert all(replaced[wire,other] == (Q(1,2) if a == b and wire == other and wire in RAIL else 0)
                   for wire,other in product(WIRES,repeat=2))

    # Bounding the survival entropy requires no floating-point logarithm.
    # -q log2(q) <= 8q if q>=2^-8. The mass r=3q obeys
    # -(1-r)log2(1-r) <= r/ln(2) <= 3r/2, using ln(2)>=2/3.
    if q:
        assert q > Q(1,256)
    h_cond_upper = 2*(1-survive) + survive*Q(57,2)*q
    assert h_cond_upper+RATE+TYPICAL_SLACK < 1

    print(f"nu={nu}: survive={survive}, flags 00={erase00}, 11={erase11}")
    print(f"  conditional Pauli I,X,Y,Z={','.join(map(str,pauli))}")
    print(f"  surviving off-diagonal multiplier={ETA/survive}; all four matrix units match")
    print(f"  conditional entropy <= {h_cond_upper}, coding margin >= "
          f"{1-h_cond_upper-RATE-TYPICAL_SLACK}")


if __name__ == "__main__":
    assert {sum(wire) for wire in RAIL} == {1}
    check(Q(0))
    check(Q(1,20))
    # This is an accounting fixture, not another metrology operating point.
    k = 1
    m = (k*RATE.denominator+RATE.numerator-1)//RATE.numerator
    assert m == 10 and 2*m == 20
    print("Fixed generator: one excitation per logical rail pair (phase-blind storage).")
    print("At code rate 1/10, one logical memory qubit reserves 10 rail pairs = 20 wires.")
    print("All physical wires for B blocks = B*b + 2*ceil(k_B/(1/10)).")
    print("These checks establish channel/flag identities and a coding-rate margin;")
    print("they do not prove the asymptotic metrology or code reliability theorem.")
