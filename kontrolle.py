"""Independent checks for cyclic binary Ducci sequences. Uses the standard library."""

from collections import Counter
from itertools import product
from math import gcd


def step(word, width):
    """Bit i is added modulo two to its left neighbour at i-1."""
    mask = (1 << width) - 1
    shifted = ((word << 1) & mask) | (word >> (width - 1))
    return word ^ shifted


def evolve(word, width, time):
    for _ in range(time):
        word = step(word, width)
    return word


def fixed_dimension(width, lag, advance=evolve):
    """Rank-nullity for the binary matrix with columns D^lag(e_j) - e_j."""
    pivots = {}
    for j in range(width):
        unit = 1 << j
        column = advance(unit, width, lag) ^ unit
        while column:
            lead = column.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = column
                break
            column ^= pivots[lead]
    return width - len(pivots)


def advance_by_squaring(word, width, lag):
    """D^(2^k) adds a rotation by 2^k positions, in characteristic two."""
    if width <= 0 or lag < 0:
        raise ValueError("width must be positive and lag nonnegative")
    mask = (1 << width) - 1
    shift = 1 % width
    while lag:
        if lag & 1:
            rotation = ((word << shift) & mask) | (word >> (width - shift))
            word ^= rotation
        shift = (2 * shift) % width
        lag >>= 1
    return word


def check_classification(width):
    # Compare lags width and L, both having gcd equal to width.
    # L is a multiple of all cycle lengths by the finite-field period bound.
    power = width & -width
    odd_part = width // power
    phi = sum(gcd(i, odd_part) == 1 for i in range(1, odd_part + 1))
    common_lag = width * ((1 << phi) - 1)
    first = fixed_dimension(width, width)
    second = fixed_dimension(width, common_lag, advance_by_squaring)
    is_gap = ((odd_part + 1) & odd_part) == 0
    assert second == width - power, (width, second)
    assert (first == second) == is_gap, (width, common_lag, first, second)
    if is_gap:
        for lag in range(1, 2 * width + 1):
            d = gcd(width, lag)
            assert fixed_dimension(width, lag, advance_by_squaring) == d - gcd(d, power)


def repeat_block(block, block_width, copies):
    word = 0
    for _ in range(copies):
        word = (word << block_width) | block
    return word


def orbit(start, width):
    return follow_orbit(start, lambda word: step(word, width))


def follow_orbit(start, advance):
    seen = {}
    word = start
    while word not in seen:
        seen[word] = len(seen)
        word = advance(word)
    tail = seen[word]
    return tail, len(seen) - tail


def census(width):
    return Counter(orbit(word, width) for word in range(1 << width))


def check(width, small_power):
    counts = census(width)
    # Equality after t and t+r holds iff the tail has ended and the period divides r.
    for t in range(small_power + 2):
        for r in range(1, 2 * width + 1):
            actual = sum(count for (tail, period), count in counts.items()
                         if tail <= t and r % period == 0)
            exponent = min(t, small_power) + gcd(width, r) - gcd(small_power, r)
            assert actual == 2 ** exponent, (width, t, r, actual, exponent)
    return counts


def polynomial_divmod(a, b):
    """Polynomial division in F2[X], with bits as coefficients."""
    if b == 0:
        raise ZeroDivisionError("zero polynomial")
    quotient = 0
    while a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient |= 1 << shift
        a ^= b << shift
    return quotient, a


def polynomial_gcd(a, b):
    while b:
        a, b = b, polynomial_divmod(a, b)[1]
    return a


def return_generator(width, time, lag):
    """Return a generator polynomial and the number of free binary coefficients."""
    if width <= 0 or time < 0 or lag < 0:
        raise ValueError("positive width and nonnegative time and lag required")
    modulus = (1 << width) | 1
    # Evolving the coefficient vector of 1 computes the residue of (1+X)^k.
    difference = (advance_by_squaring(1, width, time + lag)
                  ^ advance_by_squaring(1, width, time))
    common = polynomial_gcd(modulus, difference)
    generator, remainder = polynomial_divmod(modulus, common)
    assert remainder == 0
    return generator, common.bit_length() - 1


def generate_patterns(generator, free_bits):
    """Multiply the generator by all polynomials of degree below free_bits."""
    for coefficients in range(1 << free_bits):
        pattern = 0
        for bit in range(free_bits):
            if coefficients & (1 << bit):
                pattern ^= generator << bit
        yield pattern


def quadratic_field_census(modulus):
    """Use a polynomial basis for the finite field and iterate x -> x^2+x."""
    degree = modulus.bit_length() - 1

    def square(x):
        squared = sum(((x >> i) & 1) << (2*i) for i in range(degree))
        return polynomial_divmod(squared, modulus)[1]

    # Every irreducible factor of degree j divides X^(2^j)-X.
    # A reducible degree-d polynomial has a factor of degree at most d/2.
    frobenius_x = 2
    for _ in range(degree // 2):
        frobenius_x = square(frobenius_x)
        assert polynomial_gcd(modulus, frobenius_x ^ 2) == 1
    successor = [square(x) ^ x for x in range(1 << degree)]
    return Counter(follow_orbit(x, successor.__getitem__) for x in range(1 << degree))


def check_odd_characteristic(p, width, small_power, lag):
    fixed = 0
    for start in product(range(p), repeat=width):
        row = start
        for _ in range(lag):
            row = tuple((row[i] + row[i - 1]) % p for i in range(width))
        fixed += row == start
    dimension = gcd(width, lag) + gcd(width, small_power) - gcd(width, 2 * small_power)
    assert fixed == p ** dimension, (p, width, lag, fixed)


if __name__ == "__main__":
    for width, small_power in [(1, 1), (2, 2), (3, 1), (4, 4), (6, 2),
                               (7, 1), (8, 8), (14, 2), (15, 1)]:
        check(width, small_power)
    counts = check(12, 4)
    print("12 Bits: Anzahlen nach Vorlaufzeit (Zeilen) und kleinster Periode")
    periods = sorted({period for _, period in counts})
    print("Vorlauf |", " ".join(f"{p:5}" for p in periods))
    for tail in range(5):
        print(f"{tail:7} |", " ".join(f"{counts[tail, p]:5}" for p in periods))
    assert periods == [1, 3, 6, 12]
    assert [counts[0, p] for p in periods] == [1, 3, 12, 240]
    assert sum(counts.values()) == 4096
    print("Zyklen pro Periode:", {p: counts[0, p] // p for p in periods})
    print("Einzelnes gesetztes Bit: Vorlaufzeit, Periode =", orbit(1, 12))
    image = set(range(1 << 12))
    for t in range(6):
        print(f"Nach {t} Schritten erreichbar: {len(image)}")
        image = {step(word, 12) for word in image}


    # Fourteen independent even blocks, with the last site as the parity bit.
    for j in range(14):
        word = repeat_block((1 << j) | (1 << 14), 15, 135)
        assert evolve(word, 2025, 255) == word
    nullity = fixed_dimension(2025, 255)
    assert nullity == 14
    print(f"2025 Bits, 255 Schritte: Kern-Dimension {nullity}, {2**nullity} Fixpunkte")
    pair = repeat_block(3, 15, 135)
    assert orbit(pair, 2025) == (0, 15)
    print("Wiederholter Block 110000000000000: kleinste Periode 15")
    for lag, expected in [(5, 1), (15, 16)]:
        actual = sum(evolve(word, 5, lag) == word for word in range(32))
        assert actual == expected
        print(f"5 Bits, {lag} Schritte: {actual} Fixpunkte")

    # Transposing the rectangle turns the five-site example into a fixed-lag test.
    assert fixed_dimension(15, 5) == 4
    print("Zeitabstand 5: eine Rückkehrkonfiguration auf 5 Plätzen, 16 auf 15 Plätzen.")

    block_counts = Counter(orbit(block, 15)[1] for block in range(1 << 15)
                           if bin(block).count("1") % 2 == 0)
    assert block_counts == {1: 1, 3: 3, 5: 15, 15: 16365}
    print("Kleinste Perioden der geraden 15-Bit-Blöcke:", dict(sorted(block_counts.items())))
    for p, power, lag in [(3, 1, 2), (3, 3, 6), (3, 1, 8),
                          (5, 1, 4), (5, 5, 20)]:
        for width in range(1, 6):
            check_odd_characteristic(p, width, power, lag)
    print("Zählformel über F3 und F5 in 25 kleinen Fällen geprüft.")

    for width in range(1, 65):
        check_classification(width)
    print("ggT-Klassifikation für sämtliche Breiten von 1 bis 64 überprüft.")

    # A separate representation for the 2019 finite-field table.
    for width, modulus in [(12, (1 << 12) | (1 << 6) | (1 << 4) | 3),
                           (15, (1 << 15) | 3)]:
        assert quadratic_field_census(modulus) == census(width)
    print("x²+x über den Körpern mit 2^12 und 2^15 Elementen: beide Bahntabellen bestätigt.")

    for width, time, lag in [(1, 0, 0), (5, 0, 5), (5, 0, 15), (9, 2, 7),
                             (10, 3, 5), (12, 4, 12), (15, 0, 5)]:
        generator, dimension = return_generator(width, time, lag)
        generated = set(generate_patterns(generator, dimension))
        direct = {w for w in range(1 << width)
                  if evolve(w, width, time + lag) == evolve(w, width, time)}
        assert generated == direct
        assert len(generated) == 1 << dimension
    print("Erzeugerpolynome in sieben Fällen für jedes Startmuster überprüft.")
