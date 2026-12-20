"""Test literal Shlepkin equations against products of visible roots missing a line."""
import csv

assert __debug__
P = 11
F = (1, 2, 4, 3, 0)
assert {pow(3, j, P) for j in F} == {z for z in range(P) if pow(z, 5, P) == 1}


def generator(exponent, shift):
    """Diagonal 3^(exponent*F) plus the first superdiagonal if shift is set."""
    return [[pow(3, exponent * F[i] % 5, P) if i == j else int(shift and j == i + 1)
             for j in range(5)] for i in range(5)]


def evaluate(word, images):
    matrix = generator(0, False)
    for letter in word:
        columns = list(zip(*images[letter]))
        matrix = [[sum(a*b for a, b in zip(row, col)) % P for col in columns]
                  for row in matrix]
    return matrix


with open("Catalogue.csv", newline="") as source:
    rows = list(csv.DictReader(source))
assert len(rows) == len({row["catalogue_id"] for row in rows}) == 89
misses = []
for t in range(6):
    # The character uX + vY vanishes exactly on the omitted line.
    u, v = (t, -1) if t < 5 else (1, 0)
    images = {"a": generator(u, u == 0), "b": generator(v, u != 0)}
    for row in rows:
        if evaluate(row["left_ab"], images) == evaluate(row["right_ab"], images):
            misses.append((int(row["catalogue_id"]), t))
assert misses == [(29, 1), (297, 1)]
print("GL(5,11) separates", 6*len(rows)-len(misses), "of", 6*len(rows),
      "row/omitted-line pairs with all roots visible. Exceptions:", misses)
