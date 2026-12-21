# research/burnside-factors/Descend.py
"""codex-2127. Check descent in the free product for the paired law of Shlepkin #29."""
from pathlib import Path
import csv


def normal(word):
    terms = []
    for mark, exponent in word:
        if terms and terms[-1][0] == mark:
            exponent += terms.pop()[1]
        if exponent % 5:
            terms.append((mark, exponent % 5))
    return terms


def inverse(word):
    return [(g, -e) for g, e in word[::-1]]


def cyclic(word):
    terms = normal(word)
    while len(terms) >= 2 and terms[0][0] == terms[-1][0]:
        terms = normal(terms[1:] + terms[:1])
    return terms


def canonical(word):
    """Minimum under rotation, inversion, exchange of generators and independent powerings."""
    terms = cyclic(word)
    assert len(terms) >= 2 and len(terms) % 2 == 0
    forms = []
    for row in (terms, inverse(terms)):
        for i in range(len(row)):
            cut = row[i:] + row[:i]
            scale = {g: pow(n, -1, 5) for g,n in cut[:2]}
            forms.append(''.join(str(n*scale[g] % 5) for g,n in cut))
    return min(forms)


def decode(row):
    return [(j%2, int(c)) for j,c in enumerate(row)]


def shear(row, k):
    source = decode(row)
    result = []
    for mark, exponent in source:
        word = [(1, 1), (0, -1)] if mark else [(0, 1)]
        if mark:
            exponent = (exponent*k) % 5
        result += word * exponent if exponent <= 2 else inverse(word) * (5-exponent)
    return canonical(result)


def descend(row):
    height, word = 0, []
    for mark, exponent in decode(row):
        if mark:
            height = (height + exponent) % 5
        else:
            word.append((height, exponent))
    assert height == 0 and {g for g,_ in word} == {0, 1}
    return canonical(word)


def check(row, steps):
    for k, expected in steps:
        result = shear(row,k) if k else descend(row)
        assert result == expected, (row, k, result, expected)
        row = result
    assert row == '1144'


def main():
    with (Path(__file__).resolve().parent.parent / 'burnside-infinity/shlepkin/Shlepkin-89.csv').open() as f:
        row = next(r for r in csv.DictReader(f) if r['catalogue_id'] == '29')
    letters = lambda s: [('vw'.index(c),1) for c in s]
    t = canonical(letters(row['left_vw']) + inverse(letters(row['right_vw'])))
    assert t == '1112324434423211132123'
    tail = [(2, '11144144'), (0, '1144')]
    check(t, [(2,'111421144134414431441124'),
              (0,'111232444323'), (2,'112411443144'), (0,'111232')] + tail)
    print('Verified row 29 and its reduction to a commutator.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
