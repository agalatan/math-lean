"""One exact sum of 19 central vectors, with the correct integral exponent sums."""
u='bbbaabbbababbbaabbbababbaaabbababb'
v='ababbaaabbababbbaabbbababbbaa'
T=dict((i,tuple(map(int,v))) for i,v in map(str.split,open("cols")))
data='-aabbab aababb aaababb aaaababb -aababbbb -aaabaabbb aaabababb aaabababb -aaabbbbab -aabaabbab -aabaabbab aabbbabab -aabbabbbb ababbabbb -ababbbabb -aaaaaaaab abababbb aaaabab ababbb'.split()
assert len(data)==19
roots=[(r.strip('-'),-1 if r.startswith('-')else 1)for r in data]
assert all(len(w)<=9 for w,k in roots)
for c in 'ab':assert 5*sum(k*w.count(c)for w,k in roots)==u.count(c)-v.count(c)
assert ''.join(str(sum(k*T[w][i]for w,k in roots)%5)for i in range(33))=='243204443430114400424103312314433'
print("19 powers realize all central coordinates and both integral exponent sums")
