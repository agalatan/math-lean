"""No universal class-22 repair on replacing x28 by [z,b,b], z independent."""
from itertools import combinations
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
D={'AAABABBBZZ': 4, 'AAABABBZBZ': 3, 'AAABABBZZB': 4, 'AAABABZBBZ': 4, 'AAABAZBBBZ': 4, 'AAABAZBBZB': 1, 'AAABAZBZBB': 3, 'AAABAZZBBB': 2, 'AAABBABBZZ': 2, 'AAABBABZBZ': 2, 'AAABBABZZB': 1, 'AAABBAZBBZ': 3, 'AAABBAZBZB': 4, 'AAABBAZZBB': 3, 'AAABBBABZZ': 4, 'AAABBBAZBZ': 3, 'AAABBBZABZ': 1, 'AAABBZABBZ': 3, 'AAABBZABZB': 4, 'AAABBZAZBB': 2, 'AAABBZBABZ': 3, 'AAABBZBAZB': 3, 'AAABBZBBAZ': 2, 'AAABZABBBZ': 1, 'AAABZABBZB': 1, 'AAABZAZBBB': 3, 'AAABZBABBZ': 2, 'AAABZBAZBB': 2, 'AAABZBBABZ': 1, 'AAABZBBAZB': 2, 'AAABZBBBAZ': 3, 'AABAABBBZZ': 4, 'AABAABBZBZ': 2, 'AABAABBZZB': 3, 'AABAABZBBZ': 1, 'AABAAZBBBZ': 3, 'AABAAZBBZB': 2, 'AABAAZBZBB': 2, 'AABAAZZBBB': 3, 'AABABAZBBZ': 2, 'AABABAZBZB': 3, 'AABABBABZZ': 3, 'AABABBAZBZ': 1, 'AABABBAZZB': 3, 'AABABBBAZZ': 4, 'AABABBZABZ': 3, 'AABABBZBAZ': 1, 'AABABZABBZ': 1, 'AABABZABZB': 1, 'AABABZBABZ': 2, 'AABABZBBAZ': 1, 'AABAZABBBZ': 1, 'AABAZABBZB': 4, 'AABAZBABZB': 2, 'AABAZBBABZ': 3, 'AABAZBBAZB': 2, 'AABAZBBBAZ': 3, 'AABBAABBZZ': 3, 'AABBAABZBZ': 3, 'AABBAABZZB': 2, 'AABBAAZBBZ': 2, 'AABBAAZBZB': 3, 'AABBAAZZBB': 2, 'AABBABABZZ': 2, 'AABBABAZBZ': 1, 'AABBABAZZB': 2, 'AABBABBZAZ': 3, 'AABBABZABZ': 1, 'AABBABZBAZ': 4, 'AABBAZABZB': 1, 'AABBAZBABZ': 3, 'AABBAZBAZB': 3, 'AABBBAABZZ': 3, 'AABBBABAZZ': 1, 'AABBBABZAZ': 2, 'AABBBAZABZ': 4, 'AABBBAZBAZ': 2, 'AABBBZAABZ': 4, 'AABBBZABAZ': 4, 'AABBZAABBZ': 2, 'AABBZAABZB': 1, 'AABBZAAZBB': 3, 'AABBZABABZ': 2, 'AABBZABAZB': 1, 'AABBZABBAZ': 2, 'AABBZBAABZ': 2, 'AABBZBAAZB': 2, 'AABBZBABAZ': 2, 'AABBZBBAAZ': 3, 'AABZAABBBZ': 4, 'AABZAABBZB': 4, 'AABZAAZBBB': 2, 'AABZABABBZ': 4, 'AABZABABZB': 4, 'AABZABBABZ': 4, 'AABZABBAZB': 4, 'AABZABBBAZ': 4, 'AABZBAABBZ': 3, 'AABZBAAZBB': 3, 'AABZBABABZ': 3, 'AABZBABBAZ': 3, 'AABZBBAABZ': 4, 'AABZBBAAZB': 3, 'AABZBBABAZ': 4, 'AABZBBBAAZ': 2, 'ABAAABBBZZ': 2, 'ABAAABBZZB': 3, 'ABAAAZBBBZ': 3, 'ABAAAZBBZB': 2, 'ABAABABBZZ': 4, 'ABAABABZBZ': 3, 'ABAABABZZB': 4, 'ABAABAZBBZ': 4, 'ABAABBABZZ': 2, 'ABAABBAZBZ': 2, 'ABAABBAZZB': 4, 'ABAABBBAZZ': 1, 'ABAABBZABZ': 2, 'ABAABBZAZB': 3, 'ABAABBZBAZ': 1, 'ABAAZABBBZ': 3, 'ABAAZAZBBB': 2, 'ABAAZBABBZ': 3, 'ABAAZBABZB': 3, 'ABAAZBAZBB': 3, 'ABAAZBBABZ': 1, 'ABAAZBBAZB': 1, 'ABAAZBBBAZ': 4, 'ABABAABBZZ': 1, 'ABABAABZBZ': 2, 'ABABAABZZB': 1, 'ABABAAZBBZ': 4, 'ABABAAZBZB': 2, 'ABABABBAZZ': 3, 'ABABABBZAZ': 2, 'ABABAZABBZ': 4, 'ABABAZABZB': 4, 'ABABAZBABZ': 3, 'ABABAZBBAZ': 4, 'ABABBAABZZ': 3, 'ABABBAAZBZ': 1, 'ABABBAAZZB': 3, 'ABABBABAZZ': 2, 'ABABBAZABZ': 4, 'ABABBAZAZB': 4, 'ABABBAZBAZ': 3, 'ABABBBAAZZ': 2, 'ABABBBAZAZ': 4, 'ABABBBZAAZ': 1, 'ABABBZAABZ': 3, 'ABABBZAAZB': 1, 'ABABBZABAZ': 3, 'ABABBZBAAZ': 1, 'ABAZAABBBZ': 1, 'ABAZAABBZB': 1, 'ABAZAAZBBB': 3, 'ABAZABABBZ': 1, 'ABAZABABZB': 1, 'ABAZABBABZ': 1, 'ABAZABBAZB': 1, 'ABAZABBBAZ': 1, 'ABAZBAABBZ': 2, 'ABAZBAAZBB': 2, 'ABAZBABABZ': 2, 'ABAZBABBAZ': 2, 'ABAZBBAABZ': 1, 'ABAZBBAAZB': 2, 'ABAZBBABAZ': 1, 'ABAZBBBAAZ': 3, 'ABBAAABZZB': 2, 'ABBAAAZBZB': 3, 'ABBAABABZZ': 4, 'ABBAABAZBZ': 3, 'ABBAABAZZB': 1, 'ABBAABBAZZ': 2, 'ABBAABZABZ': 3, 'ABBAABZAZB': 2, 'ABBAABZBAZ': 4, 'ABBAAZABBZ': 2, 'ABBAAZAZBB': 3, 'ABBAAZBABZ': 4, 'ABBAAZBAZB': 4, 'ABBAAZBBAZ': 3, 'ABBABAABZZ': 1, 'ABBABAAZBZ': 2, 'ABBABAAZZB': 2, 'ABBABABZAZ': 3, 'ABBABAZABZ': 2, 'ABBABAZAZB': 1, 'ABBABAZBAZ': 2, 'ABBABBAAZZ': 3, 'ABBABBAZAZ': 2, 'ABBABZAABZ': 2, 'ABBABZAAZB': 4, 'ABBABZABAZ': 2, 'ABBABZBAAZ': 4, 'ABBAZAABBZ': 3, 'ABBAZAABZB': 4, 'ABBAZAAZBB': 2, 'ABBAZABABZ': 3, 'ABBAZABAZB': 4, 'ABBAZABBAZ': 3, 'ABBAZBAABZ': 3, 'ABBAZBAAZB': 3, 'ABBAZBABAZ': 3, 'ABBAZBBAAZ': 2, 'ABBBAAABZZ': 3, 'ABBBAAAZBZ': 2, 'ABBBAABAZZ': 2, 'ABBBAAZBAZ': 3, 'ABBBABAZAZ': 4, 'ABBBABZAAZ': 4, 'ABBBAZAABZ': 1, 'ABBBAZABAZ': 1}
assert all(sorted(s)==list("AAAABBBBZZ") for s in D)
allcuts=Counter()
for w,d in D.items():
    for cuts in combinations(range(1,10),4):
        parts=tuple(sorted(w[i:j] for i,j in zip((0,)+cuts,cuts+(10,))))
        allcuts[parts]+=d
assert sum(allcuts.values())==sum(D.values())*126
assert all(v%5==0 for v in allcuts.values())
pairs=Counter()
for w,d in D.items():
    pairs[tuple(sorted(w[:5])),tuple(sorted(w[5:]))]+=d
assert all(v%5==0 for v in pairs.values())
def inverse(s):
    return s[::-1].swapcase()
def comm(s,t):
    return inverse(s)+inverse(t)+s+t
def coefficient(word,target):
    a=[1]+[0]*len(target)
    for letter in word:
        for j in (range(len(target),0,-1) if letter.islower() else range(1,len(target)+1)):
            if target[j-1]==letter.upper():
                a[j]+=a[j-1] if letter.islower() else -a[j-1]
    return a[-1]
u=comm(comm('z','b'),'b')
target=comm('a',comm(comm(comm(u,'a'),'a'),'a'))
r=sum(d*coefficient(target,w) for w,d in D.items())
assert r%5
print("cuts checked",len(D)*126,"distinct cut types",len(allcuts),"target",r%5)
