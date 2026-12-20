from twisted import *
g1=(ev('aabAAB'),2); g2=(ev('aabABAB'),2)
for name,g in [('g1',g1),('g2',g2),('s^2',(ONE,2))]:
    P=centralizer(g)
    print(name,'|C_R| = 5^%d'%len(P),'depths',[depth(p) for p in P])
C1=(ev('ABa'),1)
print('C1 ~ s ?',gamma_conjugate(S,C1) is not None)
print('g1 ~ s^2 ?',gamma_conjugate((ONE,2),g1) is not None)
print('g2 ~ s^2 ?',gamma_conjugate((ONE,2),g2) is not None)
print('g1 ~ g2 ?',gamma_conjugate(g1,g2) is not None)
P=centralizer(C1); print('|C_R(C1)| = 5^%d'%len(P),[depth(p) for p in P])
