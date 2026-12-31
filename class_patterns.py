#!/usr/bin/env python3
"""class_patterns.py

List of all connected patterns of c classes (up to renaming the classes), without patterns in which two classes could be merged.
A pattern is printed as the upper-triangular bits a_11 a_12 ... a_1c a_22 ... a_cc:  a_ii = 1 if class i is a clique,
a_ij = 1 if the classes i and j are completely joined.       Usage:  python3 class_patterns.py 4
"""
import itertools,sys
c=int(sys.argv[1]); idx=[(i,j) for i in range(c) for j in range(i,c)]; seen=set()
for bits in itertools.product([0,1],repeat=len(idx)):
    A=[[0]*c for _ in range(c)]
    for (i,j),b in zip(idx,bits): A[i][j]=A[j][i]=b
    # connected
    S={0};st=[0]
    while st:
        x=st.pop()
        for y in range(c):
            if A[x][y] and y not in S: S.add(y);st.append(y)
    if len(S)<c: continue
    # no two classes that could be merged (same neighbours, consistent)
    tw=False
    for i in range(c):
        for j in range(i+1,c):
            if A[i][i]==A[j][j] and all(A[i][k]==A[j][k] for k in range(c) if k not in(i,j)) and A[i][j]==A[i][i]: tw=True
    if tw: continue
    can=min(tuple(A[p[i]][p[j]] for (i,j) in idx) for p in itertools.permutations(range(c)))
    if can in seen: continue
    seen.add(can); print(''.join(map(str,can)))
