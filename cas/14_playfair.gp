\\ CAS witnesses (PARI/GP) — PLAYFAIR cipher (combinatorial POLYGRAPHIC, 5x5 keyed square).
\\ Cross-checks the Rocq theorems in ciphering/rocq/Playfair.v.
\\
\\ Ground truth (the object being modeled):
\\   A 5x5 keyed square holds 25 letters (I/J merged).  Positions 0..24 decompose row-major:
\\   pos -> (row = pos\5, col = pos%5).  The square is a bijection position <-> letter over 0..24.
\\   Playfair enciphers DIGRAPHS (letter pairs) by three rules on the two positions:
\\     same ROW    (r1=r2): each -> col+1 mod5;   same COLUMN (c1=c2): each -> row+1 mod5;
\\     RECTANGLE   (else)  : swap columns -> (r1,c2),(r2,c1).
\\   Decryption inverts: col-1 / row-1 for the shifts; the rectangle swap is its OWN inverse.
\\
\\ MODEL DOMAIN (honest): the clean bijection holds on PREPARED digraphs — two DISTINCT letters
\\ (distinct positions).  Equal-letter pairs are removed by the padding rule (preprocessing, out of
\\ scope).  Distinctness keeps the two outputs distinct and makes the +1/-1 shift cancel.
\\
\\ Alphabet: A..Z minus J, relabelled 0..24 in alphabetical order (A0..H7,I8,K9,L10,...,Z24; J skip).
\\ Keyed square for keyword PLAYFAIREXAMPLE, row-major:  P L A Y F / I R E X M / B C D G H /
\\   K N O Q S / T U V W Z  -> the code list sq below.  Mirrors Rocq's sq_list / csq / cpos exactly.
\\
\\ Run via cas/run-check.sh (gated by tooling/cas-gate.sh).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));

\\ ---- the keyed square (position -> letter code), row-major -------------------------------------
sq = [14,10,0,23,5, 8,16,4,22,11, 1,2,3,6,7, 9,12,13,15,17, 18,19,20,21,24];
csq(p)  = sq[p+1];                                  \\ letter at position p (0-based)
cpos(l) = my(i); for(i=1,25, if(sq[i]==l, return(i-1))); -1;   \\ position of letter l

rw(p) = p \ 5;                                       \\ row
cl(p) = p % 5;                                       \\ col
mk(r,c) = 5*r + c;
sr(x) = (x + 1) % 5;                                 \\ shift right/down  (+1 mod 5)
sl(x) = (x + 4) % 5;                                 \\ inverse shift     (-1 mod 5)

\\ ---- digraph transform on POSITIONS (returns a pair of positions) ------------------------------
dgenc(a, b) = my(ra=rw(a),ca=cl(a),rb=rw(b),cb=cl(b)); \
  if(ra==rb, [mk(ra,sr(ca)), mk(rb,sr(cb))], \
     if(ca==cb, [mk(sr(ra),ca), mk(sr(rb),cb)], \
        [mk(ra,cb), mk(rb,ca)]));
dgdec(a, b) = my(ra=rw(a),ca=cl(a),rb=rw(b),cb=cl(b)); \
  if(ra==rb, [mk(ra,sl(ca)), mk(rb,sl(cb))], \
     if(ca==cb, [mk(sl(ra),ca), mk(sl(rb),cb)], \
        [mk(ra,cb), mk(rb,ca)]));

\\ ---- lift to LETTER digraphs through the square bijection --------------------------------------
penc(x, y) = my(d=dgenc(cpos(x),cpos(y))); [csq(d[1]), csq(d[2])];
pdec(x, y) = my(d=dgdec(cpos(x),cpos(y))); [csq(d[1]), csq(d[2])];

\\ ================================================================================================
\\ (0) THE SQUARE IS A BIJECTION on 0..24 (csq o cpos = id and cpos o csq = id).
bij_fail = 0;
for(l = 0, 24, if(csq(cpos(l)) != l, bij_fail++));
for(p = 0, 24, if(cpos(csq(p)) != p, bij_fail++));
check(bij_fail == 0, "keyed square is a bijection on 0..24 (both compositions = id)");
check(#Set(Vec(sq)) == 25, "the 25 square entries are distinct (a permutation of 0..24)");

\\ ================================================================================================
\\ (1) TEST VECTORS — mirror the Rocq vm_compute pins exactly.
\\  (H,I) = codes (7,8): H at pos14=(2,4), I at pos5=(1,0) -> RECTANGLE -> B(code1), M(code11).
check(penc(7, 8)  == [1, 11],  "test vector (rectangle): enc(H,I) = (B,M) = (1,11)");
check(pdec(1, 11) == [7, 8],   "test vector round-trip: dec(B,M) = (H,I) = (7,8)");
\\  (P,A) = codes (14,0): both in row 0 -> SAME ROW -> cols +1 -> L(10), Y(23).
check(penc(14, 0)  == [10, 23], "test vector (same row): enc(P,A) = (L,Y) = (10,23)");
check(pdec(10, 23) == [14, 0],  "test vector (same row) round-trip: dec(L,Y) = (P,A)");
\\  (P,I) = codes (14,8): both in col 0 -> SAME COL -> rows +1 -> I(8), B(1).
check(penc(14, 8) == [8, 1],   "test vector (same col): enc(P,I) = (I,B) = (8,1)");
check(pdec(8, 1)  == [14, 8],  "test vector (same col) round-trip: dec(I,B) = (P,I)");

\\ ================================================================================================
\\ (2) ROUND-TRIP over ALL prepared digraphs (distinct letters) — mirrors Rocq play_digraph_roundtrip.
all_fail = 0; all_seen = 0;
for(x = 0, 24, for(y = 0, 24, \
  if(x != y, all_seen++; if(pdec(penc(x,y)[1], penc(x,y)[2]) != [x,y], all_fail++)) \
));
check(all_seen == 600, "there are 25*24 = 600 prepared (distinct) letter-digraphs");
check(all_fail == 0,   "round-trip holds for ALL 600 prepared digraphs (dec . enc = id)");

\\ ---- round-trip over many random keyed squares x random prepared digraphs ----------------------
\\ Helpers take the square SQ (a length-25 vector) as an argument, so no function is DEFINED inside
\\ the loop (the PARI parser rejects `f(x)=...` inside a `for(...)` with `\` continuations).
posOf(SQ, l) = my(k); for(k = 1, 25, if(SQ[k] == l, return(k-1))); -1;
encSQ(SQ, x, y) = my(d = dgenc(posOf(SQ,x), posOf(SQ,y))); [SQ[d[1]+1], SQ[d[2]+1]];
decSQ(SQ, x, y) = my(d = dgdec(posOf(SQ,x), posOf(SQ,y))); [SQ[d[1]+1], SQ[d[2]+1]];

setrand(1);
randsq_fail = 0; tested = 0;
nperm = 25!;
for(t = 1, 200, \
  rp = numtoperm(25, random(nperm)); \
  perm = vector(25, i, rp[i] - 1); \
  tested++; \
  for(r = 1, 12, \
    x = random(25); y = random(25); \
    if(x != y, \
      e = encSQ(perm, x, y); \
      if(decSQ(perm, e[1], e[2]) != [x, y], randsq_fail++) \
    ) \
  ) \
);
check(randsq_fail == 0, concat(concat("round-trip holds for ", tested), " random keyed squares x random prepared digraphs"));

\\ ================================================================================================
\\ (3) RULE-CASE CHECKS — each of the three rules, on POSITIONS, inverts correctly; and note which
\\     rule is an INVOLUTION (rectangle is; the shifts are NOT).
rowcase = 0; colcase = 0; rectcase = 0;
row_fail = 0; col_fail = 0; rect_fail = 0;
for(a = 0, 24, for(b = 0, 24, \
  if(a != b, \
    if(rw(a) == rw(b), rowcase++; \
        e = dgenc(a,b); if(dgdec(e[1],e[2]) != [a,b], row_fail++), \
       rw(a) != rw(b) && cl(a) == cl(b), colcase++; \
        e = dgenc(a,b); if(dgdec(e[1],e[2]) != [a,b], col_fail++), \
       rectcase++; \
        e = dgenc(a,b); if(dgdec(e[1],e[2]) != [a,b], rect_fail++)) \
  ) \
));
check(row_fail  == 0 && rowcase  > 0, concat(concat("SAME-ROW rule: dec.enc = id over all ", rowcase),  " same-row digraphs (cols +1 / -1)"));
check(col_fail  == 0 && colcase  > 0, concat(concat("SAME-COL rule: dec.enc = id over all ", colcase),  " same-col digraphs (rows +1 / -1)"));
check(rect_fail == 0 && rectcase > 0, concat(concat("RECTANGLE rule: dec.enc = id over all ", rectcase)," rectangle digraphs (col swap)"));

\\ ---- the RECTANGLE swap is an INVOLUTION: enc(enc(.)) = id on all rectangle digraphs -----------
rectinv_fail = 0;
for(a = 0, 24, for(b = 0, 24, \
  if(a != b && rw(a) != rw(b) && cl(a) != cl(b), \
    e = dgenc(a, b); \
    if(dgenc(e[1], e[2]) != [a, b], rectinv_fail++) \
  ) \
));
check(rectinv_fail == 0, "RECTANGLE rule is an INVOLUTION: enc.enc = id on every rectangle digraph");

\\ ---- the SHIFT rules are NOT involutions: sr(sr(x)) = x+2 mod5 != x -----------------------------
shift_noninv = 0;
for(x = 0, 4, if(sr(sr(x)) == x, shift_noninv++));   \\ should be 0 (no fixed point of double-shift)
check(shift_noninv == 0, "SHIFT is NOT an involution: sr(sr(x)) = x+2 mod5 != x for all x (needs opposite shift)");

\\ ---- Playfair as a PERMUTATION of the digraph space (no algebraic structure, S-box flavour) -----
\\ The 600 prepared digraphs are permuted bijectively by enc (an element of Sym(600) with no
\\ group/ring law tying digraphs together) — the combinatorial-confusion contrast with linear Hill.
img = List();
for(x = 0, 24, for(y = 0, 24, if(x != y, listput(img, penc(x, y)))));
check(#Set(Vec(img)) == 600, "enc permutes all 600 prepared digraphs (a bijection of digraph space)");

printf("\nplayfair: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("CAS playfair witnesses failed"));
