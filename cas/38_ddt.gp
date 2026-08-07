\\ CAS witness (PARI/GP) for the differential & linear cryptanalysis framework (task #42).
\\ Cross-confirms rocq-proofs/DifferentialCryptanalysis.v and ciphering/rocq/theory/DiffCryptDemo.v:
\\   - the DDT row-sum (each fixed input difference partitions the m inputs, so a DDT row sums to m);
\\   - AFFINE => differential uniformity DU = m (a linear map has no differential resistance);
\\   - the EVEN-MODULUS collapse DU(x^2 mod 26) = 26 (the framework's re-derivation of cas/33's
\\     finding: nonlinearity alone does not buy differential strength over an even modulus);
\\   - concrete DU and linear-proxy values for the corpus S-boxes, matching the Rocq vm_compute:
\\       Glacis sbox8 over Z/26 : DU = 5,  lin_best = 16
\\       keyed lookup over Z/26 : DU = 10, lin_best = 14
\\       diff8 perm over Z/8    : DU = 4
\\ The linear proxy here is the SAME affine-predictability count as Rocq lin_best (max over masks of
\\ #{x : (b*f(x) - a*x) mod m == c}), NOT complex-character Fourier linearity (out of scope, as the
\\ Rocq file states).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
md(x, m) = ((x % m) + m) % m;

\\ ------------------------------------------------------------------------------------------------
\\ Generic DDT / DU / linear-proxy over Z/m, mirroring the Rocq definitions exactly.
\\ ddtcell: one DDT cell; ddu: differential uniformity (max over dx=1..m-1, dy over 0..m-1);
\\ lincell: one affine-predictability count; linbest: max over a=0..m-1, b=1..m-1, c=0..m-1.
ddtcell(f, m, dx, dy) = sum(x = 0, m - 1, md(f(x + dx) - f(x), m) == dy);
ddu(f, m)     = vecmax(vector(m - 1, dx, vecmax(vector(m, dy, ddtcell(f, m, dx, dy - 1)))));
lincell(f, m, a, b, c) = sum(x = 0, m - 1, md(b * f(x) - a * x, m) == c);
linbest(f, m) = vecmax(vector(m, a, vecmax(vector(m - 1, b, vecmax(vector(m, c, lincell(f, m, a - 1, b, c - 1)))))));

\\ ------------------------------------------------------------------------------------------------
\\ (1) DDT ROW-SUM: for any fixed dx, summing the DDT cells over all output differences dy gives m.
\\     Matches Rocq ddt_row_sum. Checked on the affine map and on Glacis sbox8 (over Z/26), dx = 1..5.
rowsum(f, m, dx) = sum(dy = 0, m - 1, ddtcell(f, m, dx, dy));
fa26(x) = md(5 * x + 3, 26);                          \\ an affine S-box over Z/26
sbox8 = [7,19,2,25,11,0,17,9,22,4,14,1,20,13,6,24,3,15,8,23,10,21,5,18,12,16];
fs(x) = sbox8[md(x, 26) + 1];                          \\ Glacis sbox8 as a map on Z/26
rows_ok = sum(dx = 1, 5, (rowsum(fa26, 26, dx) == 26) && (rowsum(fs, 26, dx) == 26));
check(rows_ok == 5, "DDT row-sum = m for every dx (affine + sbox8 over Z/26, dx = 1..5)");

\\ ------------------------------------------------------------------------------------------------
\\ (2) AFFINE => DU = m: the affine map's difference (a*dx) mod m is constant in x, so one cell
\\     holds all m inputs. Matches Rocq affine_du_max (and affine_lin_best_max for the linear side).
check(ddu(fa26, 26) == 26,     "affine 5x+3 over Z/26 has DU = 26 (fully linear, no differential resistance)");
check(linbest(fa26, 26) == 26, "affine 5x+3 over Z/26 has lin_best = 26 (a linear relation predicts every input)");

\\ ------------------------------------------------------------------------------------------------
\\ (3) EVEN-MODULUS COLLAPSE: x^2 mod 26 has DU = 26 despite being nonlinear, because at dx = 13
\\     (= m/2) the difference (x+13)^2 - x^2 == 13 for EVERY x (2*13 == 0 mod 26). Matches Rocq
\\     sq_du_26 / sq_even_du_max, and reproduces cas/33's honest finding.
fsq(x) = md(x * x, 26);
coll13 = sum(x = 0, 25, md(fsq(x + 13) - fsq(x), 26) == 13);
printf("     [even-modulus collapse]  x^2 mod 26: all %d of 26 inputs share the difference at dx=13\n", coll13);
check(coll13 == 26,          "x^2 mod 26: all 26 inputs collapse to one difference at dx = 13 (m/2)");
check(ddu(fsq, 26) == 26,    "x^2 mod 26 is differentially degenerate: DU = 26 (nonlinearity != strength over even m)");

\\ ------------------------------------------------------------------------------------------------
\\ (4) CONCRETE S-BOX NUMBERS — must equal the Rocq vm_compute values in DiffCryptDemo.v.
kwperm = [2,8,15,7,4,17,10,24,0,1,3,5,6,9,11,12,13,14,16,18,19,20,21,22,23,25];
fk(x) = kwperm[md(x, 26) + 1];                          \\ keyed-lookup alphabet over Z/26
diff8 = [3,7,0,5,1,6,2,4];
fp8(x) = diff8[md(x, 8) + 1];                           \\ diffusion permutation over Z/8
du_s = ddu(fs, 26); du_k = ddu(fk, 26); du_p = ddu(fp8, 8);
lin_s = linbest(fs, 26); lin_k = linbest(fk, 26);
printf("     [S-box DU]        sbox8/Z26 = %d   keyed-lookup/Z26 = %d   diff8/Z8 = %d   (26 / 8 = fully linear)\n", du_s, du_k, du_p);
printf("     [S-box lin_best]  sbox8/Z26 = %d   keyed-lookup/Z26 = %d\n", lin_s, lin_k);
check(du_s == 5,   "Glacis sbox8 over Z/26 has DU = 5 (matches Rocq sbox8_du)");
check(du_k == 10,  "keyed-lookup alphabet over Z/26 has DU = 10 (matches Rocq kwperm_du)");
check(du_p == 4,   "diff8 permutation over Z/8 has DU = 4 (matches Rocq p8perm_du)");
check(lin_s == 16, "Glacis sbox8 over Z/26 has lin_best = 16 (matches Rocq sbox8_lin_best)");
check(lin_k == 14, "keyed-lookup alphabet over Z/26 has lin_best = 14 (matches Rocq kwperm_lin_best)");
\\ the security-relevant gap: nonlinear S-boxes beat the affine/x^2 ceiling on both measures
check(du_s < 26 && du_k < 26 && du_p < 8,     "all nonlinear S-boxes have DU < m (genuine differential resistance)");
check(lin_s < 26 && lin_k < 26,               "both Z/26 nonlinear S-boxes have lin_best < m (no perfect linear relation)");

printf("\nddt: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("DDT / differential-linear witnesses failed"));
