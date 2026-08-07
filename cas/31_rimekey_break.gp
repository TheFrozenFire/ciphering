\\ CAS witness (PARI/GP) for the Rimekey v1 CIPHERTEXT-ONLY BREAK (task #34 / Rimekey #1).
\\ Cross-confirms the Rocq theorem rimekey_v1_broken (rocq/theory/HandCipher.v, Part 4):
\\ Rimekey v1's keystream k_i = (c_{i-1}+c_{i-2}) mod 26 contains NO secret, so an attacker
\\ holding ONLY the ciphertext recovers p_i = (c_i - c_{i-1} - c_{i-2}) mod 26 for every
\\ i >= 2, with no key. Only the two primer-driven positions (keyspace 26^2 = 676) are hidden.
\\
\\ Same model as cas/25_rimekey.gp: c_i = (p_i + k_i) mod 26; k_i = primer_i for i<2 else
\\ (c_{i-1}+c_{i-2}) mod 26 (1-indexed here, so "i<2" is i<=2, "i>=2" is i>=3).

ok = 0; fail = 0;
check(cond, name) = if(cond, ok++; printf("  ok  %s\n", name), fail++; printf(" FAIL %s\n", name));
m26(x) = ((x % 26) + 26) % 26;

\\ ---- honest encryption (identical to cas/25_rimekey.gp) --------------------------------------
rk_enc(p, primer) = my(n=#p, c=vector(#p), ki=0); for(i=1, n, \
  if(i <= 2, ki = primer[i], ki = m26(c[i-1] + c[i-2])); \
  c[i] = m26(p[i] + ki)); c;

\\ ---- THE ATTACK: recover plaintext from CIPHERTEXT ALONE, using NO key/primer -----------------
\\ For i>=3 (0-indexed i>=2) the keystream is a public function of ciphertext, so p is exact.
\\ For i<=2 the attacker has no primer; we mark those positions with a sentinel (-1 = unknown).
rk_attack(c) = my(n=#c, p=vector(#c)); for(i=1, n, \
  if(i <= 2, p[i] = -1, p[i] = m26(c[i] - c[i-1] - c[i-2]))); p;

\\ ================================================================================================
\\ (1) THE BREAK: over many random (primer, message) pairs, the keyless attacker reproduces the
\\     plaintext at EVERY position i>=3 (0-indexed >=2). No key was used.
setrand(1); brk_fail = 0;
for(t = 1, 1000, \
  n = 3 + random(40); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  ct = rk_enc(msg, pr); \
  rec = rk_attack(ct); \
  for(i = 3, n, if(rec[i] != msg[i], brk_fail++)));
check(brk_fail == 0, "keyless attacker recovers plaintext at ALL positions i>=3 (v1 is broken)");

\\ ================================================================================================
\\ (2) THE PRIMER IS THE ONLY SECRET: positions 1,2 are NOT determined by ciphertext alone.
\\     Two DIFFERENT primers on the SAME plaintext yield ciphertexts whose keyless-recovered
\\     tails (i>=3) are identical, but whose true first two plaintext letters are only knowable
\\     with the primer. We confirm the keyspace protecting the head is exactly 26^2 by showing
\\     that trying all 676 primers, exactly one reproduces a known 2-letter plaintext head.
\\ Brute force the 2-letter primer with single-line sum() (nested for-loop newlines confuse gp's
\\ line parser and get SKIPPED -> a vacuous pass; sum() keeps each count on one logical line).
setrand(2); head_fail = 0;
for(t = 1, 200, \
  n = 5 + random(20); \
  msg = vector(n, i, random(26)); \
  pr = [random(26), random(26)]; \
  ct = rk_enc(msg, pr); \
  hits = sum(a = 0, 25, sum(b = 0, 25, (m26(ct[1] - a) == msg[1]) && (m26(ct[2] - b) == msg[2]))); \
  if(hits != 1, head_fail++));
check(head_fail == 0, "exactly 1 of the 26^2=676 primers matches the true 2-letter head (keyspace=676)");

\\ ================================================================================================
\\ (3) CROSSWALK with the Rocq HELLO vector (rocq/theory/HandCipher.v). primer DO=[3,14],
\\     plaintext HELLOWORLD; ciphertext pinned as [10;18;13;16;17;3;8;2;21;0]. The keyless
\\     attacker must reproduce plaintext positions 3..10 (0-indexed 2..9) EXACTLY.
primer_DO = [3, 14];
msg_HELLO = [7, 4, 11, 11, 14, 22, 14, 17, 11, 3];
ct_HELLO  = rk_enc(msg_HELLO, primer_DO);
check(ct_HELLO == [10,18,13,16,17,3,8,2,21,0], "HELLO ciphertext matches the Rocq pin (cross-tool agreement)");
rec_HELLO = rk_attack(ct_HELLO);
check(vector(8, i, rec_HELLO[i+2]) == vector(8, i, msg_HELLO[i+2]), \
  "keyless attack recovers HELLO plaintext positions 3..10 verbatim (matches rimekey_v1_broken_HELLO)");

printf("\nrimekey break: %d ok, %d fail\n", ok, fail);
if(fail > 0, error("Rimekey v1 break witnesses failed"));
