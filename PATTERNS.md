# PATTERNS.md — human patterns for hand ciphers

A catalog of the building blocks a person uses to encipher **by hand**, cut by what each one does for
the human — not by cipher family. The lens throughout is **working memory**: a good pattern moves work
off the head and onto the paper, grows a big thing from a small thing, and forgives small mistakes.

The patterns are drawn from the American Cryptogram Association (ACA) cipher-type set (the ~59 types in
*The Cryptogram*; the *ACA and You* handbook) and from this repository's own designs and proofs. The ACA
publishes one recipe per cipher type; this document re-cuts those recipes into the smaller, reusable
**mechanisms** that recur across them, so they can be studied and combined on their own.

The goal is composition: a real hand cipher is a stack — a **surface** to work on, a **built alphabet**,
a **key that grows itself**, a **combine step**, and (optionally) **mixing**. The last section shows how
the pieces layer.

---

## The lens — five properties every pattern must keep

A pattern earns its place only if it holds these (from `notes/hand-cipher-design.md`). They are the human
cost, not the security:

1. **Scan, don't compute.** Every operation is a lookup on a surface, never mental arithmetic.
2. **Rebuild, don't remember.** Memorize a *small* key; reconstruct any big table on paper each time.
3. **Grow the key.** A short secret must expand into a long one, using material already on the page.
4. **Forgive error.** A slip should damage a short, bounded stretch — then heal — not the whole message.
5. **Keep a rhythm.** Uniform work per letter, no backtracking, so the hand finds a steady pace.

> **The atomic move — "sum on the square."** Whenever this document says *add two letters*, it means a
> lookup, never numbers: **find the first letter's row, slide across to the second letter's column, read
> the cell.** A person never maps letters to numbers. Every pattern below is built from this one move.

---

## Index — names and one-line summaries

### A. Surfaces — external memory you scan
| Pattern | One line |
|---|---|
| **Tabula recta** | 26×26 grid of shifted alphabets; combine letters by row-then-column. |
| **Cipher slide** | Two alphabets, one sliding; set the shift by aligning a letter, read across. |
| **Polybius square** | 5×5 grid; each letter becomes a row/column pair. |
| **Keyed strip** | A mixed A–Z read against a straight A–Z; one lookup swaps a letter. |
| **Paired squares** | Two/four 5×5 squares for looking up letter *pairs* at once. |
| **Straddling row** | A 10-wide row; common letters get one digit, rare ones two — self-marking. |

### B. Building an alphabet — grow a permutation from a small key
| Pattern | One line |
|---|---|
| **Keyword alphabet** | Write the keyword (no repeats), then the rest of A–Z in order. |
| **Columnar mix** | Write that alphabet into a grid under a numbered keyword; read off by columns. |
| **Key-number order** | Number the keyword's letters alphabetically; use the numbers to reorder. |
| **Square fill** | Fill a 5×5/6×6 with the keyword then the leftover letters. |

### C. Growing the key — short seed into a long key (the engine)
| Pattern | One line |
|---|---|
| **Repeat** | Cycle a keyword over and over. Simple; but it repeats (a weakness). |
| **Plaintext feedback** | The key is the primer, then the plaintext itself. |
| **Ciphertext feedback** | The key is the primer, then the ciphertext itself (self-healing). |
| **Lagged sum** | Each new key value = sum of the last two, keep the final digit/letter. |
| **Running text** | Use a shared book or poem line as the key. |
| **Progressive shift** | Slide the whole keyword by a fixed step each pass. |
| **Interrupt** | Restart the key whenever a chosen trigger letter appears. |

### D. Combine — how the message meets the key
| Pattern | One line |
|---|---|
| **Shift-add** | Cell at (message row, key column). |
| **Reciprocal (Beaufort)** | Key row, find the message, read the column — same tool deciphers. |
| **Self-inverse (Porta)** | 13 mirror rows; enciphering and deciphering are the same act. |
| **Digit shift** | Shift by a digit 0–9 instead of a letter. |
| **Pair rules (Playfair)** | Same-row / same-column / rectangle rules on a 5×5, two letters at a time. |

### E. Fractionation — split a letter, mix the parts
| Pattern | One line |
|---|---|
| **Split to coordinates** | Turn each letter into its two square coordinates. |
| **Separate & recombine** | Lay the coordinates in rows, read them back in a new order into new letters. |
| **Morse split** | Letter → Morse → regroup the dots and dashes into new letters. |
| **Block it (seriation)** | Do the split/mix in fixed-width blocks so the work stays local. |

### F. Transposition — move positions, keep the letters
| Pattern | One line |
|---|---|
| **Columnar** | Write in rows under a keyword; read the columns in key-number order. |
| **Route / rail** | Write in a zigzag or path; read out along a different path. |
| **Grille** | Write through the holes of a mask, turning it between fills. |
| **Disrupt** | Insert breaks so the block pattern is not clean. |

### G. Robustness — properties that forgive the hand
| Pattern | One line |
|---|---|
| **Self-heal** | A single error damages a bounded window, then the text realigns. |
| **Look just behind** | Each step reads only the last letter or two — a tiny, fixed working set. |
| **One tool both ways** | The same surface enciphers and deciphers (no second thing to learn). |
| **Stream, don't stage** | Work letter-by-letter with no whole-message layout, to keep the rhythm. |

### H. Discipline — how you hold state in your head
| Pattern | One line |
|---|---|
| **Rebuild the table** | Carry a keyword in your head; the 26-letter table lives only on scratch paper. |
| **Finger is the state** | The one thing you track is *where you are*; the page holds the history. |
| **Fives** | Write output in groups of five to keep your place and catch drift. |
| **Check as you go** | Decipher each finished line to catch a slip early (self-heal makes this cheap). |

---

## The patterns in detail

Each entry: **what it does · how the hand does it (as scans) · what it costs · what it layers with ·
where the ACA uses it.**

### A. Surfaces

**Tabula recta.** The core surface: 26 rows, each the alphabet shifted one more place. *Do:* to combine
two letters, find one on the side, slide to the other on the top, read the crossing cell. *Costs:* draw
26 rows once (each row is "start one letter later"); after that it is pure scanning. *Layers with:*
every combine step, both feedback keys. *ACA:* Vigenère, Variant, Beaufort, Gronsfeld, Porta, Autokey.

**Cipher slide.** The same idea as a moving strip instead of a grid: a fixed A–Z with a second A–Z
sliding beneath it. *Do:* slide so the key letter sits under `A`; read the message letter's partner
below. *Costs:* two strips; less to draw than the full square, but you re-slide each step. *Layers with:*
shift-add, running text. *ACA:* Saint-Cyr slide (the schoolbook Vigenère aid).

**Polybius square.** A 5×5 grid keyed with a word (I/J share a cell). *Do:* each letter becomes its
*row digit* and *column digit*. *Costs:* memorize a keyword; rebuild the 25-cell square. *Layers with:*
split-to-coordinates, digit keys, pair squares. *ACA:* Polybius, Nihilist, Checkerboard, Bifid, Playfair.

**Keyed strip.** A single mixed alphabet written under a straight one. *Do:* find a letter on top, read
its partner below (one swap). *Costs:* one keyword to rebuild the mixed row. *Layers with:* any combine
step (it swaps the alphabet the square uses). *ACA:* Simple Substitution (Aristocrat/Patristocrat),
Quagmire, keyed Vigenère.

**Paired squares.** Two (or four) 5×5 squares placed side by side to look up a *pair* of letters at
once. *Do:* find the first letter in one square, the second in another, read the two partners by a fixed
rule. *Costs:* two keywords, two squares — heavier. *Layers with:* pair rules, fractionation. *ACA:*
Two-Square, Four-Square, Bazeries.

**Straddling row.** A row of ten columns where the most common letters take one digit and the rest take
two; the layout makes the digit stream self-separating. *Do:* read each letter's short or long digit
code straight off the row. *Costs:* remember which letters are "short." *Layers with:* lagged sum, digit
keys. *ACA:* Straddling Checkerboard (the VIC family).

### B. Building an alphabet

**Keyword alphabet.** *Do:* write your keyword, skipping any letter already written; then write the rest
of A–Z in order, skipping letters used. *Costs:* one word in the head; two passes on paper. *Note:* the
tail stays near normal order — a weakness the columnar mix fixes. *Layers with:* keyed strip, square
fill. *ACA:* keying for Substitution, Vigenère-keyed-alphabet, Playfair.

**Columnar mix.** *Do:* write the keyword-started alphabet into a grid under a numbered keyword, then
read the columns off in number order. *Costs:* one more grid than the plain keyword method; mixes the
*whole* alphabet, not just the front. *Layers with:* keyword alphabet (it is the follow-on step). *ACA:*
keyed-alphabet ciphers that want a thorough mix.

**Key-number order.** *Do:* number the keyword's letters by their alphabetical order (ties left to
right); those numbers give a reordering you apply anywhere. *Costs:* trivial once the keyword is known.
*Layers with:* columnar transposition, columnar mix — it is the same numbering, reused. *ACA:* Columnar,
Myszkowski, Nihilist transposition.

**Square fill.** *Do:* write the keyword into a 5×5 (or 6×6 with digits), then fill the rest in order.
*Costs:* one keyword. *Layers with:* Polybius square, pair squares. *ACA:* Playfair, Polybius, Bifid.

### C. Growing the key

**Repeat.** *Do:* write the keyword again and again beneath the message. *Costs:* the least of any;
*but* it repeats with the keyword's length, which is the classic break (Kasiski). Use only as a
teaching baseline. *Layers with:* any combine step. *ACA:* Vigenère, Gronsfeld, Beaufort.

**Plaintext feedback.** *Do:* after a short primer, the key for each letter is the *plaintext* letter
a step back. *Costs:* nothing to carry but the primer; the message extends the key for free. *Weakness:*
the key is plaintext, so it carries plaintext's habits. *Layers with:* look-just-behind, shift-add.
*ACA:* Autokey (plaintext form).

**Ciphertext feedback.** *Do:* after the primer, the key for each letter is the *ciphertext* a step (or
two) back — which is already written on the page. *Costs:* the primer only. *Strength:* the key looks
random, and both people can regenerate it from the ciphertext, so it **self-heals**. *Layers with:*
self-heal, lagged sum, keyed strip. *ACA:* Autokey (ciphertext form); this repo's Rimekey.

**Lagged sum.** *Do:* start from a few key values; each next value = the last two added (sum on the
square, or add two digits and keep the units). *Costs:* a short numeric or letter seed; the rule is one
line. *Strength:* a long, non-repeating key from a tiny seed. *Layers with:* ciphertext feedback, digit
keys, straddling row. *ACA:* Gromark, VIC chain addition.

**Running text.** *Do:* use a book passage or poem both people know as the key, letter for letter.
*Costs:* no keyword — but you must share the exact text and starting point. *Layers with:* cipher slide,
shift-add. *ACA:* Running Key.

**Progressive shift.** *Do:* each time the keyword restarts, also slide it a fixed number of places.
*Costs:* remember the step size. *Effect:* stretches the repeat period. *Layers with:* repeat, shift-add.
*ACA:* Progressive Key.

**Interrupt.** *Do:* restart the keyword whenever a chosen trigger letter occurs in the text. *Costs:*
remember the trigger. *Effect:* breaks the clean period. *Layers with:* repeat. *ACA:* Interrupted Key.

### D. Combine

**Shift-add.** *Do:* find the message letter on the side, the key letter on top, read the crossing cell.
*Costs:* one scan per letter. *Reverse:* find the key letter on top, run down to the ciphertext, read
the side label. *Layers with:* every key-growing pattern. *ACA:* Vigenère, Autokey, Gronsfeld.

**Reciprocal (Beaufort).** *Do:* find the key letter's row, find the message letter along it, read the
column heading. *Costs:* one scan; the same procedure deciphers. *Layers with:* one-tool-both-ways.
*ACA:* Beaufort, Variant.

**Self-inverse (Porta).** *Do:* use a 13-row table paired so that enciphering a letter and deciphering
it are the identical act. *Costs:* half the table; you never track which direction you are going.
*Layers with:* one-tool-both-ways. *ACA:* Porta, Portax.

**Digit shift.** *Do:* shift by a number 0–9 (from a digit key) instead of a letter — move that many
places along the row. *Costs:* count small steps instead of a letter lookup. *Layers with:* lagged sum,
Polybius numbers. *ACA:* Gronsfeld, Nihilist.

**Pair rules (Playfair).** *Do:* take letters two at a time in a 5×5; if they share a row, take the
letters to their right; a column, the ones below; else the corners of their rectangle. *Costs:* three
short rules and a keyed square. *Layers with:* square fill, paired squares. *ACA:* Playfair, Two-Square.

### E. Fractionation

**Split to coordinates.** *Do:* on a 5×5, write each letter's row digit and column digit. *Costs:* the
square; you now handle twice as many symbols. *Layers with:* separate-and-recombine, digit keys. *ACA:*
Polybius, Nihilist.

**Separate & recombine.** *Do:* write all the row digits in one line and all the column digits below,
then read the columns of digits back **in a new order** and turn each new pair back into a letter.
*Costs:* scratch paper and the whole message laid out — this breaks the streaming rhythm. *Effect:* one
input letter now touches several output letters (real mixing). *Layers with:* block-it. *ACA:* Bifid,
Trifid.

**Morse split.** *Do:* write each letter as Morse, string the dots/dashes together, then regroup them
into fixed lengths and read each group as a new letter. *Costs:* know Morse; scratch space. *Layers
with:* block-it. *ACA:* Fractionated Morse.

**Block it (seriation).** *Do:* apply the split/mix within fixed-width blocks (e.g. every 10 letters)
rather than the whole message. *Costs:* mark the blocks. *Effect:* keeps the fractionation *local*, so
an error stays in its block. *Layers with:* every fractionation pattern. *ACA:* Seriated Playfair, block
Bifid.

### F. Transposition

**Columnar.** *Do:* write the message in rows under a keyword; number the columns by key order; copy
out column by column in that order. *Costs:* one keyword; the whole message on a grid. *Layers with:*
key-number order, substitution (do one then the other). *ACA:* Complete/Incomplete Columnar, Myszkowski,
AMSCO, Cadenus.

**Route / rail.** *Do:* write the message along a path (a zigzag of N rails, or a spiral), then read it
off along a different path (row by row). *Costs:* a small grid; no keyword needed for the plain forms.
*Layers with:* columnar. *ACA:* Rail-fence, Route.

**Grille.** *Do:* lay a card with holes over a grid, write through the holes, turn the card a quarter,
write again, until full; read the grid straight. *Costs:* carry the physical mask (or its hole pattern).
*Layers with:* columnar. *ACA:* Turning Grille, Swagman.

**Disrupt.** *Do:* insert deliberate breaks or partial fills so the column pattern is not a clean
rectangle. *Costs:* remember the disruption rule. *Effect:* removes the regularity an attacker anagrams
against. *Layers with:* columnar. *ACA:* Disrupted transposition.

### G. Robustness (properties, not steps)

**Self-heal.** A single miswritten letter damages only a bounded window — the letter itself plus the
few that use it as key — then the text realigns. *Comes from:* ciphertext feedback / lagged keys read a
*bounded* distance back. *Why it matters:* removes the need to be perfect. *ACA:* ciphertext Autokey.

**Look just behind.** Each step needs only the last letter or two, always visible on the page. *Comes
from:* short-lookback feedback. *Why it matters:* your working set is tiny and fixed, regardless of
message length.

**One tool both ways.** The same surface, run the same way, enciphers and deciphers. *Comes from:*
reciprocal / self-inverse combines. *Why it matters:* one thing to learn, no "which direction" state.

**Stream, don't stage.** Work strictly left to right with no whole-message layout. *Comes from:*
substitution-style combines (not fractionation/transposition). *Why it matters:* keeps the hand's rhythm
and confines errors.

### H. Discipline (how you hold state)

**Rebuild the table.** Keep only a keyword in your head; draw the 26-letter table or square on scratch
paper for the session and destroy it after. *Why:* a small secret, no big thing to memorize or store.

**Finger is the state.** The single piece of "state" is where you are; mark it with a finger or a tick.
The page holds all the history you need to look back at.

**Fives.** Write output in groups of five. *Why:* the grouping keeps your place, makes counting easy,
and exposes a dropped or doubled letter.

**Check as you go.** Decipher each finished group or line before moving on. *Why:* self-heal makes a
found error cheap to fix — it only cost a few letters.

---

## Layering — how the patterns stack into a cipher

A hand cipher is a **stack**, chosen one layer at a time. Read top to bottom as "what do I work on →
what alphabet → how does the key grow → how do I combine → do I also mix positions/values."

```
Surface (A)      pick where you scan            → tabula recta / square / slide
Alphabet (B)     grow a permutation from a word → keyword alphabet (+ columnar mix)
Key growth (C)   grow a long key from a seed    → repeat | plaintext fb | ciphertext fb | lagged sum
Combine (D)      message meets key              → shift-add | reciprocal | pair rules
Mixing (E/F)     optional: spread structure     → fractionation and/or transposition
Robustness (G)   falls out of the choices above → self-heal, one-tool-both-ways, stream
Discipline (H)   how you run it                 → rebuild, finger-state, fives, check
```

**Worked stacks:**

- **Vigenère** = tabula recta + keyword alphabet(plain) + **repeat** + shift-add. Cheapest; repeats.
- **Autokey** = tabula recta + plain alphabet + **plaintext feedback** + shift-add + self-heal. A word
  buys a message-long key.
- **Nihilist** = keyed square + **repeat** (digit key) + split-to-coordinates + digit shift. Layering a
  substitution surface under an additive key.
- **Bifid** = keyed square + split-to-coordinates + **separate & recombine** + block-it. Trades the
  streaming rhythm for real value mixing.
- **Rimekey** (this repo) = tabula recta + **keyword alphabet** + **ciphertext feedback** (lagged sum of
  the two previous ciphertext letters) + shift-add + self-heal. The keyword grows into a message-long,
  non-repeating, self-healing key.

**Rules of thumb for combining:**

1. **One expander only.** Pick a single key-growth pattern (C). Stacking two rarely adds strength and
   quickly breaks the rhythm.
2. **Mix costs the rhythm.** Fractionation (E) and transposition (F) need the whole message laid out, so
   they break streaming and confine you to short messages — spend them only when you need value/position
   spreading, and prefer **block-it** to keep errors local.
3. **Keep the key's reach short.** A key that looks only a letter or two back gives you **self-heal**
   for free; a key that accumulates without bound (a growing running total) loses it — a bad trade for a
   human.
4. **Prefer reciprocal combines** (D) when you can: one tool, no direction to track.
5. **Every added layer must still pass the five properties.** If a layer forces mental math, a big thing
   to memorize, or an unbounded error, it is not a hand pattern — redesign it as a scan.

---

## ACA cross-reference

The ACA groups its ~59 types by *recipe*; this repo (`ROADMAP.md`) groups them into six **structural
classes**. Those classes line up with the pattern roles here:

| ACA structural class (`ROADMAP.md`) | Pattern roles in play |
|---|---|
| Translation / Vigenère family | Surface (A) + Key growth (C) + Shift/reciprocal combine (D) |
| Substitution / linear | Keyed strip (A) + Keyword alphabet (B) + combine (D) |
| Polygraphic | Square fill (B) + Paired squares (A) + Pair rules (D) |
| Fractionation | Split / separate-and-recombine (E) |
| Transposition | Columnar / route / grille (F) |
| Keystream & autokey | Key growth (C) + Robustness (G) — the frontier |

Primary sources: the ACA cipher-type list and the *ACA and You* handbook
(<https://www.cryptogram.org/resource-area/cipher-types/>); this repo's `notes/hand-cipher-design.md`
(the five properties) and `ROADMAP.md` (the structural classes). Every pattern here is one mechanism
lifted out of those recipes so it can be reused and layered on its own.
