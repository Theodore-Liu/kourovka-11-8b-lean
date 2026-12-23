# Kourovka 11.8(b) in Lean: blocks of ℂ[G] and irreducible characters


Lean 4 proofs of two `textbook` statements in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f7c94ead8e854bbbda427bf4d1238d3a6074a66a/FormalConjectures/Kourovka/11_8b.lean)
(commit `f7c94ead`), file `Kourovka/11_8b.lean`:

| formal-conjectures declaration | upstream status | proof here |
|---|---|---|
| `Kourovka.«11.8b».irr_equiv_blocks` | `by sorry` | `Kourovka118bLean/Basic.lean` |
| `Kourovka.«11.8b».sameDegrees_iff_algEquiv` | proved from `irr_equiv_blocks` | same file (upstream proof reused) |

`irr_equiv_blocks`: if `ℂ[G] ≃ₐ[ℂ] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ` with every
`d i ≠ 0`, then there is a bijection `Fin n ≃ Irr₁ G` sending `i` to a character of degree
`d i`. The proof makes each block an `FDRep ℂ G`, computes characters by the trace of left
multiplication, shows the blocks are simple and pairwise non-isomorphic with the scalar product
of characters, and shows every simple representation occurs. This is a standard textbook fact
(e.g. Isaacs, *Character Theory of Finite Groups*, Ch. 1-2); the research question of Kourovka
11.8(b) is not addressed.

This repository is not linked from formal-conjectures. Adding a plain GitHub permalink
(`formal_proof using lean4 at "https://github.com/...#L..."`) to `irr_equiv_blocks` is proposed in
[google-deepmind/formal-conjectures#11368](https://github.com/google-deepmind/formal-conjectures/issues/11368)
(open; no pull request has been merged). It is not registered at Palomar:
formal-conjectures requires a Palomar entry only for `research solved` problems, and Palomar
asks for research-level results.

## Layout

- `Challenge.lean`: definitions and both statements copied verbatim (with `sorry`).
- `Solution.lean`: imports the library, which proves both under the same names.
- `Kourovka118bLean/Defs.lean`, `Kourovka118bLean/Basic.lean`.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan) (the toolchain is pinned in
`lean-toolchain`: Lean v4.36.0, Mathlib v4.36.0), Python 3, and `bwrap` for Comparator.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py     # module headers, <= 10,000 lines per file
./scripts/verify-comparator.sh            # Solution proves exactly the Challenge statements
ruby scripts/validate-formalization.rb    # formalization.yaml (needs Ruby)
```

Check against formal-conjectures (statement match and axioms):

```sh
git clone https://github.com/google-deepmind/formal-conjectures fc
git -C fc checkout f7c94ead8e854bbbda427bf4d1238d3a6074a66a
(cd fc && lake exe cache get && lake build FormalConjectures.Kourovka.«11_8b»)
python3 scripts/check_upstream.py fc
```

`check_upstream.py` compiles each proof module inside the formal-conjectures checkout with this
repository's statement copies replaced by the upstream file, and checks
`example : type_of% @<upstream declaration> := @<our proof>` and `#print axioms`.

## Verification output

See `VERIFICATION.md`.

## AI use

All Lean code in this repository was written by Claude Opus 5.5 agents in Claude Code. A
deterministic gate (compile, forbidden-token scan, `#print axioms`, statement match against
formal-conjectures) accepted each file; no model judged its own output. Agreement of
the statements with formal-conjectures was checked mechanically; Jingze Liu reviewed the proof
repository and the verification results but did not audit the statements line by line by hand,
and is responsible for this repository. Details are in `formalization.yaml`.

## Licence

Apache-2.0. The copied definitions, statements and the upstream proof of
`sameDegrees_iff_algEquiv` are from formal-conjectures (Apache-2.0, The Formal Conjectures
Authors).
