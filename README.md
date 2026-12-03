# SubgroupDedekind

Lean 4 / Mathlib formalization of the finite steps by which the author's averaging paper writes mean squares of `L(1, χ)` over subgroups in Dedekind form. The definitions `sawtooth`, `dedekindSum` and `subgroupSum` are copied unchanged from [DedekindSubgroups-lean](https://github.com/jkfarland-bot/DedekindSubgroups-lean).

`dedekindSum h k = s(h, k) = ∑_{r<k} ((r/k))((hr/k))` and `subgroupSum H = S(H, k) = ∑_{h ∈ H} s(h, k)` for a subgroup `H` of `(ℤ/kℤ)ˣ`.

## Statements

- `parity_split`: for `m = 2n`, `(1/n) ∑_{l<n} ζ_m^{(2l+1)i}` is `1` if `m ∣ i`, `-1` if `m ∣ i - n`, and `0` otherwise.
- `index_neg_one`: for `H` of odd order `d` and index `m = 2n` in a cyclic group of order `md`, the index `md/2` of `-1` is `n` modulo `m`.
- `cot_dedekind`: `∑_{a=1}^{k-1} cot(πa/k) cot(πah/k) = 4k s(h, k)` for every `k ≥ 1` and `h` prime to `k`.
- `dedekindSum_order_three`: if `k ∣ h² + h + 1`, then `s(h, k) = (k - 1)/(12k)`, for every `k ≥ 1`.
- `dedekindSum_one`: `s(1, k) = (k - 1)(k - 2)/(12k)`.
- `louboutin_order_three`: for a prime `p` and the subgroup `H₃` of order `3` of `(ℤ/pℤ)ˣ`, `N(H₃, p) = 12 S(H₃, p) - p = -1`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

No `sorry`, no `native_decide`. Every result depends only on `propext`, `Classical.choice` and `Quot.sound`. The export of `Solution` is accepted by the Lean kernel, nanoda and con-ron.

## Scope and limitations

- `parity_split` is stated for roots of unity: with `χ = ψ^j` for a generator `ψ` of the characters trivial on `H`, the odd characters are the odd `j`, and the identification is documented, not formalized.
- The classical formula `L(1, χ) = (π/2p) ∑ χ(a) cot(πa/p)` that turns `cot_dedekind` into `M(p, H) = (2π²/p) ∑_{h ∈ H} s(h, p)` is quoted, not formalized.
- `cot_dedekind` uses Mathlib's `Real.cot`; the term `a = 0` of the sum over `range k` is `cot 0 = 0` in Lean, and the statement sums over `1 ≤ a < k`.

## Sources and novelty

The statements come from *Mean squares of Dirichlet L-functions at s = 1 over characters of fixed order and over subgroups* (the author's averaging paper). The table of sources, by Lean name, is in `formalization.yaml`. The cotangent formula is classical (Eisenstein; see Rademacher and Grosswald, Dedekind Sums, Ch. 2), as is `s(1, k)`. For a prime modulus, `2S(H₃, p) = (p - 1)/6` is Louboutin's (Bull. Korean Math. Soc. 56, 2019, Theorem 3), and `N(H₃, p) = -1` is his Corollary 8 (Publ. Math. Debrecen 106, 2025). The form of `dedekindSum_order_three` for every modulus `k` was not found in the sources searched; novelty is claimed only relative to that search. The proof here uses neither reciprocity nor Dedekind's congruences: it goes through the cotangent formula and the identity `cot x cot y + cot y cot z + cot z cot x = 1` for `x + y + z ∈ πℤ`. A companion paper is in preparation.

## Authorship

The mathematics and the statements are the author's, who chose the scope. The Lean code was drafted and repaired with the help of an AI system (Claude, Anthropic) and is checked by the kernels named above. No external referee has reviewed the formalization. Apache License 2.0.

## Citation

`CITATION.cff` has the entry. The Zenodo DOI is added at the first release.
