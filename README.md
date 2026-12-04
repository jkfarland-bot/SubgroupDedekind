# SubgroupDedekind

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24808664.svg)](https://doi.org/10.5281/zenodo.24808664)

Lean 4 / Mathlib formalization of finite results on sawtooth sums that arise in mean values of `L(1, χ)` over characters of order `2^a` and over subgroups: the Maillet determinant at every level `2^a`, factored through the odd characters with its sign; the cotangent formula for Dedekind sums and its consequence `N(H₃, p) = -1`; parity-split orthogonality; and the Gauss and Jacobi sum identities at the levels `2^a`. The definitions `sawtooth`, `dedekindSum` and `subgroupSum` are copied unchanged from [DedekindSubgroups-lean](https://github.com/jkfarland-bot/DedekindSubgroups-lean); Gauss and Jacobi sums are Mathlib's `gaussSum` and `jacobiSum`.

`dedekindSum h k = s(h, k) = ∑_{r<k} ((r/k))((hr/k))` and `subgroupSum H = S(H, k) = ∑_{h ∈ H} s(h, k)` for a subgroup `H` of `(ℤ/kℤ)ˣ`. `maillet n` is the matrix `(⟨(4t+1)(4j+1)/n⟩ - 1/2)` indexed by `S = {j mod n : j ≡ 1 (mod 4)}` through `t ↦ 4t + 1`; `mailletInt n = 2n · maillet n` has integer entries. `bernoulliOne ψ = (1/n) ∑_{0 ≤ x < n} ψ(x) x` for `ψ : MulChar (ZMod n) ℂ`.

## Statements

- `maillet_factorization`: for `n = 2^a`, `a ≥ 2`: `det M = (-1)^{e(n)} ∏_{ψ odd} B_{1,ψ}/2`, the product over the odd characters `ψ : MulChar (ZMod n) ℂ`, with `B_{1,ψ} = (1/n) ∑_{0 ≤ x < n} ψ(x) x`, where `e(n) = 0` for `n = 4, 8` and `e(n) = n/8 - 1` for `n ≥ 16`; this is `(n/4 - 2)/2` read with truncated (natural-number) subtraction and division, which Lean writes as `(2 ^ b - 2) / 2` for `n = 2^{b+2}`.
- `maillet_dets`: `det maillet n = -1/4, 1/8, -1/16, -1/32, -17/64` for `n = 4, 8, 16, 32, 64`.
- `parity_split`: for `m = 2n`, `(1/n) ∑_{l<n} ζ_m^{(2l+1)i}` is `1` if `m ∣ i`, `-1` if `m ∣ i - n`, and `0` otherwise.
- `cot_dedekind`: `∑_{a=1}^{k-1} cot(πa/k) cot(πah/k) = 4k s(h, k)` for every `k ≥ 1` and `h` prime to `k`.
- `dedekindSum_order_three`: if `k ∣ h² + h + 1`, then `s(h, k) = (k - 1)/(12k)`, for every `k ≥ 1`.
- `louboutin_order_three`: for a prime `p` and the subgroup `H₃` of order `3` of `(ℤ/pℤ)ˣ`, `N(H₃, p) = 12 S(H₃, p) - p = -1`.
- `gaussSum_quadratic_sq`: at exact order `2^a`, `a ≥ 2`, and `ψ` primitive: `χ^{2^{a-1}}` is even, its Gauss sum squares to `|F|`, and `τ(χ)^{2^a} = |F| ∏_{s<a-1} J(χ^{2^s}, χ^{2^s})^{2^{a-1-s}}`.
- `gaussSum_mul_star`: for distinct `χ ≠ χ'` with values in `ℂ`, `τ(χ) · conj τ(χ') = χ'(-1) J(χ, χ̄') τ(χ χ̄')`.

Toolchain: `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
python3 check/statements.py
```

No `sorry`, no `native_decide`. Every result depends only on `propext`, `Classical.choice` and `Quot.sound`. The export of `Solution` is accepted by the Lean kernel, nanoda and con-ron.

## Scope and limitations

- `maillet_factorization` proves the factorization for every `a ≥ 2`. The proof diagonalizes the matrix by the odd characters restricted to `S = {j ≡ 1 (mod 4)}`, which are orthogonal there, and computes the sign of `ψ ↦ ψ⁻¹` on the odd characters from the two real ones (via `ZMod.orderOf_five`). The nonvanishing of every `B_{1,ψ}`, hence `det M ≠ 0` for every `a`, is not formalized (Mathlib has no `L(0, ψ) = -B_{1,ψ}`); `maillet_dets` gives the values, and so the nonvanishing, for `n ≤ 64`.
- `maillet_dets` is proved by integer certificates checked with `decide` (rows and columns 4 and 11 swapped first at `n = 64`), independently of the factorization.
- `parity_split` is stated for roots of unity: with `χ = ψ^j` for a generator `ψ` of the characters trivial on `H`, the odd characters are the odd `j`, and the identification is documented, not formalized.
- The classical formula `L(1, χ) = (π/2p) ∑ χ(a) cot(πa/p)` that turns `cot_dedekind` into `M(p, H) = (2π²/p) ∑_{h ∈ H} s(h, p)` is quoted, not formalized.
- `cot_dedekind` uses Mathlib's `Real.cot`; the term `a = 0` of the sum over `range k` is `cot 0 = 0` in Lean, and the statement sums over `1 ≤ a < k`.
- The general Gauss-sum telescoping (`gaussSum_pow_two_pow'`, `gaussSum_telescope'`) is proved in the development; the compared statement is its consequence at exact order `2^a`, `a ≥ 2`. `gaussSum_mul_star` uses Mathlib's `star`, the complex conjugate in `ℂ`.
- `s(1, k) = (k - 1)(k - 2)/(12k)` (`dedekindSum_one'`) and the index of `-1` (`index_neg_one'`) are proved in the development but not compared.

## Sources and novelty

The statements, with proofs that follow the formal ones, are in the companion paper *Maillet determinants at the 2-power levels, the cotangent formula for Dedekind sums, and N(H₃, p) = -1, formalized in Lean* ([10.5281/zenodo.24808749](https://doi.org/10.5281/zenodo.24808749)), which also gives the correspondence with the Lean names. The cotangent formula, `s(1, k)` and the Gauss and Jacobi sum identities are classical (Rademacher and Grosswald, Dedekind Sums; Berndt, Evans and Williams, Gauss and Jacobi Sums). The factorization in `maillet_factorization` is classical and is credited to its authors: Maillet's determinant was factored through the first Bernoulli numbers of the odd characters by L. Carlitz and F. R. Olson for a prime modulus (Proc. Amer. Math. Soc. 6, 1955), by T. Metsänkylä for prime powers (Ann. Univ. Turku. Ser. A I 105, 1967), and by K. Tateyama (Sci. Papers Coll. Gen. Ed. Univ. Tokyo 32, 1982) and K. Wang (J. Number Theory 18, 1984) for every modulus; S. Okada allowed any system of representatives of (Z/pZ)^x/{±1} (Nagoya Math. J. 94, 1984), and K. Girstmair generalized the determinant to every imaginary abelian field (Math. Comp. 61, 1993); see R. Kučera, Nagoya Math. J. 163 (2001). Here S = {j ≡ 1 (mod 4)} is a system of representatives of (Z/2^aZ)^x/{±1}, the entries are centred, which leaves exactly the product of the B_{1,ψ}/2, and the matrix is (f(st)) rather than (f(st^{-1})), which gives the sign (-1)^{e(n)} with e(n) as above. The proof was worked out during the formalization without consulting these sources; what is offered is this form at the levels 2^a and its machine-checked proof. `dedekindSum_order_three` is equivalent to a value of Rademacher's class invariant (Math. Z. 63, 1956) at elliptic elements of order three and is presumably known; for a prime modulus it is contained in Louboutin, Bull. Korean Math. Soc. 56 (2019), Theorem 3; we did not find it stated for every modulus. `N(H₃, p) = -1` is Louboutin's Corollary 8 (Publ. Math. Debrecen 106, 2025). The proofs here use neither reciprocity nor the congruences of Dedekind sums.

## Authorship

The mathematics and the statements are the author's, who chose the scope. The Lean code was drafted and repaired with the help of an AI system (Claude, Anthropic) and is checked by the kernels named above. No external referee has reviewed the formalization. Apache License 2.0.

## Citation

Cite all versions with [10.5281/zenodo.24808664](https://doi.org/10.5281/zenodo.24808664), or v1.0.0 with
[10.5281/zenodo.24808665](https://doi.org/10.5281/zenodo.24808665). `CITATION.cff` has the full entry.

The companion paper, *Maillet determinants at the 2-power levels, the cotangent formula for Dedekind sums, and N(H₃, p) = -1, formalized in Lean*, is [10.5281/zenodo.24808749](https://doi.org/10.5281/zenodo.24808749) (v1.0:
[10.5281/zenodo.24808750](https://doi.org/10.5281/zenodo.24808750)).
