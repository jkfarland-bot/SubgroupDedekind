module

public import Mathlib

@[expose] public section

/-!
# Subgroup means in Dedekind form (record E4)

Statement surface for the Palomar registry. The definitions are copied verbatim from the
development (`SubgroupDedekind/Defs.lean`), which copies `sawtooth`, `dedekindSum` and
`subgroupSum` unchanged from the posted DedekindSubgroups record. Each theorem is stated with
`sorry`; `Solution.lean` proves it with the same name and type.

* E4.1 parity-split orthogonality: `parity_split`, `index_neg_one`.
* E4.2 the cotangent formula: `cot_dedekind`.
* E4.3 Louboutin's `N(H₃, p) = -1`: `dedekindSum_order_three`, `dedekindSum_one`,
  `louboutin_order_three`.
-/

open Real Filter Topology Finset

noncomputable section

namespace SubgroupDedekind


/-- The sawtooth function `((x))`: `x - ⌊x⌋ - 1/2` if `x ∉ ℤ`, and `0` if `x ∈ ℤ`. -/
noncomputable def sawtooth (x : ℚ) : ℚ := if Int.fract x = 0 then 0 else Int.fract x - 1 / 2

/-- The Dedekind sum `s(h,k) = ∑_{r mod k} ((r/k)) ((hr/k))`. -/
noncomputable def dedekindSum (h k : ℕ) : ℚ :=
  ∑ r ∈ range k, sawtooth ((r : ℚ) / k) * sawtooth ((h * r : ℚ) / k)

section Subgroups

variable {k : ℕ} [NeZero k]

/-- `S(H,k) = ∑_{h ∈ H} s(h,k)`. -/
noncomputable def subgroupSum (H : Subgroup (ZMod k)ˣ) : ℚ := by
  classical exact ∑ u ∈ univ.filter (· ∈ H), dedekindSum (u : ZMod k).val k

end Subgroups

end SubgroupDedekind

namespace SubgroupDedekind


/-- **Parity-split orthogonality** (averaging paper, Proposition dedekind, finite step). Let `m = 2n`.
Summing `ζ_m^{j i}` over the odd residues `j = 2l + 1` modulo `m` and dividing by `n = m/2` gives
`1` if `m ∣ i`, `-1` if `m ∣ i - n`, and `0` otherwise. With `i` the index of `a/b` modulo the
subgroup `H` of index `m` (so that `-1` has index `n`, see `index_neg_one`), this is
`(2/m) ∑_{χ odd, χ|H = 1} χ(a) χ̄(b) = 1_H(a/b) - 1_H(-a/b)`. -/
theorem parity_split {n : ℕ} (hn : 0 < n) (i : ℤ) :
    (1 / (n : ℂ)) * ∑ l ∈ range n, Complex.exp (2 * π * Complex.I * ((2 * l + 1) * i) / (2 * n)) =
      (if ((2 * n : ℕ) : ℤ) ∣ i then 1 else 0) - (if ((2 * n : ℕ) : ℤ) ∣ i - n then 1 else 0) := sorry

/-- For `H` of odd order `d` and index `m = 2n` in a cyclic group of order `md`, the index of `-1`
(namely `md/2`) is `n` modulo `m`. -/
theorem index_neg_one {n d : ℕ} (hd : Odd d) : (2 * n * d / 2) % (2 * n) = n % (2 * n) := sorry

/-- **The cotangent formula** (averaging paper, Proposition dedekind):
`∑_{a=1}^{k-1} cot(πa/k) cot(πah/k) = 4k s(h,k)` for `h` prime to `k`. -/
theorem cot_dedekind {k h : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∑ a ∈ Ico 1 k, Real.cot (π * a / k) * Real.cot (π * a * h / k) = 4 * k * (dedekindSum h k : ℝ) := sorry

/-- **Dedekind sums at cube roots of unity.** If `k ∣ h² + h + 1`, then `s(h,k) = (k-1)/(12k)`. -/
theorem dedekindSum_order_three {k h : ℕ} (hk : 0 < k) (hdiv : k ∣ h ^ 2 + h + 1) :
    dedekindSum h k = ((k : ℚ) - 1) / (12 * k) := sorry

/-- `s(1,k) = (k-1)(k-2)/(12k)`. -/
theorem dedekindSum_one {k : ℕ} (hk : 0 < k) :
    dedekindSum 1 k = ((k : ℚ) - 1) * (k - 2) / (12 * k) := sorry

/-- **Louboutin's Corollary 8.** For a prime `p` and the subgroup `H₃` of order `3` of `(ℤ/pℤ)ˣ`,
`N(H₃, p) = 12 S(H₃, p) - p = -1`. -/
theorem louboutin_order_three {p : ℕ} [hp : Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (hH : Nat.card H = 3) : 12 * subgroupSum H - p = -1 := sorry

end SubgroupDedekind
