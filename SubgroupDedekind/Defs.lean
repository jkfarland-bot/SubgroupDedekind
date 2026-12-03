module

public import Mathlib

@[expose] public section

/-! # Definitions

`sawtooth`, `dedekindSum` and `subgroupSum` are copied verbatim from DedekindSubgroups. -/

open Finset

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

/-- The Maillet matrix at level `n = 2^a`, indexed by `S = {j mod n : j ≡ 1 (mod 4)}` through
`t ↦ 4t + 1`: the entry at `(t, j)` is `⟨(4t+1)(4j+1)/n⟩ - 1/2`. -/
def maillet (n : ℕ) : Matrix (Fin (n / 4)) (Fin (n / 4)) ℚ :=
  Matrix.of fun t j => (((4 * t.val + 1) * (4 * j.val + 1) % n : ℕ) : ℚ) / (n : ℚ) - 1 / ((2 : ℕ) : ℚ)

/-- The integer matrix `2n · (maillet n)`. -/
def mailletInt (n : ℕ) : Matrix (Fin (n / 4)) (Fin (n / 4)) ℤ :=
  Matrix.of fun t j => 2 * (((4 * t.val + 1) * (4 * j.val + 1) % n : ℕ) : ℤ) - n

/-- The characters modulo `n` with values in `ℂ` form a finite type. -/
noncomputable instance fintypeMulChar (n : ℕ) [NeZero n] : Fintype (MulChar (ZMod n) ℂ) :=
  Fintype.ofFinite _

/-- The generalized Bernoulli number `B_{1,ψ} = (1/n) ∑_{0 ≤ x < n} ψ(x) x`. -/
noncomputable def bernoulliOne {n : ℕ} (ψ : MulChar (ZMod n) ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ x ∈ range n, ψ (x : ZMod n) * x

end SubgroupDedekind
