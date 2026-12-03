module

public import Mathlib

@[expose] public section

/-! # Gauss-sum telescoping at the 2-power levels, and the cross-term identity -/

open Finset

namespace SubgroupDedekind

section Telescope


lemma gaussSum_sq_jacobi {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]
    (χ : MulChar F R) (h : χ ^ 2 ≠ 1) (ψ : AddChar F R) :
    gaussSum χ ψ ^ 2 = gaussSum (χ ^ 2) ψ * jacobiSum χ χ := by
  have hj := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  rw [pow_two (gaussSum χ ψ), ← hj, pow_two χ]

/-- **Gauss-sum telescoping** (general form). If `χ^{2^{s+1}} ≠ 1` for every `s < m`, then
`τ(χ)^{2^m} = τ(χ^{2^m}) · ∏_{s<m} J(χ^{2^s}, χ^{2^s})^{2^{m-1-s}}`. -/
theorem gaussSum_pow_two_pow' {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]
    (m : ℕ) : ∀ (χ : MulChar F R), (∀ s < m, χ ^ 2 ^ (s + 1) ≠ 1) →
    ∀ ψ : AddChar F R, gaussSum χ ψ ^ 2 ^ m =
      gaussSum (χ ^ 2 ^ m) ψ *
        ∏ s ∈ range m, jacobiSum (χ ^ 2 ^ s) (χ ^ 2 ^ s) ^ 2 ^ (m - 1 - s) := by
  induction m with
  | zero => intro χ _ ψ; simp
  | succ m ih =>
    intro χ hχ ψ
    have h2 : χ ^ 2 ≠ 1 := by simpa using hχ 0 (Nat.succ_pos m)
    have ih' := ih (χ ^ 2) (fun s hs => by
      rw [← pow_mul, ← pow_succ']; exact hχ (s + 1) (by omega)) ψ
    have e1 : (χ ^ 2) ^ 2 ^ m = χ ^ 2 ^ (m + 1) := by rw [← pow_mul, pow_succ' 2 m]
    have e2 : ∀ s, (χ ^ 2) ^ 2 ^ s = χ ^ 2 ^ (s + 1) := fun s => by rw [← pow_mul, pow_succ' 2 s]
    have lhs : gaussSum χ ψ ^ 2 ^ (m + 1) = (gaussSum χ ψ ^ 2) ^ 2 ^ m := by
      rw [← pow_mul, pow_succ' 2 m]
    rw [lhs, gaussSum_sq_jacobi χ h2 ψ, mul_pow, ih', e1, prod_range_succ']
    simp only [e2, pow_zero, pow_one]
    have e3 : ∀ s ∈ range m, jacobiSum (χ ^ 2 ^ (s + 1)) (χ ^ 2 ^ (s + 1)) ^ 2 ^ (m - 1 - s) =
        jacobiSum (χ ^ 2 ^ (s + 1)) (χ ^ 2 ^ (s + 1)) ^ 2 ^ (m + 1 - 1 - (s + 1)) := by
      intro s _; congr 2; omega
    rw [prod_congr rfl e3, show m + 1 - 1 - 0 = m by omega]
    ring

/-- **Gauss-sum telescoping at exact order `2^a`** (Paper VII, Theorem levelphase, finite part). -/
theorem gaussSum_telescope' {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]
    (χ : MulChar F R) {a : ℕ} (ha : 1 ≤ a) (hord : orderOf χ = 2 ^ a)
    (ψ : AddChar F R) :
    gaussSum χ ψ ^ 2 ^ (a - 1) =
      gaussSum (χ ^ 2 ^ (a - 1)) ψ *
        ∏ s ∈ range (a - 1), jacobiSum (χ ^ 2 ^ s) (χ ^ 2 ^ s) ^ 2 ^ (a - 2 - s) := by
  have h := gaussSum_pow_two_pow' (a - 1) χ (fun s hs => by
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hord]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)) ψ
  rw [h, show a - 1 - 1 = a - 2 by omega]

/-- At exact order `2^a` with `a ≥ 2`, the quadratic character `χ^{2^{a-1}}` is even and its Gauss
sum squares to `|F|`; hence `τ(χ)^{2^a} = |F| · ∏_{s<a-1} J(χ^{2^s}, χ^{2^s})^{2^{a-1-s}}`. -/
theorem gaussSum_quadratic_sq' {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]
    (χ : MulChar F R) {a : ℕ} (ha : 2 ≤ a) (hord : orderOf χ = 2 ^ a)
    {ψ : AddChar F R} (hψ : ψ.IsPrimitive) :
    (χ ^ 2 ^ (a - 1)) (-1) = 1 ∧ gaussSum (χ ^ 2 ^ (a - 1)) ψ ^ 2 = Fintype.card F ∧
    gaussSum χ ψ ^ 2 ^ a =
      Fintype.card F * ∏ s ∈ range (a - 1), jacobiSum (χ ^ 2 ^ s) (χ ^ 2 ^ s) ^ 2 ^ (a - 1 - s) := by
  have hne : χ ^ 2 ^ (a - 1) ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hord]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsq : (χ ^ 2 ^ (a - 1)) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, show a - 1 + 1 = a by omega, ← hord, pow_orderOf_eq_one]
  have hquad : (χ ^ 2 ^ (a - 1)).IsQuadratic := MulChar.isQuadratic_iff_sq_eq_one.mpr hsq
  have heven : (χ ^ 2 ^ (a - 1)) (-1) = 1 := by
    rw [show 2 ^ (a - 1) = 2 * 2 ^ (a - 2) by rw [← pow_succ']; congr 1; omega, pow_mul,
      MulChar.pow_apply' _ (by positivity), MulChar.pow_apply' _ (by norm_num), ← map_pow]
    simp
  have hg : gaussSum (χ ^ 2 ^ (a - 1)) ψ ^ 2 = Fintype.card F := by
    rw [gaussSum_sq hne hquad hψ, heven, one_mul]
  refine ⟨heven, hg, ?_⟩
  have ht := gaussSum_telescope' χ (by omega) hord ψ
  rw [show 2 ^ a = 2 ^ (a - 1) * 2 by rw [← pow_succ]; congr 1; omega, pow_mul, ht, mul_pow, hg,
    ← prod_pow]
  congr 1
  refine prod_congr rfl (fun s hs => ?_)
  rw [mem_range] at hs
  rw [← pow_mul, ← pow_succ]; congr 2; omega

end Telescope

section Cross


/-- **The cross-term identity** (Paper VII, §5.1, algebraic step). For distinct characters
`χ ≠ χ'` into `ℂ`: `τ(χ) · conj τ(χ') = χ'(-1) J(χ, χ̄') τ(χ χ̄')`. -/
theorem gaussSum_mul_star' {F : Type*} [Field F] [Fintype F] {χ χ' : MulChar F ℂ} (h : χ ≠ χ') (ψ : AddChar F ℂ) :
    gaussSum χ ψ * star (gaussSum χ' ψ) =
      χ' (-1) * jacobiSum χ χ'⁻¹ * gaussSum (χ * χ'⁻¹) ψ := by
  rw [star_gaussSum_eq]
  have h1 := mul_gaussSum_inv_eq_gaussSum χ'⁻¹ ψ
  have hinv : χ'⁻¹ (-1) = χ' (-1) := by rw [MulChar.inv_apply', inv_neg, inv_one]
  rw [hinv] at h1
  have hsq : χ' (-1) * χ' (-1) = 1 := by rw [← map_mul]; simp
  have hne : χ * χ'⁻¹ ≠ 1 := fun e => h (mul_inv_eq_one.mp e)
  have hj := jacobiSum_mul_nontrivial hne ψ
  linear_combination (-(gaussSum χ ψ * gaussSum χ'⁻¹ ψ⁻¹)) * hsq +
    (gaussSum χ ψ * χ' (-1)) * h1 - χ' (-1) * hj

end Cross

end SubgroupDedekind
