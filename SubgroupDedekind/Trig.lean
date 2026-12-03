module

public import SubgroupDedekind.Defs

@[expose] public section

/-! # Finite trigonometric sums -/

open Real Finset

namespace SubgroupDedekind

/-- `∑_{a<k} cos(2π r a/k) = k` if `k ∣ r`, else `0`. -/
lemma sum_cos {k : ℕ} (hk : 0 < k) (r : ℤ) :
    ∑ a ∈ range k, Real.cos (2 * π * r * a / k) = if (k : ℤ) ∣ r then (k : ℝ) else 0 := by
  set w : ℂ := Complex.exp ((2 * π * r / k : ℝ) * Complex.I) with hw
  have hterm : ∀ a : ℕ, Real.cos (2 * π * r * a / k) = (w ^ a).re := by
    intro a
    rw [hw, ← Complex.exp_nat_mul, show (a : ℂ) * ((2 * π * r / k : ℝ) * Complex.I) =
      ((2 * π * r * a / k : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm, ← Complex.re_sum]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  split_ifs with hdiv
  · obtain ⟨q, rfl⟩ := hdiv
    have : w = 1 := by
      rw [hw, show ((2 * π * ((k * q : ℤ) : ℝ) / k : ℝ) : ℂ) * Complex.I = q * (2 * π * Complex.I) by
        push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [this]
  · have hk1 : w ^ k = 1 := by
      rw [hw, ← Complex.exp_nat_mul, show (k : ℂ) * ((2 * π * r / k : ℝ) * Complex.I) =
        r * (2 * π * Complex.I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I r
    have hw1 : w ≠ 1 := by
      intro h1
      rw [hw, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      apply hdiv
      refine ⟨n, ?_⟩
      have h3 : (2 * π * r / k : ℝ) = n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      have h4 : (r : ℝ) = k * n := by
        field_simp at h3; nlinarith [Real.pi_pos]
      exact_mod_cast h4
    rw [geom_sum_eq hw1, hk1, sub_self, zero_div, Complex.zero_re]

/-- The Dirichlet-kernel identity `sin(2ax) cos x = sin x (2∑_{r<a} cos 2rx - 1 + cos 2ax)`. -/
lemma dirichlet (x : ℝ) (a : ℕ) :
    Real.sin (2 * a * x) * Real.cos x =
      Real.sin x * (2 * ∑ r ∈ range a, Real.cos (2 * r * x) - 1 + Real.cos (2 * a * x)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have hs : Real.sin (2 * ((a + 1 : ℕ) : ℝ) * x) =
        Real.sin (2 * a * x) * (2 * Real.cos x ^ 2 - 1) + Real.cos (2 * a * x) * (2 * Real.sin x * Real.cos x) := by
      rw [show 2 * ((a + 1 : ℕ) : ℝ) * x = 2 * a * x + 2 * x by push_cast; ring, Real.sin_add,
        Real.cos_two_mul, Real.sin_two_mul]
    have hc : Real.cos (2 * ((a + 1 : ℕ) : ℝ) * x) =
        Real.cos (2 * a * x) * (2 * Real.cos x ^ 2 - 1) - Real.sin (2 * a * x) * (2 * Real.sin x * Real.cos x) := by
      rw [show 2 * ((a + 1 : ℕ) : ℝ) * x = 2 * a * x + 2 * x by push_cast; ring, Real.cos_add,
        Real.cos_two_mul, Real.sin_two_mul]
    rw [hs, hc]
    linear_combination ih + 2 * Real.cos x * Real.sin (2 * a * x) * (Real.sin_sq_add_cos_sq x)

lemma sin_pi_div_ne_zero {k : ℕ} (hk : 0 < k) {n : ℤ} (hn : ¬ (k : ℤ) ∣ n) :
    Real.sin (π * n / k) ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  apply hn
  refine ⟨m, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (n : ℝ) = k * m := by
    field_simp at hm; nlinarith [Real.pi_pos]
  exact_mod_cast this

/-- `x ↦ cot(π x/k)` at integers: periodic with period `k`. -/
lemma cot_periodic {k : ℕ} (hk : 0 < k) (n q : ℤ) :
    Real.cot (π * (n + k * q) / k) = Real.cot (π * n / k) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show π * ((n : ℝ) + k * q) / k = π * n / k + q * π by field_simp,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_add_int_mul_pi,
    Real.cos_add_int_mul_pi]
  rcases Int.even_or_odd q with h | h
  · rw [h.neg_one_zpow]; simp
  · rw [h.neg_one_zpow]; rw [neg_one_mul, neg_one_mul, neg_div_neg_eq]

lemma cot_neg' (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

lemma sin_periodic {k : ℕ} (hk : 0 < k) (j n q : ℤ) :
    Real.sin (2 * π * j * (n + k * q) / k) = Real.sin (2 * π * j * n / k) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show 2 * π * (j : ℝ) * (n + k * q) / k = 2 * π * j * n / k + ((j * q : ℤ) : ℝ) * (2 * π) by
    push_cast; field_simp]
  exact Real.sin_add_int_mul_two_pi _ _

/-- The cotangent triple identity: if `x + y + z ∈ πℤ` and no sine vanishes,
`cot x cot y + cot y cot z + cot z cot x = 1`. -/
lemma cot_triple {x y z : ℝ} (n : ℤ) (hsum : x + y + z = n * π) (hx : Real.sin x ≠ 0)
    (hy : Real.sin y ≠ 0) (hz : Real.sin z ≠ 0) :
    Real.cot x * Real.cot y + Real.cot y * Real.cot z + Real.cot z * Real.cot x = 1 := by
  have hz' : z = n * π - (x + y) := by linarith
  have hsn : Real.sin (n * π) = 0 := Real.sin_int_mul_pi n
  have hcn : Real.cos (n * π) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (n * π); rw [hsn] at this; linarith
  have hsz : Real.sin z = -Real.cos (n * π) * Real.sin (x + y) := by
    rw [hz', Real.sin_sub, hsn]; ring
  have hcz : Real.cos z = Real.cos (n * π) * Real.cos (x + y) := by
    rw [hz', Real.cos_sub, hsn]; ring
  simp only [Real.cot_eq_cos_div_sin]
  field_simp
  rw [hsz, hcz, Real.sin_add, Real.cos_add]
  ring
