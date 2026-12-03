module

public import SubgroupDedekind.Trig

@[expose] public section

/-! # The cotangent formula for Dedekind sums -/

open Real Finset

namespace SubgroupDedekind

/-- The sawtooth series: for `0 < a < k`, `∑_{j<k} cot(πj/k) sin(2πja/k) = k - 2a`. -/
lemma cot_sin_sum {k a : ℕ} (ha0 : 0 < a) (hak : a < k) :
    ∑ j ∈ range k, Real.cot (π * j / k) * Real.sin (2 * π * j * a / k) = (k : ℝ) - 2 * a := by
  have hk : 0 < k := by omega
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hterm : ∀ j ∈ range k, Real.cot (π * j / k) * Real.sin (2 * π * j * a / k) =
      (2 * ∑ r ∈ range a, Real.cos (2 * π * ((r : ℤ) : ℝ) * j / k) - 1 +
        Real.cos (2 * π * ((a : ℤ) : ℝ) * j / k)) - if j = 0 then 2 * (a : ℝ) else 0 := by
    intro j hj
    rw [mem_range] at hj
    split_ifs with h0
    · subst h0; simp
    · have hs : Real.sin (π * j / k) ≠ 0 := by
        have := sin_pi_div_ne_zero hk (n := (j : ℤ)) (by
          intro hd; have := Int.le_of_dvd (by omega) hd; omega)
        simpa using this
      have hd := dirichlet (π * j / k) a
      rw [Real.cot_eq_cos_div_sin, sub_zero, div_mul_eq_mul_div, div_eq_iff hs]
      have e1 : 2 * (a : ℝ) * (π * j / k) = 2 * π * j * a / k := by ring
      rw [e1] at hd
      have e2 : ∀ r : ℕ, 2 * (r : ℝ) * (π * j / k) = 2 * π * ((r : ℤ) : ℝ) * j / k := by
        intro r; push_cast; ring
      simp only [e2] at hd
      have e3 : Real.cos (2 * π * j * a / k) = Real.cos (2 * π * ((a : ℤ) : ℝ) * j / k) := by
        congr 1; push_cast; ring
      linear_combination hd + Real.sin (π * j / k) * e3
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_comm, sum_ite_eq' (range k) 0, if_pos (mem_range.mpr hk)]
  simp only [sum_cos hk, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hna : ¬ (k : ℤ) ∣ (a : ℤ) := by
    intro hd; have := Int.le_of_dvd (by omega) hd; omega
  rw [if_neg hna]
  have hr : ∑ r ∈ range a, (if (k : ℤ) ∣ ((r : ℕ) : ℤ) then (k : ℝ) else 0) = k := by
    rw [sum_eq_single 0]
    · simp
    · intro r hr hr0
      rw [mem_range] at hr
      rw [if_neg]; intro hd; have := Int.le_of_dvd (by omega) hd; omega
    · intro h; exact absurd (mem_range.mpr ha0) h
  rw [hr]; ring

/-- Orthogonality of sines: `∑_{a<k} sin(2πja/k) sin(2πma/k) = (k/2)([k ∣ j-m] - [k ∣ j+m])`. -/
lemma sum_sin_mul_sin {k : ℕ} (hk : 0 < k) (j m : ℤ) :
    ∑ a ∈ range k, Real.sin (2 * π * j * a / k) * Real.sin (2 * π * m * a / k) =
      (k / 2) * ((if (k : ℤ) ∣ j - m then 1 else 0) - (if (k : ℤ) ∣ j + m then 1 else 0)) := by
  have h : ∀ a ∈ range k, Real.sin (2 * π * j * a / k) * Real.sin (2 * π * m * a / k) =
      (Real.cos (2 * π * ((j - m : ℤ) : ℝ) * a / k) - Real.cos (2 * π * ((j + m : ℤ) : ℝ) * a / k)) / 2 := by
    intro a _
    rw [show 2 * π * ((j - m : ℤ) : ℝ) * a / k = 2 * π * j * a / k - 2 * π * m * a / k by push_cast; ring,
      show 2 * π * ((j + m : ℤ) : ℝ) * a / k = 2 * π * j * a / k + 2 * π * m * a / k by push_cast; ring,
      Real.cos_sub, Real.cos_add]
    ring
  rw [sum_congr rfl h, ← sum_div, sum_sub_distrib, sum_cos hk, sum_cos hk]
  split_ifs <;> ring

/-- Picking out a residue: `∑_{j<k} cot(πj/k) [k ∣ j - m] = cot(πm/k)`. -/
lemma sum_cot_ite {k : ℕ} (hk : 0 < k) (m : ℤ) :
    ∑ j ∈ range k, Real.cot (π * j / k) * (if (k : ℤ) ∣ (j : ℤ) - m then 1 else 0) =
      Real.cot (π * m / k) := by
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  set j0 := (m % k).toNat with hj0
  have hj0z : (j0 : ℤ) = m % k := Int.toNat_of_nonneg (Int.emod_nonneg _ hkz.ne')
  have hj0k : j0 < k := by
    have := Int.emod_lt_of_pos m hkz; omega
  rw [sum_eq_single j0]
  · rw [if_pos, mul_one]
    · have hm : ((m % k : ℤ) : ℝ) + (k : ℝ) * ((m / k : ℤ) : ℝ) = m := by
        exact_mod_cast Int.emod_add_mul_ediv m k
      have := cot_periodic hk (m % k) (m / k)
      push_cast at this hm
      rw [hm] at this
      rw [this]
      congr 3
      exact_mod_cast hj0z
    · rw [hj0z]
      refine ⟨-(m / k), ?_⟩
      have := Int.emod_add_mul_ediv m k
      linarith
  · intro j hj hne
    rw [if_neg, mul_zero]
    intro hd
    apply hne
    rw [mem_range] at hj
    have h1 := (Int.modEq_iff_dvd.mpr hd)
    unfold Int.ModEq at h1
    have h2 : (j : ℤ) % k = j := Int.emod_eq_of_lt (by omega) (by omega)
    omega
  · intro h; exact absurd (mem_range.mpr hj0k) h

end SubgroupDedekind
