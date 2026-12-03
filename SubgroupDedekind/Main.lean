module

public import SubgroupDedekind.Cot

@[expose] public section

/-! # `∑ cot(πa/k) cot(πah/k) = 4k s(h,k)` -/

open Real Finset

namespace SubgroupDedekind

lemma sawtooth_nat {n k : ℕ} (hk : 0 < k) (hn : ¬ k ∣ n) :
    sawtooth ((n : ℚ) / k) = ((n % k : ℕ) : ℚ) / k - 1 / 2 := by
  unfold sawtooth
  rw [Int.fract_div_natCast_eq_div_natCast_mod, if_neg]
  intro h
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_eq_zero_iff] at h
  rcases h with h | h
  · exact hn (Nat.dvd_of_mod_eq_zero (by exact_mod_cast h))
  · exact hk' h

lemma sawtooth_zero : sawtooth 0 = 0 := by simp [sawtooth]

/-- One term of the Dedekind sum through the sawtooth series. -/
lemma dedekind_term {k h a : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) (ha : a < k) :
    ((sawtooth ((a : ℚ) / k) * sawtooth ((h * a : ℚ) / k) : ℚ) : ℝ) =
      (∑ j ∈ range k, Real.cot (π * j / k) * Real.sin (2 * π * j * a / k)) *
        (∑ l ∈ range k, Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a : ℕ) : ℝ) / k)) /
          (4 * (k : ℝ) ^ 2) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0; simp [sawtooth_zero]
  · have hna : ¬ k ∣ a := fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)
    have hnha : ¬ k ∣ h * a := fun hd => hna (hcop.symm.dvd_of_dvd_mul_left hd)
    have hb0 : 0 < h * a % k := Nat.pos_of_ne_zero (fun e => hnha (Nat.dvd_of_mod_eq_zero e))
    have hbk : h * a % k < k := Nat.mod_lt _ hk
    have e1 := cot_sin_sum h0 ha
    have e2 := cot_sin_sum hb0 hbk
    have hper : ∀ l ∈ range k, Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a % k : ℕ) : ℝ) / k) =
        Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a : ℕ) : ℝ) / k) := by
      intro l _
      congr 1
      have hd : ((h * a : ℕ) : ℝ) = ((h * a % k : ℕ) : ℝ) + k * ((h * a / k : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div (h * a) k).symm
      rw [hd]
      have := sin_periodic hk (l : ℤ) ((h * a % k : ℕ) : ℤ) ((h * a / k : ℕ) : ℤ)
      simp only [Int.cast_natCast] at this
      exact this.symm
    rw [sum_congr rfl hper] at e2
    rw [e1, e2]
    have hq : (h * a : ℚ) = ((h * a : ℕ) : ℚ) := by push_cast; ring
    rw [hq, sawtooth_nat hk hna, sawtooth_nat hk hnha, Nat.mod_eq_of_lt ha]
    push_cast
    field_simp
    ring

/-- **The cotangent formula** (averaging paper, Proposition dedekind):
`∑_{a=1}^{k-1} cot(πa/k) cot(πah/k) = 4k s(h,k)` for `h` prime to `k`. -/
theorem cot_dedekind' {k h : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∑ a ∈ Ico 1 k, Real.cot (π * a / k) * Real.cot (π * a * h / k) = 4 * k * (dedekindSum h k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  -- the Dedekind sum as a triple sum
  have hD : (dedekindSum h k : ℝ) = (1 / (4 * (k : ℝ) ^ 2)) *
      ∑ j ∈ range k, ∑ l ∈ range k, Real.cot (π * j / k) * Real.cot (π * l / k) *
        ∑ a ∈ range k, Real.sin (2 * π * ((j : ℤ) : ℝ) * a / k) *
          Real.sin (2 * π * (((l * h : ℕ) : ℤ) : ℝ) * a / k) := by
    rw [dedekindSum, Rat.cast_sum]
    rw [sum_congr rfl (fun a (ha : a ∈ range k) => dedekind_term (k := k) (h := h) hk hcop (mem_range.mp ha))]
    calc ∑ a ∈ range k, (∑ j ∈ range k, Real.cot (π * j / k) * Real.sin (2 * π * j * a / k)) *
          (∑ l ∈ range k, Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a : ℕ) : ℝ) / k)) /
            (4 * (k : ℝ) ^ 2)
        = ∑ a ∈ range k, ∑ j ∈ range k, ∑ l ∈ range k,
            Real.cot (π * j / k) * Real.sin (2 * π * j * a / k) *
              (Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a : ℕ) : ℝ) / k)) / (4 * (k : ℝ) ^ 2) := by
          refine sum_congr rfl (fun a _ => ?_)
          rw [sum_mul_sum, sum_div]
          exact sum_congr rfl (fun j _ => by rw [sum_div])
      _ = ∑ j ∈ range k, ∑ a ∈ range k, ∑ l ∈ range k,
            Real.cot (π * j / k) * Real.sin (2 * π * j * a / k) *
              (Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a : ℕ) : ℝ) / k)) / (4 * (k : ℝ) ^ 2) :=
          sum_comm
      _ = ∑ j ∈ range k, ∑ l ∈ range k, ∑ a ∈ range k,
            Real.cot (π * j / k) * Real.sin (2 * π * j * a / k) *
              (Real.cot (π * l / k) * Real.sin (2 * π * l * ((h * a : ℕ) : ℝ) / k)) / (4 * (k : ℝ) ^ 2) :=
          sum_congr rfl (fun j _ => sum_comm)
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl (fun j _ => ?_)
          rw [mul_sum]
          refine sum_congr rfl (fun l _ => ?_)
          rw [mul_sum, mul_sum]
          refine sum_congr rfl (fun a _ => ?_)
          push_cast
          field_simp
  -- orthogonality and picking out residues
  have hinner : ∀ l ∈ range k, ∑ j ∈ range k, Real.cot (π * j / k) * Real.cot (π * l / k) *
      ∑ a ∈ range k, Real.sin (2 * π * ((j : ℤ) : ℝ) * a / k) *
        Real.sin (2 * π * (((l * h : ℕ) : ℤ) : ℝ) * a / k) =
      k * Real.cot (π * l / k) * Real.cot (π * l * h / k) := by
    intro l _
    simp_rw [sum_sin_mul_sin hk]
    have h1 := sum_cot_ite hk ((l * h : ℕ) : ℤ)
    have h2 := sum_cot_ite hk (-((l * h : ℕ) : ℤ))
    simp only [sub_neg_eq_add] at h2
    have h3 : Real.cot (π * ((-((l * h : ℕ) : ℤ) : ℤ) : ℝ) / k) = -Real.cot (π * l * h / k) := by
      rw [← cot_neg']; congr 1; push_cast; ring
    have h4 : Real.cot (π * (((l * h : ℕ) : ℤ) : ℝ) / k) = Real.cot (π * l * h / k) := by
      congr 1; push_cast; ring
    rw [h3] at h2; rw [h4] at h1
    have : ∀ j ∈ range k, Real.cot (π * j / k) * Real.cot (π * l / k) *
        ((k : ℝ) / 2 * ((if (k : ℤ) ∣ (j : ℤ) - ((l * h : ℕ) : ℤ) then 1 else 0) -
          (if (k : ℤ) ∣ (j : ℤ) + ((l * h : ℕ) : ℤ) then 1 else 0))) =
        (k : ℝ) / 2 * Real.cot (π * l / k) *
          (Real.cot (π * j / k) * (if (k : ℤ) ∣ (j : ℤ) - ((l * h : ℕ) : ℤ) then 1 else 0) -
            Real.cot (π * j / k) * (if (k : ℤ) ∣ (j : ℤ) + ((l * h : ℕ) : ℤ) then 1 else 0)) := by
      intro j _; ring
    rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, h1, h2]
    ring
  rw [hD, sum_comm, sum_congr rfl hinner]
  have hIco : ∑ a ∈ range k, Real.cot (π * a / k) * Real.cot (π * a * h / k) =
      ∑ a ∈ Ico 1 k, Real.cot (π * a / k) * Real.cot (π * a * h / k) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hk]
    simp [Real.cot_eq_cos_div_sin]
  have hmul : ∀ a ∈ range k, (k : ℝ) * Real.cot (π * a / k) * Real.cot (π * a * h / k) =
      k * (Real.cot (π * a / k) * Real.cot (π * a * h / k)) := fun a _ => by ring
  rw [sum_congr rfl hmul, ← mul_sum, hIco]
  generalize ∑ a ∈ Ico 1 k, Real.cot (π * a / k) * Real.cot (π * a * h / k) = S
  field_simp

end SubgroupDedekind
