module

public import SubgroupDedekind.Main

@[expose] public section

/-! # Dedekind sums at elements of order three -/

open Real Finset

namespace SubgroupDedekind

lemma cot_nat_mod {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Real.cot (π * ((n % k : ℕ) : ℝ) / k) = Real.cot (π * (n : ℝ) / k) := by
  have := cot_periodic hk ((n % k : ℕ) : ℤ) ((n / k : ℕ) : ℤ)
  simp only [Int.cast_natCast] at this
  rw [← this]
  congr 3
  exact_mod_cast Nat.mod_add_div n k

/-- Reindexing `Ico 1 k` by multiplication by a unit modulo `k`. -/
lemma sum_Ico_mul_mod {k u v : ℕ} (huv : u * v % k = 1) (f : ℕ → ℝ) :
    ∑ a ∈ Ico 1 k, f (a * u % k) = ∑ a ∈ Ico 1 k, f a := by
  have hne : ∀ a ∈ Ico 1 k, ∀ w w' : ℕ, w * w' % k = 1 → a * w % k ∈ Ico 1 k := by
    intro a ha w w' hw
    rw [mem_Ico] at ha ⊢
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    by_contra h0; push Not at h0
    have h0' : a * w % k = 0 := by omega
    have : a * w % k * w' % k = a % k := by
      rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, hw, mul_one, Nat.mod_mod]
    rw [h0', zero_mul, Nat.zero_mod, Nat.mod_eq_of_lt ha.2] at this
    omega
  have hcu : ∀ a, a * u % k * v % k = a % k := by
    intro a; rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, huv, mul_one, Nat.mod_mod]
  have hcv : ∀ a, a * v % k * u % k = a % k := by
    intro a; rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, mul_comm v u, huv, mul_one, Nat.mod_mod]
  refine sum_nbij' (fun a => a * u % k) (fun a => a * v % k) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact hne a ha u v huv
  · intro a ha; exact hne a ha v u (by rwa [mul_comm])
  · intro a ha; rw [hcu, Nat.mod_eq_of_lt (mem_Ico.mp ha).2]
  · intro a ha; rw [hcv, Nat.mod_eq_of_lt (mem_Ico.mp ha).2]
  · intro a _; rfl

/-- **Dedekind sums at cube roots of unity.** If `k ∣ h² + h + 1`, then `s(h,k) = (k-1)/(12k)`. -/
theorem dedekindSum_order_three' {k h : ℕ} (hk : 0 < k) (hdiv : k ∣ h ^ 2 + h + 1) :
    dedekindSum h k = ((k : ℚ) - 1) / (12 * k) := by
  rcases Nat.lt_or_ge 1 k with hk1 | hk1
  swap
  · have : k = 1 := by omega
    subst this; simp [dedekindSum, sawtooth]
  obtain ⟨q, hq⟩ := hdiv
  have hcop : Nat.Coprime h k := by
    rw [Nat.coprime_comm, Nat.Coprime, ← Nat.dvd_one]
    have h1 : Nat.gcd k h ∣ h ^ 2 + h + 1 := hq ▸ Dvd.dvd.mul_right (Nat.gcd_dvd_left k h) q
    have h2 : Nat.gcd k h ∣ h ^ 2 + h := Dvd.dvd.add (Dvd.dvd.pow (Nat.gcd_dvd_right k h) two_ne_zero)
      (Nat.gcd_dvd_right k h)
    exact (Nat.dvd_add_right h2).mp h1
  have hcop2 : Nat.Coprime (h ^ 2) k := Nat.Coprime.pow_left 2 hcop
  have hh0 : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      have : k ∣ 1 := ⟨q, by simpa using hq⟩
      exact absurd (Nat.le_of_dvd one_pos this) (by omega)
    · exact h0
  have h3 : h * h ^ 2 % k = 1 := by
    have : h * h ^ 2 = 1 + k * ((h - 1) * q) := by
      have e : h * h ^ 2 = (h - 1) * (h ^ 2 + h + 1) + 1 := by zify [hh0]; ring
      rw [e, hq]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk1]
  have h3' : h ^ 2 * h % k = 1 := by rw [mul_comm]; exact h3
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  set C : ℕ → ℝ := fun n => Real.cot (π * n / k) with hC
  have hCmod : ∀ n, C (n % k) = C n := fun n => cot_nat_mod hk n
  have hnz : ∀ a ∈ Ico 1 k, ∀ w : ℕ, Nat.Coprime w k → Real.sin (π * ((a * w : ℕ) : ℝ) / k) ≠ 0 := by
    intro a ha w hw
    rw [mem_Ico] at ha
    have := sin_pi_div_ne_zero hk (n := ((a * w : ℕ) : ℤ)) (by
      intro hd
      have hd' : k ∣ a * w := by exact_mod_cast hd
      have := hw.symm.dvd_of_dvd_mul_right hd'
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega))
    simpa using this
  have htriple : ∀ a ∈ Ico 1 k, C a * C (a * h) + C (a * h) * C (a * h ^ 2) + C (a * h ^ 2) * C a = 1 := by
    intro a ha
    have hs1 := hnz a ha 1 (Nat.coprime_one_left k)
    have hs2 := hnz a ha h hcop
    have hs3 := hnz a ha (h ^ 2) hcop2
    rw [mul_one] at hs1
    refine cot_triple (x := π * a / k) (y := π * ((a * h : ℕ) : ℝ) / k) (z := π * ((a * h ^ 2 : ℕ) : ℝ) / k)
      ((a * q : ℕ) : ℤ) ?_ hs1 hs2 hs3
    have hq' : ((h : ℝ) ^ 2 + h + 1) = k * q := by exact_mod_cast hq
    push_cast
    field_simp
    linear_combination (a : ℝ) * hq'
  set f : ℕ → ℝ := fun n => C n * C (n * h) with hf
  have hbase : ∑ a ∈ Ico 1 k, f a = 4 * k * (dedekindSum h k : ℝ) := by
    rw [← cot_dedekind' hk hcop]
    refine sum_congr rfl (fun a _ => ?_)
    simp only [hf, hC]; push_cast; ring_nf
  have hsecond : ∑ a ∈ Ico 1 k, C (a * h) * C (a * h ^ 2) = ∑ a ∈ Ico 1 k, f a := by
    rw [← sum_Ico_mul_mod h3 f]
    refine sum_congr rfl (fun a _ => ?_)
    simp only [hf]
    rw [hCmod, ← hCmod (a * h % k * h), Nat.mod_mul_mod, hCmod]
    congr 2; ring
  have hthird : ∑ a ∈ Ico 1 k, C (a * h ^ 2) * C a = ∑ a ∈ Ico 1 k, f a := by
    rw [← sum_Ico_mul_mod h3' f]
    refine sum_congr rfl (fun a ha => ?_)
    simp only [hf]
    rw [hCmod, ← hCmod (a * h ^ 2 % k * h), Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, h3', mul_one,
      Nat.mod_mod, Nat.mod_eq_of_lt (mem_Ico.mp ha).2]
  have hsum : ∑ a ∈ Ico 1 k, (C a * C (a * h) + C (a * h) * C (a * h ^ 2) + C (a * h ^ 2) * C a) =
      (k : ℝ) - 1 := by
    rw [sum_congr rfl htriple, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
    simp
  rw [sum_add_distrib, sum_add_distrib, hsecond, hthird] at hsum
  have hb : ∑ a ∈ Ico 1 k, C a * C (a * h) = ∑ a ∈ Ico 1 k, f a := rfl
  rw [hb, hbase] at hsum
  have hR : (dedekindSum h k : ℝ) = (((k : ℚ) - 1) / (12 * k) : ℚ) := by
    push_cast; field_simp; linarith
  exact_mod_cast hR

end SubgroupDedekind
