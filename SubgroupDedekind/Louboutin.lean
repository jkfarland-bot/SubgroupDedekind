module

public import SubgroupDedekind.Order3

@[expose] public section

/-! # `N(H₃, p) = -1` -/

open Finset

namespace SubgroupDedekind

lemma six_sum_sq (k : ℕ) : 6 * ∑ r ∈ range k, (r : ℚ) ^ 2 = (k - 1) * k * (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

lemma two_sum_id (k : ℕ) : 2 * ∑ r ∈ range k, (r : ℚ) = (k - 1) * k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- `s(1,k) = (k-1)(k-2)/(12k)`. -/
theorem dedekindSum_one' {k : ℕ} (hk : 0 < k) :
    dedekindSum 1 k = ((k : ℚ) - 1) * (k - 2) / (12 * k) := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hterm : ∀ r ∈ range k, sawtooth ((r : ℚ) / k) * sawtooth (((1 : ℕ) * r : ℚ) / k) =
      ((r : ℚ) / k - 1 / 2) ^ 2 - if r = 0 then 1 / 4 else 0 := by
    intro r hr
    rw [mem_range] at hr
    push_cast; rw [one_mul]
    split_ifs with h0
    · subst h0; simp [sawtooth]; norm_num
    · have hn : ¬ k ∣ r := fun hd => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (by omega)
      rw [sawtooth_nat hk hn, Nat.mod_eq_of_lt hr]; ring
  rw [dedekindSum, sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq' (range k) 0, if_pos (mem_range.mpr hk)]
  have e : ∀ r ∈ range k, ((r : ℚ) / k - 1 / 2) ^ 2 = (r : ℚ) ^ 2 / k ^ 2 - (r : ℚ) / k + 1 / 4 := by
    intro r _; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_const, card_range,
    nsmul_eq_mul]
  have h6 := six_sum_sq k
  have h2 := two_sum_id k
  field_simp
  linear_combination (8 : ℚ) * h6 - 24 * (k : ℚ) * h2

/-- **Louboutin's Corollary 8.** For a prime `p` and the subgroup `H₃` of order `3` of `(ℤ/pℤ)ˣ`,
`N(H₃, p) = 12 S(H₃, p) - p = -1`. -/
theorem louboutin_order_three' {p : ℕ} [hp : Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (hH : Nat.card H = 3) : 12 * subgroupSum H - p = -1 := by
  classical
  have hp1 : 1 < p := hp.out.one_lt
  have : Fact (1 < p) := ⟨hp1⟩
  set S := univ.filter (· ∈ H) with hS
  have hcard : S.card = 3 := by
    rw [← hH, hS, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcube : ∀ u ∈ S, u ≠ 1 → p ∣ (u : ZMod p).val ^ 2 + (u : ZMod p).val + 1 := by
    intro u hu hne
    rw [hS, mem_filter] at hu
    have h3 : (⟨u, hu.2⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    rw [hH] at h3
    have h3' : (u : ZMod p) ^ 3 = 1 := by
      have := congrArg (fun x : H => ((x : (ZMod p)ˣ) : ZMod p)) h3
      simpa using this
    have hx1 : (u : ZMod p) - 1 ≠ 0 := by
      intro h; apply hne; ext; simpa [sub_eq_zero] using h
    have hq : (u : ZMod p) ^ 2 + (u : ZMod p) + 1 = 0 := by
      have : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
        linear_combination h3'
      exact (mul_eq_zero.mp this).resolve_left hx1
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hq
  have hsub : subgroupSum H = ∑ u ∈ S, dedekindSum (u : ZMod p).val p := by
    rw [subgroupSum, hS]
  have hval : ∀ u ∈ S, dedekindSum (u : ZMod p).val p =
      if u = 1 then ((p : ℚ) - 1) * (p - 2) / (12 * p) else ((p : ℚ) - 1) / (12 * p) := by
    intro u hu
    split_ifs with h1
    · subst h1; rw [Units.val_one, ZMod.val_one]; exact dedekindSum_one' (by omega)
    · exact dedekindSum_order_three' (by omega) (hcube u hu h1)
  have h1S : (1 : (ZMod p)ˣ) ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, H.one_mem⟩
  rw [hsub, sum_congr rfl hval, sum_ite, filter_eq', if_pos h1S, filter_ne', sum_singleton, sum_const,
    card_erase_of_mem h1S, hcard, nsmul_eq_mul]
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp
  push_cast
  ring

end SubgroupDedekind
