module

public import SubgroupDedekind.Maillet

@[expose] public section

/-! # The Maillet determinant at every level `2^a`

`det M = sgn · ∏_{ψ odd} B_{1,ψ}/2`, the product over the odd characters modulo `n = 2^a`, with
`sgn = (-1)^{e(n)}`, where `e(n) = 0` for `n = 4, 8` and `e(n) = n/8 - 1` for `n ≥ 16`. -/

open Finset

namespace SubgroupDedekind

/-- The residue `4t + 1` modulo `n`. -/
noncomputable abbrev u4 (n t : ℕ) : ZMod n := ((4 * t + 1 : ℕ) : ZMod n)

lemma sum_range_four (k : ℕ) (F : ℕ → ℂ) :
    ∑ x ∈ range (4 * k), F x = ∑ t ∈ range k, (F (4 * t) + F (4 * t + 1) + F (4 * t + 2) + F (4 * t + 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    ring_nf

lemma sum_range_four_reflect (k : ℕ) (F : ℕ → ℂ) :
    ∑ t ∈ range k, F (4 * t + 3) = ∑ t ∈ range k, F (4 * k - (4 * t + 1)) := by
  rw [← sum_range_reflect (fun t => F (4 * t + 3)) k]
  refine sum_congr rfl (fun t ht => ?_)
  rw [mem_range] at ht
  congr 1; omega

lemma sum_zmod_eq_sum_range {n : ℕ} [NeZero n] (G : ZMod n → ℂ) :
    ∑ x : ZMod n, G x = ∑ x ∈ range n, G (x : ZMod n) := by
  refine sum_bij' (fun x _ => x.val) (fun x _ => (x : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_range.mpr (ZMod.val_lt x)
  · intro x _; exact mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro x hx; exact ZMod.val_natCast_of_lt (mem_range.mp hx)
  · intro x _; rw [ZMod.natCast_zmod_val]

lemma mulChar_even_res {n : ℕ} (hn : 2 ∣ n) (ψ : MulChar (ZMod n) ℂ) (m : ℕ) :
    ψ ((2 * m : ℕ) : ZMod n) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime]
  intro h
  have := Nat.Coprime.coprime_dvd_left (dvd_mul_right 2 m) h
  have := Nat.Coprime.coprime_dvd_right hn this
  norm_num at this

lemma mulChar_reflect {n : ℕ} (ψ : MulChar (ZMod n) ℂ) {y : ℕ} (hy : y ≤ n) :
    ψ ((n - y : ℕ) : ZMod n) = ψ (-1) * ψ (y : ZMod n) := by
  rw [Nat.cast_sub hy, ZMod.natCast_self, zero_sub, ← map_mul, neg_one_mul]

/-- Splitting a character sum modulo `n` (`4 ∣ n`) over the residues `≡ 1` and `≡ 3 (mod 4)`. -/
lemma sum_mulChar_split {n : ℕ} (h4 : 4 ∣ n) (ψ : MulChar (ZMod n) ℂ) (H : ℕ → ℂ) :
    ∑ x ∈ range n, ψ (x : ZMod n) * H x =
      ∑ t ∈ range (n / 4), ψ (u4 n t) * (H (4 * t + 1) + ψ (-1) * H (n - (4 * t + 1))) := by
  have hn : n = 4 * (n / 4) := (Nat.mul_div_cancel' h4).symm
  have h2 : 2 ∣ n := dvd_trans (by norm_num) h4
  have key := sum_range_four (n / 4) (fun x => ψ (x : ZMod n) * H x)
  rw [← hn] at key
  rw [key]
  have e0 : ∀ t, ψ ((4 * t : ℕ) : ZMod n) = 0 := fun t => by
    rw [show 4 * t = 2 * (2 * t) by ring]; exact mulChar_even_res h2 ψ _
  have e2 : ∀ t, ψ ((4 * t + 2 : ℕ) : ZMod n) = 0 := fun t => by
    rw [show 4 * t + 2 = 2 * (2 * t + 1) by ring]; exact mulChar_even_res h2 ψ _
  simp only [e0, e2, zero_mul, zero_add, add_zero, sum_add_distrib]
  rw [sum_range_four_reflect (n / 4) (fun x => ψ (x : ZMod n) * H x), ← hn, ← sum_add_distrib]
  refine sum_congr rfl (fun t ht => ?_)
  rw [mem_range] at ht
  rw [mulChar_reflect ψ (by omega)]
  ring

/-- For an odd character, `B_{1,ψ}/2 = ∑_t ψ(4t+1) ((4t+1)/n - 1/2)`. -/
lemma bernoulliOne_half {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (ψ : MulChar (ZMod n) ℂ)
    (hψ : ψ (-1) = -1) :
    bernoulliOne ψ / 2 = ∑ t ∈ range (n / 4), ψ (u4 n t) * (((4 * t + 1 : ℕ) : ℂ) / n - 1 / 2) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold bernoulliOne
  rw [sum_mulChar_split h4 ψ (fun x => (x : ℂ)), hψ, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun t ht => ?_)
  rw [mem_range] at ht
  have hle : 4 * t + 1 ≤ n := by omega
  rw [Nat.cast_sub hle]
  field_simp
  ring

/-- For an even character, `∑_x φ(x) = 2 ∑_t φ(4t+1)`. -/
lemma sum_even_mulChar {n : ℕ} [NeZero n] (h4 : 4 ∣ n) (φ : MulChar (ZMod n) ℂ) (hφ : φ (-1) = 1) :
    ∑ x : ZMod n, φ x = 2 * ∑ t ∈ range (n / 4), φ (u4 n t) := by
  rw [sum_zmod_eq_sum_range]
  have := sum_mulChar_split h4 φ (fun _ => 1)
  simp only [mul_one, hφ] at this
  rw [this, mul_sum]
  refine sum_congr rfl (fun t _ => ?_)
  ring

/-! ## The level `n = 2^{b+2}` -/

lemma four_dvd_two_pow (b : ℕ) : 4 ∣ 2 ^ (b + 2) := ⟨2 ^ b, by ring⟩

lemma two_pow_div_four (b : ℕ) : 2 ^ (b + 2) / 4 = 2 ^ b := by
  rw [show 2 ^ (b + 2) = 4 * 2 ^ b by ring, Nat.mul_div_cancel_left _ (by norm_num)]

/-- The index of the product `(4t+1)(4j+1)` modulo `n`, in the form `4m + 1`. -/
def mIdx (n t j : ℕ) : ℕ := (4 * t + 1) * (4 * j + 1) % n / 4

lemma mIdx_spec {n : ℕ} (h4 : 4 ∣ n) (t j : ℕ) :
    4 * mIdx n t j + 1 = (4 * t + 1) * (4 * j + 1) % n := by
  have h1 : (4 * t + 1) * (4 * j + 1) % n % 4 = 1 := by
    rw [Nat.mod_mod_of_dvd _ h4, Nat.mul_mod, show (4 * t + 1) % 4 = 1 by omega,
      show (4 * j + 1) % 4 = 1 by omega]
  unfold mIdx
  have := Nat.div_add_mod ((4 * t + 1) * (4 * j + 1) % n) 4
  omega

lemma mIdx_lt {n : ℕ} (h4 : 4 ∣ n) (hn : 0 < n) (t j : ℕ) : mIdx n t j < n / 4 := by
  have h := mIdx_spec h4 t j
  have hl : (4 * t + 1) * (4 * j + 1) % n < n := Nat.mod_lt _ hn
  obtain ⟨c, rfl⟩ := h4
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  omega

lemma u4_mul {n : ℕ} (h4 : 4 ∣ n) (t j : ℕ) : u4 n (mIdx n t j) = u4 n t * u4 n j := by
  unfold u4
  rw [mIdx_spec h4, ZMod.natCast_mod, Nat.cast_mul]

lemma coprime_u4 (b t : ℕ) : Nat.Coprime (4 * t + 1) (2 ^ (b + 2)) := by
  apply Nat.Coprime.pow_right
  exact Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))

lemma isUnit_u4 (b t : ℕ) : IsUnit (u4 (2 ^ (b + 2)) t) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (coprime_u4 b t)

lemma inv_mul_u4 (b t : ℕ) (ψ : MulChar (ZMod (2 ^ (b + 2))) ℂ) :
    ψ⁻¹ (u4 (2 ^ (b + 2)) t) * ψ (u4 (2 ^ (b + 2)) t) = 1 := by
  rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply (isUnit_u4 b t)]

lemma mIdx_injective (b : ℕ) (t : ℕ) :
    Function.Injective fun j : Fin (2 ^ (b + 2) / 4) => (⟨mIdx (2 ^ (b + 2)) t j,
      mIdx_lt (four_dvd_two_pow b) (by positivity) t j⟩ : Fin (2 ^ (b + 2) / 4)) := by
  intro j j' h
  simp only [Fin.mk.injEq] at h
  have hs := mIdx_spec (four_dvd_two_pow b) t j
  have hs' := mIdx_spec (four_dvd_two_pow b) t j'
  have hmod : (4 * t + 1) * (4 * j + 1) ≡ (4 * t + 1) * (4 * j' + 1) [MOD 2 ^ (b + 2)] := by
    unfold Nat.ModEq; rw [← hs, ← hs', h]
  have hc := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.symm (coprime_u4 b t)) hmod
  have hj : (j : ℕ) < 2 ^ b := lt_of_lt_of_eq j.isLt (two_pow_div_four b)
  have hj' : (j' : ℕ) < 2 ^ b := lt_of_lt_of_eq j'.isLt (two_pow_div_four b)
  have h4k : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
  have hlt : 4 * (j : ℕ) + 1 < 2 ^ (b + 2) := by omega
  have hlt' : 4 * (j' : ℕ) + 1 < 2 ^ (b + 2) := by omega
  unfold Nat.ModEq at hc
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at hc
  ext; omega

lemma maillet_apply_eq (b : ℕ) (t j : Fin (2 ^ (b + 2) / 4)) :
    ((maillet (2 ^ (b + 2)) t j : ℚ) : ℂ) =
      ((4 * mIdx (2 ^ (b + 2)) t j + 1 : ℕ) : ℂ) / (2 ^ (b + 2) : ℕ) - 1 / 2 := by
  rw [mIdx_spec (four_dvd_two_pow b)]
  simp [maillet]

/-- There are `2^b` odd characters modulo `2^{b+2}`. -/
lemma card_odd_mulChar (b : ℕ) :
    Fintype.card {ψ : MulChar (ZMod (2 ^ (b + 2))) ℂ // ψ (-1) = -1} = 2 ^ b := by
  classical
  set n := 2 ^ (b + 2) with hn
  have hcard : Fintype.card (MulChar (ZMod n) ℂ) = 2 ^ (b + 1) := by
    rw [← Nat.card_eq_fintype_card, MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, hn,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp [pow_succ]
  have : Fact (2 < n) := ⟨by rw [hn]; have := Nat.one_lt_two_pow_iff.mpr (by omega : b + 2 ≠ 0); calc
      2 < 4 := by norm_num
      _ ≤ 2 ^ (b + 2) := by rw [pow_add]; exact Nat.le_mul_of_pos_left _ (by positivity)⟩
  have hsq : ∀ ψ : MulChar (ZMod n) ℂ, ψ (-1) = 1 ∨ ψ (-1) = -1 := by
    intro ψ
    have h : ψ (-1) * ψ (-1) = 1 := by rw [← map_mul]; simp
    have : (ψ (-1) - 1) * (ψ (-1) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  obtain ⟨ω, hω⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod n) ℂ
    (ZMod.neg_one_ne_one)
  have hω' : ω (-1) = -1 := (hsq ω).resolve_left hω
  have hωi : ω⁻¹ (-1) = -1 := by rw [MulChar.inv_apply_eq_inv', hω']; norm_num
  have hbij : (univ.filter fun ψ : MulChar (ZMod n) ℂ => ψ (-1) = 1).card =
      (univ.filter fun ψ : MulChar (ZMod n) ℂ => ψ (-1) = -1).card := by
    refine card_bij' (fun ψ _ => ω * ψ) (fun ψ _ => ω⁻¹ * ψ) ?_ ?_ ?_ ?_
    · intro ψ hψ; simp only [mem_filter, mem_univ, true_and] at hψ ⊢
      rw [MulChar.mul_apply, hω', hψ]; ring
    · intro ψ hψ; simp only [mem_filter, mem_univ, true_and] at hψ ⊢
      rw [MulChar.mul_apply, hωi, hψ]; ring
    · intro ψ _; simp [← mul_assoc]
    · intro ψ _; simp [← mul_assoc]
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (MulChar (ZMod n) ℂ)))
    (fun ψ : MulChar (ZMod n) ℂ => ψ (-1) = -1)
  have hneg : (univ.filter fun ψ : MulChar (ZMod n) ℂ => ¬ ψ (-1) = -1) =
      univ.filter fun ψ : MulChar (ZMod n) ℂ => ψ (-1) = 1 := by
    ext ψ; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact (hsq ψ).resolve_right h
    · intro h; rw [h]; norm_num
  rw [hneg, hbij, card_univ, hcard] at hsplit
  rw [pow_succ] at hsplit
  have hres : (univ.filter fun ψ : MulChar (ZMod n) ℂ => ψ (-1) = -1).card = 2 ^ b := by omega
  rw [Fintype.card_subtype]
  convert hres

/-- The odd characters modulo `2^{b+2}`. -/
abbrev OddChar (b : ℕ) := {ψ : MulChar (ZMod (2 ^ (b + 2))) ℂ // ψ (-1) = -1}

lemma inv_odd {b : ℕ} (ψ : OddChar b) : ψ.1⁻¹ (-1) = -1 := by
  rw [MulChar.inv_apply_eq_inv', ψ.2]; norm_num

/-- `ψ ↦ ψ⁻¹` on the odd characters. -/
noncomputable def invPerm (b : ℕ) : Equiv.Perm (OddChar b) where
  toFun ψ := ⟨ψ.1⁻¹, inv_odd ψ⟩
  invFun ψ := ⟨ψ.1⁻¹, inv_odd ψ⟩
  left_inv ψ := by ext1; simp
  right_inv ψ := by ext1; simp

lemma card_oddChar (b : ℕ) : Fintype.card (OddChar b) = 2 ^ (b + 2) / 4 := by
  rw [card_odd_mulChar, two_pow_div_four]

/-- **The Maillet determinant through the odd characters**, with the sign of `ψ ↦ ψ⁻¹`. -/
theorem maillet_det_eq_sign_mul (b : ℕ) :
    ((maillet (2 ^ (b + 2))).det : ℂ) =
      ((Equiv.Perm.sign (invPerm b) : ℤ) : ℂ) * ∏ ψ : OddChar b, bernoulliOne ψ.1 / 2 := by
  set n := 2 ^ (b + 2) with hn
  have h4 : 4 ∣ n := four_dvd_two_pow b
  have hn0 : 0 < n := by positivity
  let e : OddChar b ≃ Fin (n / 4) := Fintype.equivFinOfCardEq (card_oddChar b)
  let X : Matrix (OddChar b) (OddChar b) ℂ := Matrix.of fun α ψ => ψ.1 (u4 n (e α))
  let Z : Matrix (OddChar b) (OddChar b) ℂ := Matrix.of fun ψ α => ψ.1⁻¹ (u4 n (e α))
  let A : Matrix (OddChar b) (OddChar b) ℂ :=
    ((maillet n).map (Rat.castHom ℂ)).submatrix e e
  let lam : OddChar b → ℂ := fun ψ => bernoulliOne ψ.1 / 2
  -- the eigenvector relation
  have hAX : A * X = (X.submatrix id (invPerm b)) * Matrix.diagonal lam := by
    ext α ψ
    simp only [A, X, lam, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Rat.coe_castHom, Matrix.diagonal_apply, id, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [bernoulliOne_half h4 hn0 ψ.1 ψ.2]
    set t := e α
    let G : ℕ → ℂ := fun m => ψ.1 (u4 n m) * (((4 * m + 1 : ℕ) : ℂ) / n - 1 / 2)
    have hrel : ∀ β : OddChar b, ((maillet n t (e β) : ℚ) : ℂ) * ψ.1 (u4 n (e β)) =
        (invPerm b ψ).1 (u4 n t) * G (mIdx n t (e β)) := by
      intro β
      simp only [G]
      rw [maillet_apply_eq b t (e β), u4_mul h4, map_mul]
      have hinv := inv_mul_u4 b t ψ.1
      change (ψ.1⁻¹ (u4 n t)) * _ = 1 at hinv
      change _ = ψ.1⁻¹ (u4 n t) * _
      linear_combination (-(ψ.1 (u4 n (e β)) *
        (((4 * mIdx n t (e β) + 1 : ℕ) : ℂ) / n - 1 / 2))) * hinv
    rw [Fintype.sum_congr _ _ hrel, ← mul_sum]
    congr 1
    rw [Equiv.sum_comp e (fun j => G (mIdx n t j))]
    have hbij := (mIdx_injective b t).bijective_of_finite
    rw [Fintype.sum_bijective _ hbij (fun j : Fin (n / 4) => G (mIdx n t j))
      (fun m : Fin (n / 4) => G m) (fun j => rfl)]
    exact Fin.sum_univ_eq_sum_range G (n / 4)
  -- orthogonality
  have hZX : Z * X = ((n / 4 : ℕ) : ℂ) • (1 : Matrix (OddChar b) (OddChar b) ℂ) := by
    ext ψ ψ'
    simp only [Z, X, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_equiv e (fun α => ψ.1⁻¹ (u4 n (e α)) * ψ'.1 (u4 n (e α)))
      (fun j => (ψ.1⁻¹ * ψ'.1) (u4 n j)) (fun α => by rw [MulChar.mul_apply])]
    rw [Fin.sum_univ_eq_sum_range (fun j => (ψ.1⁻¹ * ψ'.1) (u4 n j)) (n / 4)]
    have heven : (ψ.1⁻¹ * ψ'.1) (-1) = 1 := by
      rw [MulChar.mul_apply, inv_odd ψ, ψ'.2]; norm_num
    have hs := sum_even_mulChar h4 (ψ.1⁻¹ * ψ'.1) heven
    split_ifs with hpp
    · subst hpp
      have hcu : Fintype.card (ZMod n)ˣ = 2 ^ (b + 1) := by
        rw [ZMod.card_units_eq_totient, hn, Nat.totient_prime_pow Nat.prime_two (by omega)]
        simp [pow_succ]
      rw [MulChar.inv_mul, MulChar.sum_one_eq_card_units, hcu] at hs
      have : ((n / 4 : ℕ) : ℂ) = 2 ^ b := by rw [hn, two_pow_div_four]; push_cast; ring
      rw [this, MulChar.inv_mul]
      simp only [Nat.cast_pow, Nat.cast_ofNat] at hs
      linear_combination -hs / 2
    · have hne : ψ.1⁻¹ * ψ'.1 ≠ 1 := by
        intro h; apply hpp; ext1; exact (inv_mul_eq_one.mp h)
      rw [MulChar.sum_eq_zero_of_ne_one hne] at hs
      linear_combination -hs / 2
  have hdetX : X.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hZX
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
    have hK0 : ((n / 4 : ℕ) : ℂ) ≠ 0 := by
      rw [hn, two_pow_div_four]; exact_mod_cast (by positivity : 2 ^ b ≠ 0)
    exact (pow_ne_zero _ hK0) this.symm
  have hdetA : A.det = ((maillet n).det : ℂ) := by
    simp only [A]
    rw [Matrix.det_submatrix_equiv_self]
    exact ((Rat.castHom ℂ).map_det (maillet n)).symm
  have h := congrArg Matrix.det hAX
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal, hdetA] at h
  have : ((maillet n).det : ℂ) * X.det =
      (((Equiv.Perm.sign (invPerm b) : ℤ) : ℂ) * ∏ ψ : OddChar b, lam ψ) * X.det := by
    rw [h]; push_cast; ring
  exact mul_right_cancel₀ hdetX this

/-! ## The sign -/

/-- The sign of an involution with `f` fixed points on `N` elements is `(-1)^{(N - f)/2}`. -/
lemma sign_involution {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (h : ∀ x, σ (σ x) = x) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) = (-1) ^ ((Fintype.card α - (univ.filter fun x => σ x = x).card) / 2) := by
  have hσ2 : σ ^ 2 = 1 := by ext x; simp [sq, h]
  have hall : ∀ m ∈ σ.cycleType, m = 2 := fun m hm =>
    le_antisymm (Nat.le_of_dvd two_pos (dvd_trans (Equiv.Perm.dvd_of_mem_cycleType hm)
      (orderOf_dvd_of_pow_eq_one hσ2))) (Equiv.Perm.two_le_of_mem_cycleType hm)
  have hrep := Multiset.eq_replicate_card.mpr hall
  set c := Multiset.card σ.cycleType with hc
  have hsum : σ.cycleType.sum = 2 * c := by
    conv_lhs => rw [hrep]
    rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hsupp : σ.support.card + (univ.filter fun x => σ x = x).card = Fintype.card α := by
    have := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun x => σ x ≠ x)
    simp only [not_not, card_univ] at this
    have hs : σ.support = univ.filter fun x => σ x ≠ x := by ext x; simp [Equiv.Perm.mem_support]
    rw [hs]; exact this
  rw [Equiv.Perm.sum_cycleType] at hsum
  have hc' : (Fintype.card α - (univ.filter fun x => σ x = x).card) / 2 = c := by omega
  rw [hc', Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, hsum, ← hc]
  push_cast
  rw [pow_add, pow_mul]; norm_num

lemma five_spec (b m : ℕ) : 4 * (5 ^ m % 2 ^ (b + 2) / 4) + 1 = 5 ^ m % 2 ^ (b + 2) := by
  have h1 : 5 ^ m % 2 ^ (b + 2) % 4 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (four_dvd_two_pow b), Nat.pow_mod]; norm_num
  have := Nat.div_add_mod (5 ^ m % 2 ^ (b + 2)) 4
  omega

/-- Every residue `4t + 1` modulo `2^{b+2}` is a power of `5`. -/
lemma u4_eq_five_pow (b t : ℕ) (ht : t < 2 ^ b) :
    ∃ m, u4 (2 ^ (b + 2)) t = (5 : ZMod (2 ^ (b + 2))) ^ m := by
  set n := 2 ^ (b + 2) with hn
  have hord : orderOf (5 : ZMod n) = 2 ^ b := ZMod.orderOf_five b
  let f : ℕ → ℕ := fun m => 5 ^ m % n / 4
  have hf : ∀ m, u4 n (f m) = (5 : ZMod n) ^ m := by
    intro m; unfold u4; simp only [f]; rw [five_spec b m, ZMod.natCast_mod]; push_cast; rfl
  have hfr : ∀ m ∈ range (2 ^ b), f m ∈ range (2 ^ b) := by
    intro m _
    rw [mem_range]
    have := mIdx_lt (four_dvd_two_pow b) (by positivity) 0 0
    have hl : 5 ^ m % n < n := Nat.mod_lt _ (by positivity)
    have h4k : n = 4 * 2 ^ b := by rw [hn]; ring
    simp only [f]; omega
  have hinj : ∀ m₁ m₂ (h1 : m₁ ∈ range (2 ^ b)) (h2 : m₂ ∈ range (2 ^ b)), f m₁ = f m₂ → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 he
    have e : (5 : ZMod n) ^ m₁ = (5 : ZMod n) ^ m₂ := by rw [← hf, ← hf, he]
    exact pow_injOn_Iio_orderOf (by rw [hord]; exact mem_range.mp h1) (by rw [hord]; exact mem_range.mp h2) e
  obtain ⟨m, _, hm⟩ := surj_on_of_inj_on_of_card_le (fun m _ => f m) hfr hinj le_rfl t (mem_range.mpr ht)
  exact ⟨m, by rw [hm, hf]⟩

/-- An odd character modulo `2^{b+2}` is determined by its value at `5`. -/
lemma oddChar_ext {b : ℕ} {ψ ψ' : OddChar b} (h5 : ψ.1 5 = ψ'.1 5) : ψ = ψ' := by
  set n := 2 ^ (b + 2) with hn
  have hu : ∀ t, t < 2 ^ b → ψ.1 (u4 n t) = ψ'.1 (u4 n t) := by
    intro t ht
    obtain ⟨m, hm⟩ := u4_eq_five_pow b t ht
    rw [hm, map_pow, map_pow, h5]
  have h4k : n = 4 * 2 ^ b := by rw [hn]; ring
  have h2 : 2 ∣ n := ⟨2 * 2 ^ b, by rw [h4k]; ring⟩
  ext1
  apply MulChar.ext'
  intro x
  rw [← ZMod.natCast_zmod_val x]
  set v := x.val with hv
  have hvn : v < n := ZMod.val_lt x
  rcases Nat.even_or_odd v with ⟨w, hw⟩ | ⟨w, hw⟩
  · rw [hw, show w + w = 2 * w by ring, mulChar_even_res h2, mulChar_even_res h2]
  · rcases Nat.even_or_odd w with ⟨y, hy⟩ | ⟨y, hy⟩
    · have : v = 4 * y + 1 := by omega
      rw [this]
      exact hu y (by omega)
    · have : v = n - (4 * (2 ^ b - 1 - y) + 1) := by omega
      rw [this, mulChar_reflect _ (by omega), mulChar_reflect _ (by omega), ψ.2, ψ'.2]
      rw [hu _ (by omega)]

lemma five_pow_card (b : ℕ) (ψ : MulChar (ZMod (2 ^ (b + 2))) ℂ) : ψ 5 ^ (2 ^ b) = 1 := by
  rw [← map_pow, ← ZMod.orderOf_five b, pow_orderOf_eq_one, map_one]

lemma invPerm_fixed_iff {b : ℕ} (ψ : OddChar b) :
    invPerm b ψ = ψ ↔ ψ.1 5 = 1 ∨ ψ.1 5 = -1 := by
  have hne : ψ.1 5 ≠ 0 := by
    intro h; have := five_pow_card b ψ.1; rw [h, zero_pow (by positivity)] at this; norm_num at this
  constructor
  · intro h
    have h' : ψ.1⁻¹ 5 = ψ.1 5 := by
      have := congrArg (fun φ : OddChar b => φ.1 5) h; simpa [invPerm] using this
    rw [MulChar.inv_apply_eq_inv'] at h'
    have hsq : ψ.1 5 * ψ.1 5 = 1 := by
      calc ψ.1 5 * ψ.1 5 = ψ.1 5 * (ψ.1 5)⁻¹ := by rw [h']
        _ = 1 := mul_inv_cancel₀ hne
    have : (ψ.1 5 - 1) * (ψ.1 5 + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h0 | h0
    · left; linear_combination h0
    · right; linear_combination h0
  · intro h
    apply oddChar_ext
    show ψ.1⁻¹ 5 = ψ.1 5
    rw [MulChar.inv_apply_eq_inv']
    rcases h with h | h <;> rw [h] <;> norm_num

lemma card_fixed_invPerm (b : ℕ) (hb : 1 ≤ b) :
    (univ.filter fun ψ : OddChar b => invPerm b ψ = ψ).card = 2 := by
  classical
  set v : OddChar b → ℂ := fun ψ => ψ.1 5 with hv
  have hinj : Function.Injective v := fun ψ ψ' h => oddChar_ext h
  have hroots : univ.image v = Polynomial.nthRootsFinset (2 ^ b) (1 : ℂ) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨ψ, _, rfl⟩ := mem_image.mp hz
      rw [Polynomial.mem_nthRootsFinset (by positivity)]
      exact five_pow_card b ψ.1
    · rw [card_image_of_injective _ hinj, card_univ, card_oddChar, two_pow_div_four,
        (Complex.isPrimitiveRoot_exp (2 ^ b) (by positivity)).card_nthRootsFinset]
  have hfil : univ.filter (fun ψ : OddChar b => invPerm b ψ = ψ) =
      univ.filter (fun ψ : OddChar b => v ψ = 1 ∨ v ψ = -1) := by
    ext ψ; simp only [mem_filter, mem_univ, true_and, hv]; exact invPerm_fixed_iff ψ
  rw [hfil, ← card_image_of_injective _ hinj]
  have heven : Even (2 ^ b) := (Nat.even_pow' (by omega)).mpr even_two
  have h1 : (1 : ℂ) ∈ univ.image v := by
    rw [hroots, Polynomial.mem_nthRootsFinset (by positivity)]; simp
  have hm1 : (-1 : ℂ) ∈ univ.image v := by
    rw [hroots, Polynomial.mem_nthRootsFinset (by positivity)]; exact heven.neg_one_pow
  have : (univ.filter (fun ψ : OddChar b => v ψ = 1 ∨ v ψ = -1)).image v = {1, -1} := by
    ext z
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩; exact hψ
    · rintro (rfl | rfl)
      · obtain ⟨ψ, _, hψ⟩ := mem_image.mp h1; exact ⟨ψ, Or.inl hψ, hψ⟩
      · obtain ⟨ψ, _, hψ⟩ := mem_image.mp hm1; exact ⟨ψ, Or.inr hψ, hψ⟩
  rw [this, card_insert_of_notMem (by norm_num), card_singleton]

lemma sign_invPerm (b : ℕ) :
    ((Equiv.Perm.sign (invPerm b) : ℤ) : ℂ) = (-1) ^ ((2 ^ b - 2) / 2) := by
  classical
  rw [sign_involution (invPerm b) (fun ψ => by ext1; simp [invPerm]), card_oddChar, two_pow_div_four]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    have : (univ.filter fun ψ : OddChar 0 => invPerm 0 ψ = ψ).card ≤ 1 := by
      calc _ ≤ (univ : Finset (OddChar 0)).card := card_filter_le _ _
        _ = 1 := by rw [card_univ, card_oddChar]; norm_num
    congr 1; omega
  · rw [card_fixed_invPerm b hb]

/-- **The Maillet determinant at every level `2^a`**.
For `n = 2^{b+2}`, `det M = (-1)^{(2^b - 2)/2} ∏_{ψ odd} B_{1,ψ}/2`, the product over the odd
characters `ψ` modulo `n`, with truncated (natural-number) subtraction and division in the
exponent: it is `0` for `n = 4, 8` and `n/8 - 1` for `n ≥ 16`. The factorization is classical (Carlitz and Olson, Metsänkylä,
Tateyama, Wang, Okada, Girstmair; see the companion paper), here in a centred form for the set of
representatives `S = {j ≡ 1 (mod 4)}`. -/
theorem maillet_factorization' (b : ℕ) :
    ((maillet (2 ^ (b + 2))).det : ℂ) = (-1) ^ ((2 ^ b - 2) / 2) *
      ∏ ψ ∈ univ.filter (fun ψ : MulChar (ZMod (2 ^ (b + 2))) ℂ => ψ (-1) = -1), bernoulliOne ψ / 2 := by
  rw [maillet_det_eq_sign_mul, sign_invPerm]
  congr 1
  exact (prod_subtype _ (fun ψ => by simp) (fun ψ => bernoulliOne ψ / 2)).symm

end SubgroupDedekind
