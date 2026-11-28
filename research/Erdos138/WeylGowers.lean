import Erdos138.WeylRecurrence

/-! The one-dimensional monomial recurrence in Gowers, Lemma 5.5, with the
printed exponent and threshold. The proof also gives a smaller threshold. -/

namespace E138.Weyl

open Erdos138IntervalFourier

/-- Gowers's exponent, with an explicit sufficient threshold smaller than the
one in Lemma 5.5. The modulus and the length are independent. -/
theorem monomial_recurrence_power {P k T : ℕ} [NeZero P] (a : ZMod P)
    (hk : 0 < k) (hT : (k.factorial*16^(2^k))^(2*k) ≤ T) :
    ∃ p : ℕ, 0 < p ∧ p ≤ T ∧
      (radius ((p:ZMod P)^k*a) : ℝ) ≤ (P:ℝ)*(T:ℝ)^(-1/((k*2^(k+1) : ℕ):ℝ)) := by
  let d := k*2^(k+1)
  let C := k.factorial*16^(2^k)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have hC : 0 < C := Nat.mul_pos k.factorial_pos (by positivity)
  have ht : 0 < T := (pow_pos hC (2*k)).trans_le hT
  have hT0 : (0:ℝ) < T := by exact_mod_cast ht
  let Y := (T:ℝ)^((d:ℝ)⁻¹)
  have hY : 1 ≤ Y := Real.one_le_rpow (by exact_mod_cast ht) (by positivity)
  have hY0 : 0 < Y := by linarith
  have hYpow : Y^d = (T:ℝ) := Real.rpow_inv_natCast_pow hT0.le hd
  have hdeg : 2^k*(2*k) = d := by dsimp [d]; rw [pow_succ 2 k]; ring
  have hCY : (C:ℝ) ≤ Y^(2^k) := by
    apply le_of_pow_le_pow_left₀ (n := 2*k) (by omega) (by positivity)
    rw [← pow_mul, hdeg, hYpow]
    exact_mod_cast hT
  let X := ⌈Y⌉₊
  have hX : 0 < X := Nat.ceil_pos.mpr hY0
  have hXY : Y ≤ (X:ℝ) := Nat.le_ceil _
  have hX2 : 8*(X:ℝ) ≤ 16*Y := by
    have hceil : (X:ℝ) < Y+1 := Nat.ceil_lt_add_one hY0.le
    linarith
  have hsize : ((k.factorial:ℝ)*(8*(X:ℝ))^(2^k))^k ≤ T := calc
    _ ≤ ((k.factorial:ℝ)*(16*Y)^(2^k))^k := by gcongr
    _ = ((C:ℝ)*Y^(2^k))^k := by simp only [C, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_pow, mul_assoc]
    _ ≤ ((Y^(2^k))*(Y^(2^k)))^k := by gcongr
    _ = (T:ℝ) := by
      rw [← sq, ← pow_mul, ← pow_mul, hdeg, hYpow]
  obtain ⟨p, hp, hpT, hr⟩ := monomial_recurrence_at_scale a hk hX (by exact_mod_cast hsize)
  refine ⟨p, hp, hpT, ?_⟩
  have hr' : (radius ((p:ZMod P)^k*a):ℝ)*X ≤ P := by exact_mod_cast hr
  change _ ≤ (P:ℝ)*(T:ℝ)^(-1/(d:ℝ))
  rw [neg_div, one_div, Real.rpow_neg hT0.le]
  change _ ≤ (P:ℝ)*Y⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ hY0).mpr ((mul_le_mul_of_nonneg_left hXY (by positivity)).trans hr')

private theorem printed_threshold (k : ℕ) (hk : 0 < k) :
    (k.factorial*16^(2^k))^(2*k) ≤ 2^(2^(32*k^2)) := by
  have hk2 : k ≤ 2^k := Nat.lt_two_pow_self.le
  have hf : k.factorial ≤ 2^(k*k) := calc
    _ ≤ k^k := Nat.factorial_le_pow k
    _ ≤ (2^k)^k := Nat.pow_le_pow_left hk2 _
    _ = _ := (pow_mul ..).symm
  have hkk : k*k ≤ 2^(2*k+2) := calc
    _ ≤ 2^k*2^k := Nat.mul_le_mul hk2 hk2
    _ = 2^(k+k) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right' (by decide) (by omega)
  have hfour : 4*2^k ≤ 2^(2*k+2) := calc
    _ = 2^(k+2) := by rw [pow_add]; ring
    _ ≤ _ := pow_le_pow_right' (by decide) (by omega)
  have hsum : k*k+4*2^k ≤ 2^(2*k+3) := calc
    _ ≤ 2^(2*k+2)+2^(2*k+2) := Nat.add_le_add hkk hfour
    _ = _ := by rw [pow_succ 2 (2*k+2)]; omega
  have htwo : 2*k ≤ 2^(k+1) := by rw [pow_succ]; omega
  have hexp : (k*k+4*2^k)*(2*k) ≤ 2^(32*k^2) := calc
    _ ≤ 2^(2*k+3)*2^(k+1) := Nat.mul_le_mul hsum htwo
    _ = 2^((2*k+3)+(k+1)) := (pow_add ..).symm
    _ ≤ _ := by
      apply pow_le_pow_right' (by decide)
      nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k by omega)]
  calc
    _ ≤ (2^(k*k)*16^(2^k))^(2*k) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hf) _
    _ = 2^((k*k+4*2^k)*(2*k)) := by
      rw [pow_mul 2 (k*k+4*2^k), pow_add, pow_mul 2 4]
      rfl
    _ ≤ _ := pow_le_pow_right' (by decide) hexp

/-- Gowers, Lemma 5.5. With k ≥ 2 and T ≥ 2^(2^(32 k²)), a positive
p ≤ T returns the monomial to within P T^(-1/(k 2^(k+1))) of zero. -/
theorem gowers_5_5 {P k T : ℕ} [NeZero P] (a : ZMod P) (hk : 2 ≤ k)
    (hT : 2^(2^(32*k^2)) ≤ T) :
    ∃ p : ℕ, 0 < p ∧ p ≤ T ∧
      (radius ((p:ZMod P)^k*a) : ℝ) ≤ (P:ℝ)*(T:ℝ)^(-1/((k*2^(k+1) : ℕ):ℝ)) :=
  monomial_recurrence_power a (by omega) ((printed_threshold k (by omega)).trans hT)

end E138.Weyl
