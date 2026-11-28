import Mathlib

/-!
Finite van der Corput differencing with a selectable short shift.
The finite-shift energy argument is adapted from OAI, Erdős 3,
`Estimates/ShiftDifferenceCount`. It uses only Mathlib here.
-/

namespace E138.Weyl

open Finset
open scoped BigOperators

private theorem mul_star_re_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem sum_integerInterval_eq_range {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, f x) =
      ∑ n ∈ Finset.range (v - u).toNat, f (u + (n : ℤ)) := by
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => u + (n : ℤ))
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Ico]
    omega
  · intro n hn m hm heq
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    refine ⟨(x - u).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n hn
    rfl

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem finite_support_shift_sum {V : Type*} [AddCommMonoid V]
    (Q T : Finset G) (f : G → V) (s : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x := by
  have hsub : Q.image (fun x => x + s) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hcover y hy
  calc
    _ = ∑ x ∈ Q.image (fun x => x + s), f (x - s) := by
      symm
      apply Finset.sum_subset hsub
      intro x _ hx
      apply hsupport
      intro hq
      exact hx (Finset.mem_image.mpr ⟨x - s, hq, sub_add_cancel x s⟩)
    _ = ∑ x ∈ Q, f x := by
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      simp

noncomputable def shiftCorrelation (Q : Finset G) (f : G → ℂ) (h : G) : ℂ :=
  ∑ x ∈ Q, f x * star (f (x + h))

theorem finite_support_shift_pair (Q T : Finset G) (f : G → ℂ) (s t : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s) * star (f (x - t))) = shiftCorrelation Q f (s - t) := by
  have hid (x : G) : x - s + (s - t) = x - t := by abel
  simpa only [shiftCorrelation, hid] using finite_support_shift_sum Q T
    (fun x => f x * star (f (x + (s - t)))) s
    (fun x hx => by rw [hsupport x hx, zero_mul]) hcover

theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ S, f x‖ ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  have hnorm := norm_sum_le S f
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa only [mul_comm] using hcs)

theorem finite_shift_energy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, ‖∑ s ∈ S, f (x - s)‖ ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have heq : (∑ x ∈ T, (∑ s ∈ S, f (x - s)) * star (∑ t ∈ S, f (x - t))) =
      ∑ s ∈ S, ∑ t ∈ S, shiftCorrelation Q f (s - t) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    exact finite_support_shift_pair Q T f t s hsupport (hcover t ht)
  simpa only [Complex.re_sum, mul_star_re_eq_norm_sq] using congrArg Complex.re heq

theorem finite_shift_cauchy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have hsum : (∑ x ∈ T, ∑ s ∈ S, f (x - s)) = (S.card : ℂ) * ∑ x ∈ Q, f x := by
    rw [Finset.sum_comm]
    have hshift : ∀ s ∈ S, (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x :=
      fun s hs => finite_support_shift_sum Q T f s hsupport (hcover s hs)
    rw [Finset.sum_congr rfl hshift]
    simp
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq T (fun x => ∑ s ∈ S, f (x - s))
  rw [hsum, norm_mul, Complex.norm_natCast, mul_pow,
    finite_shift_energy Q T S f hsupport hcover] at hcs
  exact hcs

theorem finite_shift_cauchy_norm (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖ := by
  apply (finite_shift_cauchy Q T S f hsupport hcover).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  exact Finset.sum_le_sum (fun t _ => Complex.re_le_norm _)

omit [DecidableEq G] in
theorem shiftCorrelation_zero_norm_le (Q : Finset G) (f : G → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) : ‖shiftCorrelation Q f 0‖ ≤ Q.card := by
  unfold shiftCorrelation
  calc
    _ ≤ ∑ x ∈ Q, ‖f x * star (f (x + 0))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      simp only [add_zero, norm_mul, norm_star]
      exact (mul_le_mul (hf x hx) (hf x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp

theorem exists_large_shift_pair (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧
      δ ^ 2 * Q.card / 4 ≤ ‖shiftCorrelation Q f (s - t)‖ := by
  have hN : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTR : (T.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hT
  by_contra hnone
  push Not at hnone
  have hterm (s : G) (hs : s ∈ S) (t : G) (ht : t ∈ S) :
      ‖shiftCorrelation Q f (s - t)‖ ≤ δ ^ 2 * Q.card / 4 +
        if s = t then (Q.card : ℝ) else 0 := by
    by_cases heq : s = t
    · subst t
      simp only [sub_self, ite_true]
      have hdiag := shiftCorrelation_zero_norm_le Q f hf
      have hnonneg : 0 ≤ δ ^ 2 * Q.card / 4 := by positivity
      linarith
    · simp only [if_neg heq, add_zero]
      exact (hnone s hs t ht heq).le
  have hsum : (∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖) ≤
      (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 4) + S.card * Q.card := by
    calc
      _ ≤ ∑ s ∈ S, ∑ t ∈ S,
          (δ ^ 2 * Q.card / 4 + if s = t then (Q.card : ℝ) else 0) :=
        Finset.sum_le_sum (fun s hs => Finset.sum_le_sum (fun t ht => hterm s hs t ht))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.sum_ite_eq]
        rw [Finset.sum_congr rfl (fun s hs => by rw [if_pos hs])]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have hupper := (finite_shift_cauchy_norm Q T S f hsupport hcover).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hTR
    (show 0 ≤ (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 4) + S.card * Q.card by positivity))
  have hlower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hδ.le hN.le) hscore 2) (sq_nonneg (S.card : ℝ))
  have hcombined := hlower.trans hupper'
  have hshift' := mul_le_mul_of_nonneg_right hshift
    (mul_nonneg hH.le (sq_nonneg (Q.card : ℝ)))
  have hpos : 0 < (S.card : ℝ) * (Q.card : ℝ) ^ 2 := mul_pos hH (sq_pos_of_pos hN)
  nlinarith

/-- On an arbitrary integer interval of length at least `H`, a mean of size
`δ` forces a nonzero shift shorter than `H` with correlation at least
`δ² |I| / 4`, as soon as `8 ≤ δ² H`. -/
theorem short_interval_correlation (u v : ℤ) (H : ℕ) (f : ℤ → ℂ)
    (hQ : (Ico u v).Nonempty) (hH : H ≤ (Ico u v).card)
    (hsupport : ∀ x, x ∉ Ico u v → f x = 0) (hf : ∀ x ∈ Ico u v, ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * (Ico u v).card ≤ ‖∑ x ∈ Ico u v, f x‖) :
    ∃ h : ℤ, h ≠ 0 ∧ h.natAbs < H ∧
      δ ^ 2 * (Ico u v).card / 4 ≤ ‖shiftCorrelation (Ico u v) f h‖ := by
  let S := Ico (0 : ℤ) (H : ℤ)
  let T := Ico u (v + H)
  have hcover : ∀ s ∈ S, ∀ x ∈ Ico u v, x + s ∈ T := by
    intro s hs x hx
    simp only [S, T, mem_Ico] at *
    omega
  have hT : T.card ≤ 2 * (Ico u v).card := by
    simp only [T, Int.card_Ico] at hH ⊢
    omega
  obtain ⟨s, hs, t, ht, hst, hc⟩ := exists_large_shift_pair (Ico u v) T S f hQ hsupport
    hf hcover hT hδ (by simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hshift)
    hscore
  refine ⟨s-t, sub_ne_zero.mpr hst, ?_, hc⟩
  simp only [S, mem_Ico] at hs ht
  omega

end E138.Weyl
