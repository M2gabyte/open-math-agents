import Erdos138.ComplexCube

/-! # The Fourier large spectrum and the Bohr subset of 2A − 2A -/

open Finset
open scoped Pointwise ComplexConjugate

namespace E138.BohrFreiman

variable {P : ℕ} [NeZero P]

noncomputable def density (A : Finset (ZMod P)) : ℝ := (A.card : ℝ) / P

def indicator (A : Finset (ZMod P)) (x : ZMod P) : ℂ := if x ∈ A then 1 else 0

/-- Squared form of the normalized Fourier threshold `α^(3/2)/4`. -/
noncomputable def largeSpectrum (A : Finset (ZMod P)) : Finset (ZMod P) :=
  univ.filter fun r => density A ^ 3 / 16 ≤ ‖fourierCoeff (indicator A) r‖ ^ 2

/-- Membership at the original magnitude threshold, for the Fourier transform divided by `P`. -/
theorem mem_largeSpectrum_iff (A : Finset (ZMod P)) (r : ZMod P) :
    r ∈ largeSpectrum A ↔
      density A * Real.sqrt (density A) / 4 ≤ ‖fourierCoeff (indicator A) r‖ := by
  have hα : 0 ≤ density A := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsq : (density A * Real.sqrt (density A) / 4) ^ 2 = density A ^ 3 / 16 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hα]
    ring
  simp only [largeSpectrum, mem_filter, mem_univ, true_and, ← hsq]
  exact sq_le_sq₀ (by positivity) (norm_nonneg _)

private theorem density_pos {A : Finset (ZMod P)} (hA : A.Nonempty) : 0 < density A :=
  div_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr (NeZero.pos P))

theorem density_le_one (A : Finset (ZMod P)) : density A ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (NeZero.pos P) : (0 : ℝ) < P)).mpr
  exact_mod_cast (show A.card ≤ P by simpa only [ZMod.card] using card_le_univ A)

theorem indicator_parseval (A : Finset (ZMod P)) :
    ∑ r, ‖fourierCoeff (indicator A) r‖ ^ 2 = density A := by
  rw [sum_norm_fourierCoeff_sq, Fintype.expect_eq_sum_div_card, ZMod.card]
  simp [indicator, density, apply_ite]

private theorem indicator_zero (A : Finset (ZMod P)) :
    fourierCoeff (indicator A) 0 = (density A : ℂ) := by
  simp [fourierCoeff, indicator, ZMod.dft_apply_zero, density]

/-- The large spectrum has at most `16 / α²` frequencies. -/
theorem card_largeSpectrum (A : Finset (ZMod P)) (hA : A.Nonempty) :
    ((largeSpectrum A).card : ℝ) ≤ 16 / density A ^ 2 := by
  have hα := density_pos hA
  have h := sum_le_sum (s := largeSpectrum A) (fun r hr =>
    (mem_filter.mp hr).2 : ∀ r ∈ largeSpectrum A, density A ^ 3 / 16 ≤ ‖fourierCoeff (indicator A) r‖ ^ 2)
  rw [sum_const, nsmul_eq_mul] at h
  have hsum := (h.trans (sum_le_univ_sum_of_nonneg
    (fun r => sq_nonneg ‖fourierCoeff (indicator A) r‖))).trans_eq (indicator_parseval A)
  apply (le_div_iff₀ (pow_pos hα 2)).mpr
  apply le_of_mul_le_mul_right _ hα
  linarith only [hsum]

private theorem invert_at (f : ZMod P → ℂ) (d : ZMod P) :
    ∑ r, ZMod.stdAddChar (r * d) * fourierCoeff f r = f d := by
  calc
    _ = ZMod.dft (ZMod.dft f) (-d) / (P : ℂ) := by
      rw [ZMod.dft_apply, sum_div]
      simp only [fourierCoeff, mul_neg, neg_neg, smul_eq_mul, mul_div_assoc]
    _ = _ := by
      rw [ZMod.dft_dft]
      simp [smul_eq_mul, NeZero.ne (P : ℂ)]

private theorem corr_zero_off {S : Finset (ZMod P)} (f : ZMod P → ℂ)
    (hs : ∀ x ∉ S, f x = 0) {d : ZMod P} (hd : d ∉ S - S) : autocorrelation f d = 0 := by
  have hz (x : ZMod P) : conj (f x) * f (x+d) = 0 := by
    by_cases hx : x ∈ S
    · have hy : x+d ∉ S := fun hy => hd (by simpa using sub_mem_sub hy hx)
      rw [hs _ hy, mul_zero]
    · simp [hs _ hx]
  simp [autocorrelation, hz]

private theorem double_corr_zero_off (A : Finset (ZMod P)) {d : ZMod P}
    (hd : d ∉ (A + A) - (A + A)) :
    autocorrelation (autocorrelation (indicator A)) d = 0 := by
  apply corr_zero_off (S := A - A) _ (fun x hx =>
    corr_zero_off (S := A) _ (fun y hy => by simp [indicator, hy]) hx)
  rintro hm
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hu
  obtain ⟨c, hc, e, he, rfl⟩ := mem_sub.mp hv
  apply hd
  rw [show (a-b)-(c-e) = (a+e)-(b+c) by abel]
  exact sub_mem_sub (add_mem_add ha he) (add_mem_add hb hc)

private theorem real_fourth_moment_at (A : Finset (ZMod P)) (d : ZMod P) :
    ∑ r, (ZMod.stdAddChar (r*d)).re * (‖fourierCoeff (indicator A) r‖ ^ 2) ^ 2 =
      (autocorrelation (autocorrelation (indicator A)) d).re := by
  have h := congrArg Complex.re (invert_at (autocorrelation (autocorrelation (indicator A))) d)
  simpa only [Complex.re_sum, fourierCoeff_autocorrelation, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.re_mul_ofReal] using h

private theorem character_close (z : ZMod P) :
    ‖ZMod.stdAddChar z - 1‖ ≤ 2 * Real.pi * |(z.valMinAbs : ℝ)| / P := by
  let t := z.valMinAbs
  have hangle : 2 * (Real.pi : ℂ) * Complex.I * t / P =
      Complex.I * ((2 * Real.pi * ((t : ℝ) / P) : ℝ) : ℂ) := by push_cast; ring
  have he : ZMod.stdAddChar z =
      Complex.exp (Complex.I * ((2 * Real.pi * ((t : ℝ) / P) : ℝ) : ℂ)) := by
    conv_lhs => rw [← z.coe_valMinAbs]
    rw [ZMod.stdAddChar_coe, ← hangle]
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, abs_div, abs_of_pos
    (Nat.cast_pos.mpr (NeZero.pos P) : (0 : ℝ) < P), mul_div_assoc]

/-- Every displacement in the radius `α/(32π)` Bohr neighbourhood of the large
spectrum lies in `2A - 2A`. The Fourier sum at that displacement has positive real part. -/
theorem mem_two_add_sub_two_of_spectrum (A : Finset (ZMod P)) (hA : A.Nonempty) {d : ZMod P}
    (hd : ∀ r ∈ largeSpectrum A,
      |((r*d).valMinAbs : ℝ)| ≤ density A / (32 * Real.pi) * P) :
    d ∈ (A + A) - (A + A) := by
  let α := density A
  let w (r : ZMod P) := ‖fourierCoeff (indicator A) r‖ ^ 2
  have hα : 0 < α := density_pos hA
  have hα₁ : α ≤ 1 := density_le_one A
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hw (r : ZMod P) : 0 ≤ w r := sq_nonneg _
  have hpoint (r : ZMod P) :
      (if r = 0 then α ^ 4 else 0) - α ^ 3 / 16 * w r ≤
        (ZMod.stdAddChar (r*d)).re * (w r) ^ 2 := by
    by_cases hr : r = 0
    · subst r
      have hw0 : w 0 = α ^ 2 := by
        simp [w, indicator_zero, Complex.norm_real, Real.norm_eq_abs, α]
      rw [if_pos rfl]
      simp only [zero_mul, AddChar.map_zero_eq_one, Complex.one_re, one_mul, hw0]
      nlinarith [pow_nonneg hα.le 5]
    rw [if_neg hr, zero_sub]
    by_cases hK : r ∈ largeSpectrum A
    · have hc : ‖ZMod.stdAddChar (r*d) - 1‖ ≤ α / 16 := by
        apply (character_close _).trans
        apply (div_le_iff₀ hP).mpr
        calc
          _ ≤ 2 * Real.pi * (α / (32 * Real.pi) * P) :=
            mul_le_mul_of_nonneg_left (hd _ hK) Real.two_pi_pos.le
          _ = _ := by field_simp [Real.pi_ne_zero]; ring
      have hRe := (abs_le.mp (Complex.abs_re_le_norm (ZMod.stdAddChar (r*d) - 1))).1
      have hnon : 0 ≤ (ZMod.stdAddChar (r*d)).re := by
        simp only [Complex.sub_re, Complex.one_re] at hRe
        linarith
      exact (neg_nonpos.mpr (mul_nonneg (by positivity) (hw r))).trans
        (mul_nonneg hnon (sq_nonneg _))
    · have hsmall : w r < α ^ 3 / 16 := lt_of_not_ge fun h => hK (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hRe : -1 ≤ (ZMod.stdAddChar (r*d)).re := by
        simpa only [AddChar.norm_apply] using (abs_le.mp (Complex.abs_re_le_norm (ZMod.stdAddChar (r*d)))).1
      have hl := mul_le_mul_of_nonneg_right hsmall.le (hw r)
      have hr' := mul_le_mul_of_nonneg_right hRe (sq_nonneg (w r))
      nlinarith only [hl, hr']
  have hsum := sum_le_sum (s := univ) (fun r _ => hpoint r)
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), ← mul_sum,
    show ∑ r, w r = α from indicator_parseval A, show ∑ r, _ = _ from real_fourth_moment_at A d] at hsum
  by_contra hout
  rw [double_corr_zero_off A hout, Complex.zero_re] at hsum
  nlinarith only [hsum, pow_pos hα 4]

end E138.BohrFreiman
