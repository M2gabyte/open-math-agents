import Erdos138.IntervalFourier

/-! Gowers 5.2 for the pushforward counting measure of an indexed sequence.
Repeated residues contribute once per index in the monomial exponential sum. -/

namespace E138.Weyl

open Finset Erdos138IntervalFourier
open scoped BigOperators ComplexConjugate

noncomputable def indexedChar {P : ℕ} [NeZero P] {ι : Type*}
    (s : Finset ι) (x : ι → ZMod P) (r : ZMod P) : ℂ :=
  ∑ n ∈ s, ZMod.stdAddChar (x n * r)

private theorem indexedZero {P : ℕ} [NeZero P] {ι : Type*} (s : Finset ι) (x : ι → ZMod P) :
    indexedChar s x 0 = (s.card : ℂ) := by simp [indexedChar]

private theorem intervalZero {P : ℕ} [NeZero P] (I : Finset (ZMod P)) :
    charSum I 0 = (I.card : ℂ) := by simp [charSum]

private theorem indexedNorm {P : ℕ} [NeZero P] {ι : Type*} (s : Finset ι)
    (x : ι → ZMod P) (r : ZMod P) : ‖indexedChar s x r‖ ≤ s.card := by
  simpa only [indexedChar, AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one] using
    norm_sum_le s (fun n => ZMod.stdAddChar (x n * r))

private theorem indexedVanishes {P : ℕ} [NeZero P] {ι : Type*}
    (s : Finset ι) (x : ι → ZMod P) (I : Finset (ZMod P))
    (hmiss : ∀ n ∈ s, ∀ i ∈ I, ∀ j ∈ I, x n ≠ i - j) :
    ∑ r, indexedChar s x r * conj (charSum I r) * charSum I r = 0 := by
  simp only [indexedChar, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro n hn
  simpa only [charSum, sum_singleton] using
    fejer_vanishes ({x n} : Finset (ZMod P)) I
      (by simpa only [mem_singleton, forall_eq] using hmiss n hn)

private theorem indexedMissing {P R : ℕ} [NeZero P] {ι : Type*} (s : Finset ι)
    (x : ι → ZMod P) (I : Finset (ZMod P))
    (hA : s.Nonempty) (hI : I.Nonempty) (hR : 0 < R)
    (hcut : 2*(P:ℝ)^2 ≤ (R:ℝ)*(I.card:ℝ)^2)
    (hdecay : ∀ r ≠ 0, ‖charSum I r‖ ≤ (P:ℝ)/(2*(radius r:ℝ)))
    (hmiss : ∀ n ∈ s, ∀ i ∈ I, ∀ j ∈ I, x n ≠ i-j) :
    ∃ r : ZMod P, r ≠ 0 ∧ radius r ≤ R ∧
      (s.card:ℝ)*I.card/(2*P) ≤ ‖indexedChar s x r‖ := by
  classical
  let c := (s.card:ℝ)*I.card/(2*P)
  let F (r : ZMod P) := indexedChar s x r*conj (charSum I r)*charSum I r
  let H := univ.filter (fun r : ZMod P => R < radius r)
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have hi : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hI
  have ha : (0:ℝ)<s.card := by exact_mod_cast card_pos.mpr hA
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsubset : (univ.erase (0 : ZMod P)) ⊆ univ := erase_subset _ _
  have hF : (∑ r ∈ univ.erase 0, F r) = -(F 0) :=
    (eq_neg_of_add_eq_zero_left ((sum_erase_add univ F (mem_univ 0)).trans
      (indexedVanishes s x I hmiss)))
  have hmass : (s.card:ℝ)*(I.card:ℝ)^2 ≤ ∑ r ∈ univ.erase 0, ‖indexedChar s x r‖*‖charSum I r‖^2 := by
    have h := norm_sum_le (univ.erase 0) F
    rw [hF, norm_neg] at h
    simpa only [F, norm_mul, Complex.norm_conj, indexedZero, intervalZero, Complex.norm_natCast,
      sq, mul_assoc] using h
  by_contra! hn
  have hsum : (∑ r ∈ univ.erase 0, ‖indexedChar s x r‖*‖charSum I r‖^2) ≤
      ∑ r, (c*‖charSum I r‖^2 + (if R < radius r then (s.card:ℝ)*‖charSum I r‖^2 else 0)) := by
    apply le_trans (sum_le_sum fun r (hr : r ∈ univ.erase 0) => ?_)
      (sum_le_sum_of_subset_of_nonneg hsubset (fun r _ _ => by positivity))
    by_cases ht : R < radius r
    · rw [if_pos ht]
      exact (mul_le_mul_of_nonneg_right (indexedNorm s x r) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [if_neg ht, add_zero]
      exact mul_le_mul_of_nonneg_right (hn r (ne_of_mem_erase hr) (le_of_not_gt ht)).le (sq_nonneg _)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum, fejer_parseval] at hsum
  have ht : (∑ r ∈ H, ‖charSum I r‖^2) ≤ (I.card:ℝ)^2/4 := by
    apply (fejer_tail hR I hdecay).trans
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*R)).mpr
    linarith only [hcut]
  have hbig := hmass.trans hsum
  have hlow : c*((P:ℝ)*I.card) = (s.card:ℝ)*(I.card:ℝ)^2/2 := by
    dsimp only [c]
    field_simp
  rw [hlow] at hbig
  have hpos : 0 < (s.card:ℝ)*(I.card:ℝ)^2 := by positivity
  linarith only [hbig, mul_le_mul_of_nonneg_left ht ha.le, hpos]

/-- The unnormalized sum has one character per index, including repeated values. -/
theorem indexed_interval_low_frequency {P R m : ℕ} [NeZero P] {ι : Type*}
    (s : Finset ι) (x : ι → ZMod P) (hA : s.Nonempty)
    (hm : 0 < m) (hmP : m ≤ P) (hR : 0 < R)
    (hcut : 2*(P:ℝ)^2 ≤ (R:ℝ)*(m:ℝ)^2)
    (hmiss : ∀ n ∈ s, ∀ i < m, ∀ j < m, x n ≠ (i : ZMod P)-(j : ZMod P)) :
    ∃ r : ZMod P, r ≠ 0 ∧ radius r ≤ R ∧
      (s.card:ℝ)*m/(2*P) ≤ ‖indexedChar s x r‖ := by
  let I := (range m).image (fun j : ℕ => (j:ZMod P))
  have hinj : Set.InjOn (fun j : ℕ => (j:ZMod P)) (range m) := by
    intro i hi j hj e
    have he := congrArg ZMod.val e
    simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hmP),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hmP)] using he
  have hcard : I.card=m := (card_image_of_injOn hinj).trans (card_range _)
  have hsum (r : ZMod P) : charSum I r = ∑ j ∈ range m, ZMod.stdAddChar (((j:ZMod P))*r) :=
    sum_image (fun i hi j hj e => hinj hi hj e)
  rw [← hcard]
  apply indexedMissing s x I hA (card_pos.mp (hcard ▸ hm)) hR
    (by simpa only [hcard] using hcut)
  · intro r hr
    rw [hsum, cast_radius]
    simpa only [zero_add] using (interval_character_sum r 0 m hr).trans (min_le_right _ _)
  · intro a ha i hi j hj e
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    exact hmiss a ha b (mem_range.mp hb) d (mem_range.mp hd) e

end E138.Weyl
