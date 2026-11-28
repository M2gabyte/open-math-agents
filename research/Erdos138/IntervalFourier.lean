import Mathlib

/-!
# A missing interval of differences gives a low-frequency Fourier coefficient

This is the Fejér kernel argument in W. T. Gowers, A new proof of Szemerédi's
theorem, Lemmas 5.1 and 5.2. Orthogonality counts triples with a prescribed
difference. At each nonzero radius the interval transform decays inversely
with that radius. Each radius occurs at most twice and the reciprocal square
tail telescopes. For an interval of length m the admissible cutoff is any
positive integer R with 2 P² ≤ R m².
-/

/- Quantitative Fourier decay on ordinary intervals, Gowers Lemma 5.1. -/

open Finset
open scoped BigOperators

namespace Erdos138IntervalFourier

private theorem character_gap {P : ℕ} [NeZero P] (r : ZMod P) :
    4*|(r.valMinAbs : ℝ)|/(P : ℝ) ≤ ‖ZMod.stdAddChar r - 1‖ := by
  let t := r.valMinAbs
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hnat := r.natAbs_valMinAbs_le
  change t.natAbs ≤ P/2 at hnat
  have hn : t.natAbs*2 ≤ P := by omega
  have ht : |(t:ℝ)| * 2 ≤ (P:ℝ) := by
    have hcast : (t.natAbs:ℤ)*2 ≤ (P:ℤ) := by exact_mod_cast hn
    rw [Int.natCast_natAbs] at hcast
    exact_mod_cast hcast
  have hangle : 2*(Real.pi : ℂ)*Complex.I*t/P =
      Complex.I*((2*Real.pi*((t:ℝ)/P) : ℝ):ℂ) := by push_cast; ring
  have harg : |Real.pi*((t:ℝ)/P)| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hP]
    have hh : |(t:ℝ)|/(P:ℝ) ≤ 1/2 := (div_le_iff₀ hP).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin harg
  have he : ZMod.stdAddChar r = Complex.exp (Complex.I*((2*Real.pi*((t:ℝ)/P) : ℝ):ℂ)) := by
    conv_lhs => rw [← r.coe_valMinAbs]
    rw [ZMod.stdAddChar_coe, ← hangle]
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hang : 2*Real.pi*((t:ℝ)/P)/2 = Real.pi*((t:ℝ)/P) := by ring
  simp only [Real.norm_eq_abs, hang, abs_mul, abs_of_pos Real.pi_pos,
    abs_div, abs_of_pos hP] at hsin ⊢
  have heq : 2/Real.pi*(Real.pi*(|(t:ℝ)|/(P:ℝ))) = 2*|(t:ℝ)|/(P:ℝ) := by
    field_simp [Real.pi_ne_zero]
  rw [heq] at hsin
  change 4*|(t:ℝ)|/(P:ℝ) ≤ _
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ = 2*(2*|(t:ℝ)|/(P:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsin zero_le_two

/-- The modulus of the (unnormalized) character sum over a translated progression
of common difference one is bounded by both its length and the inverse circular
frequency. This formulation counts the terms even if the interval wraps. -/
theorem interval_character_sum {P : ℕ} [NeZero P] (r a : ZMod P) (m : ℕ) (hr : r ≠ 0) :
    ‖∑ j ∈ range m, ZMod.stdAddChar ((a+(j:ZMod P))*r)‖ ≤
      min (m:ℝ) ((P:ℝ)/(2*|(r.valMinAbs:ℝ)|)) := by
  let z := ZMod.stdAddChar r
  let S := ∑ j ∈ range m, z^j
  have hz : ‖z‖ = 1 := AddChar.norm_apply _ r
  have hsum : (∑ j ∈ range m, ZMod.stdAddChar ((a+(j:ZMod P))*r)) =
      ZMod.stdAddChar (a*r)*S := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [add_mul, AddChar.map_add_eq_mul, z, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [hsum,norm_mul,AddChar.norm_apply,one_mul]
  refine le_min ?_ ?_
  · calc
      ‖S‖ ≤ ∑ j ∈ range m, ‖z^j‖ := norm_sum_le _ _
      _ = (m:ℝ) := by simp [hz]
  have hprod : ‖S‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul]
    change ‖(∑ j ∈ range m, z ^ j)*(z-1)‖ ≤ 2
    rw [geom_sum_mul]
    simpa only [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two] using norm_sub_le (z^m) 1
  have ht : 0 < |(r.valMinAbs:ℝ)| := abs_pos.mpr (by exact_mod_cast fun h => hr (r.valMinAbs_eq_zero.mp h))
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have h := (mul_le_mul_of_nonneg_left (character_gap r) (norm_nonneg S)).trans hprod
  apply (le_div_iff₀ (mul_pos zero_lt_two ht)).mpr
  rw [← mul_div_assoc, div_le_iff₀ hP] at h
  linarith only [h]

end Erdos138IntervalFourier

/- The Fejér-kernel identity detecting a missing difference set in Gowers Lemma 5.2. -/

open Finset
open scoped BigOperators ComplexConjugate

namespace Erdos138IntervalFourier

noncomputable def charSum {P : ℕ} [NeZero P] (A : Finset (ZMod P)) (r : ZMod P) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (a*r)

private theorem sum_character {P : ℕ} [NeZero P] (t : ZMod P) :
    (∑ r : ZMod P, ZMod.stdAddChar (t*r)) = if t=0 then (P:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar P h)

/-- Character orthogonality counts triples with a prescribed difference. -/
theorem fejer_triples {P : ℕ} [NeZero P] (A I : Finset (ZMod P)) :
    (∑ r, charSum A r * conj (charSum I r) * charSum I r) =
      ∑ a ∈ A, ∑ i ∈ I, ∑ j ∈ I, if a-i+j=0 then (P:ℂ) else 0 := by
  calc
    _ = ∑ r, ∑ a ∈ A, ∑ i ∈ I, ∑ j ∈ I, ZMod.stdAddChar ((a-i+j)*r) := by
      apply sum_congr rfl
      intro r _
      simp only [charSum, map_sum]
      rw [mul_assoc, sum_mul]
      apply sum_congr rfl
      intro a _
      rw [sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [add_mul, sub_eq_add_neg, neg_mul, AddChar.map_add_eq_mul,
        AddChar.map_neg_eq_conj, mul_assoc]
    _ = ∑ a ∈ A, ∑ i ∈ I, ∑ j ∈ I, ∑ r, ZMod.stdAddChar ((a-i+j)*r) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by simp only [sum_character]

theorem fejer_vanishes {P : ℕ} [NeZero P] (A I : Finset (ZMod P))
    (hmiss : ∀ a ∈ A, ∀ i ∈ I, ∀ j ∈ I, a ≠ i-j) :
    ∑ r, charSum A r * conj (charSum I r) * charSum I r = 0 := by
  rw [fejer_triples]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  apply if_neg
  intro h
  exact hmiss a ha i hi j hj (by linear_combination h)

theorem fejer_parseval {P : ℕ} [NeZero P] (I : Finset (ZMod P)) :
    ∑ r, ‖charSum I r‖^2 = (P:ℝ)*I.card := by
  have hid := fejer_triples ({0}:Finset (ZMod P)) I
  have htest (i j : ZMod P) : (0-i+j=0) ↔ i=j := by
    constructor <;> intro h <;> linear_combination -h
  simp only [charSum, sum_singleton, zero_mul, AddChar.map_zero_eq_one, one_mul, htest,
    sum_ite_eq] at hid
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ r : ZMod P, conj (charSum I r)*charSum I r := by
      apply sum_congr rfl
      intro r _
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    _ = _ := by simpa only [charSum, sum_ite_mem, inter_self, sum_const, nsmul_eq_mul, mul_comm] using hid

theorem norm_charSum_le {P : ℕ} [NeZero P] (A : Finset (ZMod P)) (r : ZMod P) :
    ‖charSum A r‖ ≤ (A.card : ℝ) := by
  calc
    _ ≤ ∑ a ∈ A, ‖ZMod.stdAddChar (a*r)‖ := norm_sum_le _ _
    _ = _ := by simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]

end Erdos138IntervalFourier

open Finset
open scoped BigOperators

namespace Erdos138IntervalFourier

def radius {P : ℕ} (r : ZMod P) : ℕ := r.valMinAbs.natAbs

theorem cast_radius {P : ℕ} (r : ZMod P) : (radius r : ℝ) = |(r.valMinAbs : ℝ)| := by
  rw [radius, Nat.cast_natAbs, Int.cast_abs]

theorem residue_of_radius {P n : ℕ} (r : ZMod P) (hr : radius r = n) :
    r ∈ ({(n : ZMod P), -(n : ZMod P)} : Finset (ZMod P)) := by
  have hcast := r.coe_valMinAbs
  change r.valMinAbs.natAbs = n at hr
  rcases r.valMinAbs.natAbs_eq with h | h
  · have he := congrArg (fun a : ℤ => (a : ZMod P)) h
    exact mem_insert.mpr (Or.inl (by simpa only [Int.cast_natCast,hr,hcast] using he))
  · have he := congrArg (fun a : ℤ => (a : ZMod P)) h
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by
      simpa only [Int.cast_neg,Int.cast_natCast,hr,hcast] using he)))

theorem reciprocal_square_telescope (R l : ℕ) (hR : 0 < R) :
    (∑ j ∈ range l, 1/((R:ℝ)+j+1)^2) ≤ 1/(R:ℝ)-1/((R:ℝ)+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    have h : 0 < (R:ℝ)+l := by positivity
    have hs : 1/((R:ℝ)+l+1)^2 ≤ 1/((R:ℝ)+l)-1/((R:ℝ)+l+1) := by
      generalize hy : (R:ℝ)+l = y at h ⊢
      field_simp
      nlinarith only [h, sq_nonneg y]
    linarith only [ih, hs]

/-- Each positive circular radius has at most two residues. Grouping the tail by
radius and telescoping reciprocal squares yields a bound independent of the modulus. -/
theorem reciprocal_square_tail {P R : ℕ} [NeZero P] (hR : 0 < R) :
    (∑ r ∈ (univ.filter fun r : ZMod P => R < radius r), 1/(radius r : ℝ)^2) ≤ 2/(R:ℝ) := by
  classical
  let S := univ.filter fun r : ZMod P => R < radius r
  let key (r : ZMod P) := radius r - (R+1)
  have hmap : ∀ r ∈ S, key r ∈ range (P+1) := by
    intro r _
    have h : radius r ≤ P/2 := r.natAbs_valMinAbs_le
    exact mem_range.mpr (by dsimp [key]; omega)
  have hrad (j) (r) (hr : r ∈ S.filter (fun x => key x=j)) : radius r = R+j+1 := by
    rcases mem_filter.mp hr with ⟨hs,he⟩
    have h : R < radius r := (mem_filter.mp hs).2
    dsimp only [key] at he
    omega
  have htwo j : (S.filter fun x => key x=j).card ≤ 2 := by
    apply (card_le_card (t := {((R+j+1:ℕ):ZMod P), -((R+j+1:ℕ):ZMod P)}) _).trans card_le_two
    exact fun r hr => residue_of_radius r (hrad j r hr)
  calc
    _ = ∑ j ∈ range (P+1), ∑ r ∈ S.filter (fun x => key x=j), 1/(radius r : ℝ)^2 :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ j ∈ range (P+1), 2*(1/((R:ℝ)+j+1)^2) := by
      apply sum_le_sum
      intro j _
      calc
        _ = ∑ _ ∈ S.filter (fun x => key x=j), 1/((R:ℝ)+j+1)^2 := by
          apply sum_congr rfl
          intro r hr
          rw [hrad j r hr]
          push_cast
          rfl
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast htwo j) (by positivity)
    _ = 2*(∑ j ∈ range (P+1), 1/((R:ℝ)+j+1)^2) := (mul_sum ..).symm
    _ ≤ 2/(R:ℝ) := by
      have hz : 0 ≤ 1/((R:ℝ)+((P+1:ℕ):ℝ)) := by positivity
      calc
        _ ≤ 2*(1/(R:ℝ)) := mul_le_mul_of_nonneg_left
          ((reciprocal_square_telescope R (P+1) hR).trans (sub_le_self _ hz)) zero_le_two
        _ = _ := by ring

end Erdos138IntervalFourier

namespace Erdos138IntervalFourier

open Finset
open scoped BigOperators ComplexConjugate

theorem fejer_tail {P R : ℕ} [NeZero P] (hR : 0 < R) (I : Finset (ZMod P))
    (hdecay : ∀ r ≠ 0, ‖charSum I r‖ ≤ (P:ℝ)/(2*(radius r : ℝ))) :
    (∑ r ∈ univ.filter (fun r : ZMod P => R < radius r), ‖charSum I r‖^2) ≤
      (P:ℝ)^2/(2*R) := by
  let S := univ.filter (fun r : ZMod P => R < radius r)
  calc
    _ ≤ ∑ r ∈ S, ((P:ℝ)^2/4)*(1/(radius r:ℝ)^2) := by
      apply sum_le_sum
      intro r hr
      have hrad : R < radius r := (mem_filter.mp hr).2
      have hne : r ≠ 0 := by rintro rfl; simp [radius] at hrad
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hdecay r hne)
      calc
        _ ≤ _ := hs
        _ = _ := by rw [div_pow,mul_pow]; ring
    _ = ((P:ℝ)^2/4)*∑ r ∈ S, 1/(radius r:ℝ)^2 := (mul_sum ..).symm
    _ ≤ ((P:ℝ)^2/4)*(2/(R:ℝ)) :=
      mul_le_mul_of_nonneg_left (reciprocal_square_tail hR) (by positivity)
    _ = _ := by ring

private theorem charSum_zero {P : ℕ} [NeZero P] (A : Finset (ZMod P)) :
    charSum A 0 = (A.card:ℂ) := by simp [charSum]

/-- A set missing all differences from a Fourier-localized set has a large
nonzero Fourier coefficient at a bounded circular frequency. -/
theorem low_frequency_of_missing_differences {P R : ℕ} [NeZero P] (A I : Finset (ZMod P))
    (hA : A.Nonempty) (hI : I.Nonempty) (hR : 0 < R)
    (hcut : 2*(P:ℝ)^2 ≤ (R:ℝ)*(I.card:ℝ)^2)
    (hdecay : ∀ r ≠ 0, ‖charSum I r‖ ≤ (P:ℝ)/(2*(radius r:ℝ)))
    (hmiss : ∀ a ∈ A, ∀ i ∈ I, ∀ j ∈ I, a ≠ i-j) :
    ∃ r : ZMod P, r ≠ 0 ∧ radius r ≤ R ∧
      (A.card:ℝ)*I.card/(2*P) ≤ ‖charSum A r‖ := by
  classical
  let c := (A.card:ℝ)*I.card/(2*P)
  let F (r : ZMod P) := charSum A r*conj (charSum I r)*charSum I r
  let H := univ.filter (fun r : ZMod P => R < radius r)
  have hp : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  have hi : (0:ℝ)<I.card := by exact_mod_cast card_pos.mpr hI
  have ha : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr hA
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsubset : (univ.erase (0 : ZMod P)) ⊆ univ := erase_subset _ _
  have hF : (∑ r ∈ univ.erase 0, F r) = -(F 0) :=
    (eq_neg_of_add_eq_zero_left ((sum_erase_add univ F (mem_univ 0)).trans
      (fejer_vanishes A I hmiss)))
  have hmass : (A.card:ℝ)*(I.card:ℝ)^2 ≤ ∑ r ∈ univ.erase 0, ‖charSum A r‖*‖charSum I r‖^2 := by
    have h := norm_sum_le (univ.erase 0) F
    rw [hF, norm_neg] at h
    simpa only [F, norm_mul, Complex.norm_conj, charSum_zero, Complex.norm_natCast,
      sq, mul_assoc] using h
  by_contra! hn
  have hsum : (∑ r ∈ univ.erase 0, ‖charSum A r‖*‖charSum I r‖^2) ≤
      ∑ r, (c*‖charSum I r‖^2 + (if R < radius r then (A.card:ℝ)*‖charSum I r‖^2 else 0)) := by
    apply le_trans (sum_le_sum fun r (hr : r ∈ univ.erase 0) => ?_)
      (sum_le_sum_of_subset_of_nonneg hsubset (fun r _ _ => by positivity))
    by_cases ht : R < radius r
    · rw [if_pos ht]
      exact (mul_le_mul_of_nonneg_right (norm_charSum_le A r) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [if_neg ht, add_zero]
      exact mul_le_mul_of_nonneg_right (hn r (ne_of_mem_erase hr) (le_of_not_gt ht)).le (sq_nonneg _)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum, fejer_parseval] at hsum
  have ht : (∑ r ∈ H, ‖charSum I r‖^2) ≤ (I.card:ℝ)^2/4 := by
    apply (fejer_tail hR I hdecay).trans
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*R)).mpr
    linarith only [hcut]
  have hbig := hmass.trans hsum
  have hlow : c*((P:ℝ)*I.card) = (A.card:ℝ)*(I.card:ℝ)^2/2 := by
    dsimp only [c]
    field_simp
  rw [hlow] at hbig
  have hpos : 0 < (A.card:ℝ)*(I.card:ℝ)^2 := by positivity
  linarith only [hbig, mul_le_mul_of_nonneg_left ht ha.le, hpos]

/-- Quantitative low-frequency certificate for a set avoiding the differences of
a length-`m` interval. The cutoff is any integer at least `2*(P/m)^2`. -/
theorem missing_interval_low_frequency {P R m : ℕ} [NeZero P] (A : Finset (ZMod P))
    (hA : A.Nonempty) (hm : 0 < m) (hmP : m ≤ P) (hR : 0 < R)
    (hcut : 2*(P:ℝ)^2 ≤ (R:ℝ)*(m:ℝ)^2)
    (hmiss : ∀ a ∈ A, ∀ i < m, ∀ j < m, a ≠ (i:ZMod P)-(j:ZMod P)) :
    ∃ r : ZMod P, r ≠ 0 ∧ radius r ≤ R ∧ (A.card:ℝ)*m/(2*P) ≤ ‖charSum A r‖ := by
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
  apply low_frequency_of_missing_differences A I hA (card_pos.mp (hcard ▸ hm)) hR
    (by simpa only [hcard] using hcut)
  · intro r hr
    rw [hsum, cast_radius]
    simpa only [zero_add] using (interval_character_sum r 0 m hr).trans (min_le_right _ _)
  · intro a ha i hi j hj e
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    exact hmiss a ha b (mem_range.mp hb) d (mem_range.mp hd) e

end Erdos138IntervalFourier
