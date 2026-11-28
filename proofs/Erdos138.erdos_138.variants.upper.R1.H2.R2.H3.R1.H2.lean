import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1
import Mathlib

/-! Bernoulli completion of a large cube with simultaneous progression discrepancy bounds. -/

noncomputable section

/- Hoeffding bounds for the random completion in Erdős 138 H2. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal


namespace E138.Concentration

variable {ι κ Ω : Type*}

/-- Failure of the prescribed discrepancy bound on one finite set of coordinates. -/
def badEvent (P : ℕ) (X : ι → Ω → ℝ) (p : ι → ℝ) (R : Finset ι) : Set Ω :=
  {ω | 2 * Real.sqrt ((R.card : ℝ) * Real.log P) < |∑ i ∈ R, (X i ω - p i)|}

section ProbabilitySpace

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem completion_abs_tail {S : Ω → ℝ} {c : ℝ≥0} (hS : HasSubgaussianMGF S c μ)
    {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | z < |S ω|} ≤ 2 * Real.exp (-z ^ 2 / (2 * c)) := by
  have hsub : {ω | z < |S ω|} ⊆ {ω | z ≤ S ω} ∪ {ω | z ≤ -S ω} := by
    intro ω hω
    change z < |S ω| at hω
    by_cases h : 0 ≤ S ω
    · rw [abs_of_nonneg h] at hω
      exact Or.inl hω.le
    · rw [abs_of_neg (lt_of_not_ge h)] at hω
      exact Or.inr hω.le
  calc
    _ ≤ μ.real ({ω | z ≤ S ω} ∪ {ω | z ≤ -S ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | z ≤ S ω} + μ.real {ω | z ≤ -S ω} := measureReal_union_le _ _
    _ ≤ _ := by
      simpa only [Pi.neg_apply, two_mul] using add_le_add (hS.measure_ge_le hz) (hS.neg.measure_ge_le hz)

private theorem completion_exp_at_threshold {n P : ℕ} (hn : 0 < n) (hP : 0 < P) :
    Real.exp (-(2 * Real.sqrt ((n : ℝ) * Real.log P)) ^ 2 / (2 * ((n : ℝ) / 4))) =
      ((P : ℝ) ^ 8)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  have hlog : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hP : (1 : ℝ) ≤ P)
  calc
    _ = Real.exp (-((8 : ℕ) * Real.log (P : ℝ))) := by
      congr 1
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hlog)]
      field_simp
      ring
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hP']

/-- Two-sided Hoeffding bound for independent real coordinates in `[0,1]`, centered
by their individual expectations. The strict failure event also handles the empty set. -/
theorem single_bound (X : ι → Ω → ℝ) (hind : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {P : ℕ} (hP : 0 < P) (R : Finset ι) :
    μ.real (badEvent P X (fun i => ∫ ω, X i ω ∂μ) R) ≤ 2 / (P : ℝ) ^ 8 := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp [badEvent]
    positivity
  let Y (i : ι) (ω : Ω) := X i ω - ∫ w, X i w ∂μ
  let c : ℝ≥0 := (1 / 2) ^ 2
  have hi : iIndepFun Y μ :=
    hind.comp (fun i x => x - ∫ w, X i w ∂μ) (fun _ => measurable_id.sub_const _)
  have hcoord (i : ι) : HasSubgaussianMGF (Y i) c μ := by
    simpa only [Y, c, sub_zero, nnnorm_one] using hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := R) (c := fun _ => c) hi
    (fun i _ => hcoord i)
  have hvar : ((∑ _i ∈ R, c : ℝ≥0) : ℝ) = (R.card : ℝ) / 4 := by
    norm_num [c, nsmul_eq_mul]
    ring
  have htail := completion_abs_tail hsum (z := 2 * Real.sqrt ((R.card : ℝ) * Real.log P))
    (by positivity)
  rw [hvar, completion_exp_at_threshold (card_pos.mpr hR) hP] at htail
  exact htail

/-- Uniform discrepancy over a family of at most `P³` finite coordinate sets. The sets
may overlap and the parametrization may repeat a set. -/
theorem family_bound (X : ι → Ω → ℝ) (hind : iIndepFun X μ)
    (hm : ∀ i, AEMeasurable (X i) μ) (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1)
    {P : ℕ} (hP : 0 < P) (s : Finset κ) (R : κ → Finset ι) (hs : s.card ≤ P ^ 3) :
    μ.real (⋃ j ∈ s, badEvent P X (fun i => ∫ ω, X i ω ∂μ) (R j)) ≤ 2 / (P : ℝ) ^ 5 := by
  let E (j : κ) := badEvent P X (fun i => ∫ ω, X i ω ∂μ) (R j)
  calc
    _ ≤ ∑ j ∈ s, μ.real (E j) := measureReal_biUnion_finset_le s E
    _ ≤ ∑ _j ∈ s, 2 / (P : ℝ) ^ 8 :=
      sum_le_sum fun j _ => single_bound X hind hm hb hP (R j)
    _ = (s.card : ℝ) * (2 / (P : ℝ) ^ 8) := by simp
    _ ≤ (P : ℝ) ^ 3 * (2 / (P : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = _ := by
      have hP' : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
      field_simp

end ProbabilitySpace

section Bernoulli

variable [Fintype ι]

/-- Product law on bit strings. The probability of a true bit at `i` is `p i`. -/
abbrev bernoulliProduct (p : ι → unitInterval) : Measure (ι → Bool) :=
  Measure.pi fun i => bernoulliMeasure true false (p i)

def bitCoord (i : ι) (ω : ι → Bool) : ℝ := if ω i then 1 else 0

/-- The bit coordinates are independent, a.e. measurable, and a.e. bounded in the product law,
and each coordinate has expectation equal to its specified bias. -/
theorem completion_bernoulli_coordinates (p : ι → unitInterval) :
    iIndepFun bitCoord (bernoulliProduct p) ∧
    (∀ i, AEMeasurable (bitCoord i) (bernoulliProduct p)) ∧
    (∀ i, ∀ᵐ ω ∂bernoulliProduct p, bitCoord i ω ∈ Set.Icc 0 1) ∧
    (fun i => ∫ ω, bitCoord i ω ∂bernoulliProduct p) = fun i => (p i : ℝ) := by
  let value (b : Bool) : ℝ := if b then 1 else 0
  have hm : Measurable value := measurable_of_finite _
  refine ⟨iIndepFun_pi (X := fun _ => value) (fun _ => hm.aemeasurable),
    fun i => (hm.comp (measurable_pi_apply i)).aemeasurable, ?_, ?_⟩
  · intro i
    exact Filter.Eventually.of_forall fun ω => by cases h : ω i <;> simp [bitCoord, h]
  · funext i
    change (∫ ω : ι → Bool, value (ω i) ∂bernoulliProduct p) = _
    rw [integral_comp_eval hm.aestronglyMeasurable, integral_bernoulliMeasure]
    simp [value]

/-- Single-set bound for a finite product of Bernoulli coordinates with specified biases. -/
theorem bernoulli_single_bound (p : ι → unitInterval) {P : ℕ} (hP : 0 < P) (R : Finset ι) :
    (bernoulliProduct p).real (badEvent P bitCoord (fun i => (p i : ℝ)) R) ≤ 2 / (P : ℝ) ^ 8 := by
  obtain ⟨hind, hm, hb, hmean⟩ := completion_bernoulli_coordinates p
  rw [← hmean]
  exact single_bound _ hind hm hb hP R

/-- Random-completion bound for all progressions in a supplied family of size at most `P³`.
Biases may be zero or one on the prescribed coordinates. -/
theorem bernoulli_family_bound (p : ι → unitInterval) {P : ℕ} (hP : 0 < P)
    (s : Finset κ) (R : κ → Finset ι) (hs : s.card ≤ P ^ 3) :
    (bernoulliProduct p).real (⋃ j ∈ s, badEvent P bitCoord (fun i => (p i : ℝ)) (R j)) ≤
      2 / (P : ℝ) ^ 5 := by
  obtain ⟨hind, hm, hb, hmean⟩ := completion_bernoulli_coordinates p
  rw [← hmean]
  exact family_bound _ hind hm hb hP s R hs

end Bernoulli
end E138.Concentration

/- Simultaneous concentration on the ordinary progressions in `[0,P)`, including
the full interval, for a Bernoulli completion on `ZMod P`. -/

open Finset MeasureTheory E138.Concentration
open scoped BigOperators


namespace E138.CompletionAP

abbrev Index (P : ℕ) := Fin P × Fin P × Fin P

def ordinaryAP (a d L : ℕ) : Finset ℕ :=
  (range L).image fun j => a + j * d

/-- Intersect with the ambient interval before embedding into the cyclic group. -/
def residueAP (P a d L : ℕ) : Finset (ZMod P) :=
  (ordinaryAP a d L ∩ range P).image (fun n : ℕ => (n : ZMod P))

/-- The second and third coordinates encode step minus one and length minus one. -/
def cell {P : ℕ} (i : Index P) : Finset (ZMod P) :=
  residueAP P i.1.val (i.2.1.val + 1) (i.2.2.val + 1)

theorem card_indices (P : ℕ) : (univ : Finset (Index P)).card = P ^ 3 := by
  simp [Index, pow_succ, Nat.mul_assoc]

def encode {P : ℕ} (a d L : ℕ) (ha : a < P) (hd : 0 < d) (hdP : d ≤ P)
    (hL : 0 < L) (hLP : L ≤ P) : Index P :=
  (⟨a, ha⟩, ⟨d - 1, by omega⟩, ⟨L - 1, by omega⟩)

theorem cell_encode {P a d L : ℕ} (ha : a < P) (hd : 0 < d) (hdP : d ≤ P)
    (hL : 0 < L) (hLP : L ≤ P) :
    cell (encode a d L ha hd hdP hL hLP) = residueAP P a d L := by
  simp only [encode, cell, Nat.sub_add_cancel hd, Nat.sub_add_cancel hL]

private theorem completionAP_affine_injective (a : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun j : ℕ => a + j * d) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)

theorem card_ordinaryAP (a L : ℕ) {d : ℕ} (hd : 0 < d) :
    (ordinaryAP a d L).card = L := by
  rw [ordinaryAP, card_image_of_injective _ (completionAP_affine_injective a hd), card_range]

private theorem completionAP_cast_injOn {P : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ range P) :
    Set.InjOn (fun n : ℕ => (n : ZMod P)) (Q : Set ℕ) := by
  intro n hn m hm h
  simpa only [ZMod.val_natCast_of_lt (mem_range.mp (hQ hn)),
    ZMod.val_natCast_of_lt (mem_range.mp (hQ hm))] using congrArg ZMod.val h

theorem card_residueAP {P a d L : ℕ} (hd : 0 < d) (hfit : ordinaryAP a d L ⊆ range P) :
    (residueAP P a d L).card = L := by
  rw [residueAP, inter_eq_left.mpr hfit, card_image_iff.mpr (completionAP_cast_injOn hfit),
    card_ordinaryAP a L hd]

theorem sum_residueAP {P a d L : ℕ} (hfit : ordinaryAP a d L ⊆ range P) (v : ZMod P → ℝ) :
    (∑ x ∈ residueAP P a d L, v x) = ∑ n ∈ ordinaryAP a d L, v (n : ZMod P) := by
  rw [residueAP, inter_eq_left.mpr hfit, sum_image (completionAP_cast_injOn hfit)]

/-- Every ordinary nonempty nonwrapping AP occurs. A singleton can use step one,
even if its original presentation gives it a step greater than `P`. -/
theorem exists_index {P a d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hfit : ordinaryAP a d L ⊆ range P) : ∃ i : Index P, cell i = residueAP P a d L := by
  have ha : a < P := mem_range.mp (hfit (mem_image.mpr ⟨0, mem_range.mpr hL, by simp⟩))
  have hLP : L ≤ P := by simpa only [card_ordinaryAP a L hd, card_range] using card_le_card hfit
  by_cases h : L = 1
  · subst L
    refine ⟨encode a 1 1 ha (by decide) hLP (by decide) hLP, (cell_encode ..).trans ?_⟩
    simp [residueAP, ordinaryAP]
  · have hsecond : a + d < P :=
      mem_range.mp (hfit (mem_image.mpr ⟨1, mem_range.mpr (by omega : 1 < L), by simp⟩))
    exact ⟨encode a d L ha hd (by omega) hL hLP, cell_encode ..⟩

variable {P : ℕ}

/-- The index of the progression starting at zero, with step one and length `P`. -/
def wholeIndex (P : ℕ) [NeZero P] : Index P :=
  encode 0 1 P (NeZero.pos P) (by decide) (NeZero.pos P) (NeZero.pos P) le_rfl

theorem cell_wholeIndex (P : ℕ) [NeZero P] : cell (wholeIndex P) = univ := by
  rw [wholeIndex, cell_encode]
  apply eq_univ_of_forall
  intro x
  have hx : x.val ∈ range P := mem_range.mpr x.val_lt
  exact mem_image.mpr ⟨x.val, mem_inter.mpr ⟨mem_image.mpr ⟨x.val, hx, by simp⟩, hx⟩,
    ZMod.natCast_zmod_val x⟩

def badUnion (p : ZMod P → unitInterval) : Set (ZMod P → Bool) :=
  ⋃ i : Index P, badEvent P bitCoord (fun x => (p x : ℝ)) (cell i)

/-- The failure probability for the entire indexed family is at most `2 / P^5`. -/
theorem measure_badUnion [NeZero P] (p : ZMod P → unitInterval) :
    (bernoulliProduct p).real (badUnion p) ≤ 2 / (P : ℝ) ^ 5 := by
  simpa [badUnion] using
    bernoulli_family_bound p (NeZero.pos P) (univ : Finset (Index P)) cell (card_indices P).le

theorem cell_bound_of_mem_compl (p : ZMod P → unitInterval) {ω : ZMod P → Bool}
    (hω : ω ∈ (badUnion p)ᶜ) (i : Index P) :
    |∑ x ∈ cell i, (bitCoord x ω - (p x : ℝ))| ≤
      2 * Real.sqrt (((cell i).card : ℝ) * Real.log P) := by
  apply le_of_not_gt
  intro h
  exact hω (Set.mem_iUnion.mpr ⟨i, h⟩)

theorem residue_bound_of_mem_compl (p : ZMod P → unitInterval) {ω : ZMod P → Bool}
    (hω : ω ∈ (badUnion p)ᶜ) {a d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hfit : ordinaryAP a d L ⊆ range P) :
    |∑ x ∈ residueAP P a d L, (bitCoord x ω - (p x : ℝ))| ≤
      2 * Real.sqrt ((L : ℝ) * Real.log P) := by
  obtain ⟨i, hi⟩ := exists_index hd hL hfit
  simpa only [hi, card_residueAP hd hfit] using cell_bound_of_mem_compl p hω i

/-- The discrepancy bound on the ordinary progression as a finset of natural numbers. -/
theorem ordinary_bound_of_mem_compl (p : ZMod P → unitInterval) {ω : ZMod P → Bool}
    (hω : ω ∈ (badUnion p)ᶜ) {a d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hfit : ordinaryAP a d L ⊆ range P) :
    |∑ n ∈ ordinaryAP a d L, (bitCoord (n : ZMod P) ω - (p (n : ZMod P) : ℝ))| ≤
      2 * Real.sqrt ((L : ℝ) * Real.log P) := by
  have h := residue_bound_of_mem_compl p hω hd hL hfit
  rwa [sum_residueAP hfit (fun x => bitCoord x ω - (p x : ℝ))] at h

/-- Parameter-sum form with a single endpoint check for absence of wraparound. -/
theorem parameter_bound_of_mem_compl (p : ZMod P → unitInterval) {ω : ZMod P → Bool}
    (hω : ω ∈ (badUnion p)ᶜ) {a d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    (hend : a + (L - 1) * d < P) :
    |∑ j ∈ range L, (bitCoord ((a + j * d : ℕ) : ZMod P) ω -
      (p ((a + j * d : ℕ) : ZMod P) : ℝ))| ≤
      2 * Real.sqrt ((L : ℝ) * Real.log P) := by
  have hfit : ordinaryAP a d L ⊆ range P := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hj' := mem_range.mp hj
    exact mem_range.mpr ((Nat.add_le_add_left
      (Nat.mul_le_mul_right d (by omega : j ≤ L - 1)) a).trans_lt hend)
  simpa only [ordinaryAP, sum_image (completionAP_affine_injective a hd).injOn] using
    ordinary_bound_of_mem_compl p hω hd hL hfit

/-- The same good outcome controls the sum on the full cyclic group. -/
theorem whole_bound_of_mem_compl [NeZero P] (p : ZMod P → unitInterval) {ω : ZMod P → Bool}
    (hω : ω ∈ (badUnion p)ᶜ) :
    |∑ x : ZMod P, (bitCoord x ω - (p x : ℝ))| ≤ 2 * Real.sqrt ((P : ℝ) * Real.log P) := by
  simpa only [cell_wholeIndex, card_univ, ZMod.card] using cell_bound_of_mem_compl p hω (wholeIndex P)

end E138.CompletionAP

/-
# Collision probabilities for Boolean cubes in a finite cyclic group

A difference of two distinct Boolean vertex offsets has a coefficient equal to
one or negative one. Its kernel has index `P` for every positive modulus.
Counting unordered vertex pairs then controls the error of an independent
random completion in the normalized real cube average.
-/

namespace E138

open Finset
open scoped Classical BigOperators

/-- The exact cardinality identity for collisions between two distinct vertices. -/
theorem cube_pair_collision_card {s P : ℕ} [NeZero P] {v w : Fin s → Bool} (hvw : v ≠ w) :
    (univ.filter fun h : Fin s → ZMod P =>
      (∑ i, if v i then h i else 0) = ∑ i, if w i then h i else 0).card * P = P ^ s := by
  classical
  let offset (b : Fin s → Bool) : (Fin s → ZMod P) →+ ZMod P :=
    { toFun := fun h => ∑ i, if b i then h i else 0
      map_zero' := by simp
      map_add' := by
        intro h g
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by cases b i <;> simp }
  let difference := offset v - offset w
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := by
    by_contra! he
    exact hvw (funext he)
  have hsingle (b : Fin s → Bool) (a : ZMod P) :
      offset b (Pi.single i a) = if b i then a else 0 := by
    change (∑ j, if b j then Pi.single i a j else 0) = _
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hsurj : Function.Surjective difference := by
    intro a
    cases hv : v i <;> cases hw : w i
    · exact (hi (hv.trans hw.symm)).elim
    · refine ⟨Pi.single i (-a), ?_⟩
      simp [difference, hsingle, hv, hw]
    · refine ⟨Pi.single i a, ?_⟩
      simp [difference, hsingle, hv, hw]
    · exact (hi (hv.trans hw.symm)).elim
  have hkernel : Nat.card difference.ker =
      (univ.filter fun h => offset v h = offset w h).card := by
    let S := univ.filter fun h => offset v h = offset w h
    have e : difference.ker ≃ ↥S := Equiv.subtypeEquivRight fun h => by
      change difference h = 0 ↔ h ∈ S
      simp [difference, S, sub_eq_zero]
    exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))
  have hindex := difference.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    AddSubgroup.card_top, hkernel] at hindex
  change (univ.filter fun h => offset v h = offset w h).card * P = P ^ s
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    using hindex

/-- A uniform direction tuple identifies any specified pair of distinct vertices
with probability exactly `1 / P`. -/
theorem cube_pair_collision_fraction {s P : ℕ} [NeZero P] {v w : Fin s → Bool} (hvw : v ≠ w) :
    ((univ.filter fun h : Fin s → ZMod P =>
      (∑ i, if v i then h i else 0) = ∑ i, if w i then h i else 0).card : ℝ) /
        (P : ℝ) ^ s = 1 / P := by
  have hc := cube_pair_collision_card (P := P) hvw
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  apply (div_eq_div_iff (pow_ne_zero _ hP) hP).mpr
  rw [one_mul]
  exact_mod_cast hc

/-- Union bound over the two-element subsets of the vertex set. A direction with
several collisions may be counted more than once on the right. -/
theorem cube_collision_card_le (s P : ℕ) [NeZero P] :
    (univ.filter fun h : Fin s → ZMod P =>
      ¬ Function.Injective (fun v : Fin s → Bool => ∑ i, if v i then h i else 0)).card * P ≤
      (2 ^ s).choose 2 * P ^ s := by
  classical
  let offset (h : Fin s → ZMod P) (v : Fin s → Bool) := ∑ i, if v i then h i else 0
  let pairs := (univ : Finset (Fin s → Bool)).powersetCard 2
  let collisions (p : Finset (Fin s → Bool)) :=
    univ.filter fun h : Fin s → ZMod P => ¬ Set.InjOn (offset h) (p : Set (Fin s → Bool))
  have hcover : (univ.filter fun h => ¬ Function.Injective (offset h)) ⊆
      pairs.biUnion collisions := by
    intro h hh
    obtain ⟨v, w, heq, hne⟩ := Function.not_injective_iff.mp (mem_filter.mp hh).2
    refine mem_biUnion.mpr ⟨{v, w}, mem_powersetCard_univ.mpr (by simp [hne]),
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro hinj
    exact hne (hinj (by simp) (by simp) heq)
  have hcount (p) (hp : p ∈ pairs) : (collisions p).card * P = P ^ s := by
    obtain ⟨v, w, hvw, rfl⟩ := card_eq_two.mp (mem_powersetCard_univ.mp hp)
    have hc : collisions {v, w} = univ.filter fun h => offset h v = offset h w := by
      ext h
      simp [collisions, Set.injOn_pair, hvw]
    rw [hc]
    exact cube_pair_collision_card hvw
  calc
    _ ≤ (∑ p ∈ pairs, (collisions p).card) * P :=
      Nat.mul_le_mul_right P ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ _p ∈ pairs, P ^ s := by
      rw [sum_mul]
      exact sum_congr rfl hcount
    _ = _ := by simp [pairs]

/-- Any two cube statistics that agree on collision-free directions and differ by
at most two everywhere have full averages within `2 * choose (2^s) 2 / P`. -/
theorem cube_average_error_of_agreement (s P : ℕ) [NeZero P]
    (U V : ZMod P → (Fin s → ZMod P) → ℝ)
    (hgood : ∀ x h, Function.Injective (fun v : Fin s → Bool => ∑ i, if v i then h i else 0) →
      U x h = V x h)
    (hbound : ∀ x h, |U x h - V x h| ≤ 2) :
    |(𝔼 x, 𝔼 h, U x h) - (𝔼 x, 𝔼 h, V x h)| ≤ 2 * (((2 ^ s).choose 2 : ℕ) : ℝ) / P := by
  classical
  let bad := univ.filter fun h : Fin s → ZMod P =>
    ¬ Function.Injective (fun v : Fin s → Bool => ∑ i, if v i then h i else 0)
  have hcount : (bad.card : ℝ) * P ≤ (((2 ^ s).choose 2 : ℕ) : ℝ) * (P : ℝ) ^ s := by
    exact_mod_cast cube_collision_card_le s P
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hbudget : (𝔼 h : Fin s → ZMod P, if h ∈ bad then (2 : ℝ) else 0) ≤
      2 * (((2 ^ s).choose 2 : ℕ) : ℝ) / P := by
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter]
    simp only [filter_mem_eq_of_subset (subset_univ bad), sum_const, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
    apply (div_le_div_iff₀ (pow_pos hP s) hP).mpr
    linarith only [hcount]
  simp_rw [← expect_sub_distrib]
  calc
    _ ≤ 𝔼 x, |𝔼 h, (U x h - V x h)| := abs_expect_le _ _
    _ ≤ 𝔼 _x : ZMod P, 𝔼 h : Fin s → ZMod P, if h ∈ bad then (2 : ℝ) else 0 := by
      refine expect_le_expect fun x _ => (abs_expect_le _ _).trans (expect_le_expect fun h _ => ?_)
      by_cases hh : h ∈ bad
      · simpa only [if_pos hh] using hbound x h
      · have hinj : Function.Injective (fun v : Fin s → Bool => ∑ i, if v i then h i else 0) := by
          simpa [bad] using hh
        simp [hgood x h hinj, hh]
    _ ≤ _ := by simpa only [Fintype.expect_const] using hbudget

open MeasureTheory ProbabilityTheory

private lemma integral_uniform_average {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (F : ι → Ω → ℝ) (hF : ∀ i, Integrable (F i) μ) :
    (∫ a, 𝔼 i, F i a ∂μ) = 𝔼 i, ∫ a, F i a ∂μ := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => hF i)]

/-- For independent bounded real coordinates, the expected normalized cube differs
from the cube of the coordinate means by at most twice the pair collision bound.
Coordinates may be deterministic, as they are on the prescribed interval. -/
theorem expected_cube_completion_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s P : ℕ) [NeZero P]
    (X : ZMod P → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ z, AEStronglyMeasurable (X z) μ)
    (hbound : ∀ z, ∀ᵐ a ∂μ, |X z a| ≤ 1) :
    let f (z : ZMod P) := ∫ a, X z a ∂μ
    let cube (g : ZMod P → ℝ) := 𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
      ∏ v : Fin s → Bool, g (x + ∑ i, if v i then h i else 0)
    |(∫ a, cube (fun z => X z a) ∂μ) - cube f| ≤
      2 * (((2 ^ s).choose 2 : ℕ) : ℝ) / P := by
  classical
  intro f cube
  let point (x : ZMod P) (h : Fin s → ZMod P) (v : Fin s → Bool) :=
    x + ∑ i, if v i then h i else 0
  let sample (x : ZMod P) (h : Fin s → ZMod P) (a : Ω) := ∏ v, X (point x h v) a
  let baseline (x : ZMod P) (h : Fin s → ZMod P) := ∏ v, f (point x h v)
  have hall : ∀ᵐ a ∂μ, ∀ z, |X z a| ≤ 1 := ae_all_iff.mpr hbound
  have hsample (x h) : ∀ᵐ a ∂μ, ‖sample x h a‖ ≤ 1 := by
    filter_upwards [hall] with a ha
    change ‖∏ v, X (point x h v) a‖ ≤ 1
    rw [Real.norm_eq_abs, abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => ha _
  have hint (x h) : Integrable (sample x h) μ :=
    Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun _ _ => hmeas _) 1 (hsample x h)
  have hf (z) : |f z| ≤ 1 := by
    have hz : ∀ᵐ a ∂μ, ‖X z a‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hbound z
    simpa [f, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hz
  have hswap : (∫ a, cube (fun z => X z a) ∂μ) = 𝔼 x, 𝔼 h, ∫ a, sample x h a ∂μ := by
    calc
      _ = 𝔼 x, ∫ a, 𝔼 h, sample x h a ∂μ := by
        apply integral_uniform_average (fun x a => 𝔼 h, sample x h a)
        intro x
        simp_rw [Fintype.expect_eq_sum_div_card]
        exact (integrable_finsetSum _ (fun h _ => hint x h)).div_const _
      _ = _ := expect_congr rfl fun x _ => integral_uniform_average (sample x) (hint x)
  rw [hswap]
  apply cube_average_error_of_agreement s P (fun x h => ∫ a, sample x h a ∂μ) baseline
  · intro x h hinj
    have hp : Function.Injective (point x h) := fun _ _ he => hinj (add_left_cancel he)
    exact (iIndepFun.precomp hp hind).integral_fun_prod_eq_prod_integral (fun _ => hmeas _)
  · intro x h
    have hleft : |∫ a, sample x h a ∂μ| ≤ 1 := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (hsample x h)
    have hright : |baseline x h| ≤ 1 := by
      change |∏ v, f (point x h v)| ≤ 1
      rw [abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => hf _
    exact (abs_sub _ _).trans (by linarith only [hleft, hright])

end E138

open Finset
open scoped BigOperators Classical

namespace Erdos138Completion

/-- On the unit cube a product changes by at most the sum of changes of its factors. -/
private lemma product_stability {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    |(∏ i ∈ s, u i) - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i-v i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    have hprod : |∏ j ∈ s, u j| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hu j)
    have heq : u i*(∏ j ∈ s, u j) - v i*(∏ j ∈ s, v j) =
        (u i-v i)*(∏ j ∈ s, u j) + v i*((∏ j ∈ s, u j) - ∏ j ∈ s, v j) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hprod)
      ((mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans ih)

/-- Recentring a bounded function by a constant shifts its order-s cube mean by at
most `2^s * |b|`, with both endpoints bounded by one. -/
theorem center_cube {G : Type*} [Fintype G] [AddCommMonoid G] (s : ℕ) (X Y : G → ℝ) (b : ℝ)
    (hX : ∀ x, |X x| ≤ 1) (hY : ∀ x, |Y x| ≤ 1) (hshift : ∀ x, X x - Y x = b) :
    |(𝔼 x : G, 𝔼 h : Fin s → G, ∏ w : Fin s → Bool, X (x + ∑ j, if w j then h j else 0)) -
     (𝔼 x : G, 𝔼 h : Fin s → G, ∏ w : Fin s → Bool, Y (x + ∑ j, if w j then h j else 0))| ≤
        (2:ℝ)^s * |b| := by
  let U (x : G) (h : Fin s → G) (w : Fin s → Bool) := X (x + ∑ j, if w j then h j else 0)
  let V (x : G) (h : Fin s → G) (w : Fin s → Bool) := Y (x + ∑ j, if w j then h j else 0)
  have hcell (x : G) (h : Fin s → G) : |(∏ w, U x h w) - ∏ w, V x h w| ≤ (2:ℝ)^s * |b| := by
    have hz := product_stability univ (U x h) (V x h) (fun _ => hX _) (fun _ => hY _)
    simpa only [U, V, hshift, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using hz
  change |(𝔼 x, 𝔼 h, ∏ w, U x h w) - (𝔼 x, 𝔼 h, ∏ w, V x h w)| ≤ _
  rw [← expect_sub_distrib]
  apply (abs_expect_le univ _).trans
  apply expect_le univ_nonempty; intro x _
  rw [← expect_sub_distrib]
  exact (abs_expect_le univ _).trans (expect_le univ_nonempty fun h _ => hcell x h)

/-- An outcome jointly satisfies a strict payoff threshold and the discrepancy event
when its complement has small mass and the expected payoff has the stated margin. -/
theorem good_outcome {Ω : Type*} (s : Finset Ω) (w payoff : Ω → ℝ) (good : Ω → Prop)
    [DecidablePred good] {α ε : ℝ} (hα : 0 ≤ α)
    (hw : ∀ i ∈ s, 0 ≤ w i) (htotal : ∑ i ∈ s, w i = 1)
    (hcube : ∀ i ∈ s, payoff i ≤ 1)
    (hbad : ∑ i ∈ s with ¬good i, w i ≤ ε)
    (hmean : α + ε < ∑ i ∈ s, w i * payoff i) :
    ∃ i ∈ s, good i ∧ α < payoff i := by
  by_contra! hn
  have h (i : Ω) (hi : i ∈ s) : w i * payoff i ≤ w i * α + (if ¬good i then w i else 0) := by
    by_cases hg : good i
    · simpa only [not_not.mpr hg, if_false, add_zero] using mul_le_mul_of_nonneg_left (hn i hi hg) (hw i hi)
    · simp only [if_pos hg]; linarith only [mul_le_of_le_one_right (hw i hi) (hcube i hi),
        mul_nonneg (hw i hi) hα]
  have hu := sum_le_sum h
  rw [sum_add_distrib, ← sum_mul, htotal, one_mul, ← sum_filter] at hu
  linarith only [hmean, hu, hbad]

end Erdos138Completion

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace Erdos138Completion

/-- A joint lower bound for the cube and an externally specified good event for the
sample. The centering cost is incurred only on that event. -/
theorem select_sample {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s P : ℕ) [NeZero P]
    (X : ZMod P → Ω → ℝ) (Y : Ω → ZMod P → ℝ) (b : Ω → ℝ)
    (hi : iIndepFun X μ) (hm : ∀ z, AEStronglyMeasurable (X z) μ)
    (hX : ∀ z ω, |X z ω| ≤ 1) (hY : ∀ ω z, |Y ω z| ≤ 1)
    (hshift : ∀ ω z, X z ω - Y ω z = b ω)
    (bad : Set Ω) (α ε e : ℝ) (hα : 0 ≤ α) (he : 0 ≤ e)
    (hbad : μ.real bad ≤ ε) (hcenter : ∀ ω ∉ bad, |b ω| ≤ e) :
    let cube (g : ZMod P → ℝ) := 𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
      ∏ v : Fin s → Bool, g (x + ∑ i, if v i then h i else 0)
    α + (2:ℝ)^s * e + 2*((2^s).choose 2 : ℕ)/P + ε < cube (fun z => ∫ ω, X z ω ∂μ) →
    ∃ ω ∉ bad, α < cube (Y ω) := by
  intro cube hlower
  let payoff (ω : Ω) := cube (fun z => X z ω)
  let q := (2:ℝ)^s
  let loss := 2*(((2^s).choose 2 : ℕ):ℝ)/P
  have hc := E138.expected_cube_completion_error μ s P X hi hm
    (fun z => Filter.Eventually.of_forall (hX z))
  change |(∫ ω, payoff ω ∂μ) - cube (fun z => ∫ ω, X z ω ∂μ)| ≤ loss at hc
  change α + q*e + loss + ε < cube (fun z => ∫ ω, X z ω ∂μ) at hlower
  have hmean : (α+q*e) + ε < ∑ ω, μ.real {ω} * payoff ω := by
    rw [integral_fintype (μ := μ) (f := payoff) Integrable.of_finite] at hc
    simp only [smul_eq_mul] at hc
    linarith only [(abs_le.mp hc).1, hlower]
  have hbound (ω : Ω) : payoff ω ≤ 1 := by
    apply expect_le univ_nonempty; intro x _
    apply expect_le univ_nonempty; intro h _
    apply (le_abs_self _).trans
    rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hX _ _)
  have hmeasure : ∑ i ∈ univ with ¬(i ∉ bad), μ.real {i} ≤ ε := by
    rw [sum_measureReal_singleton]
    convert hbad using 2
    ext i; simp
  obtain ⟨ω,_,hw,hpay⟩ := good_outcome univ (fun i => μ.real {i}) payoff (· ∉ bad)
    (show 0 ≤ α+q*e by dsimp [q]; positivity)
    (fun _ _ => measureReal_nonneg) (by simp) (fun i _ => hbound i) hmeasure hmean
  have hc' := center_cube s (fun z => X z ω) (Y ω) (b ω) (fun z => hX z ω) (hY ω) (hshift ω)
  change |payoff ω - cube (Y ω)| ≤ q*|b ω| at hc'
  have he' := mul_le_mul_of_nonneg_left (hcenter ω hw) (show 0≤q by dsimp [q]; positivity)
  exact ⟨ω,hw,by linarith only [(abs_le.mp hc').2,hpay,he']⟩

end Erdos138Completion

/-
# Centering a selected Bernoulli bit string

The density shift is the whole-group rounding error divided by the modulus.
On a finite set of length `L`, subtracting this shift changes the signed sum by
exactly `L` times the shift.
-/

open Finset
open scoped BigOperators
open E138.Concentration (bitCoord)


namespace E138.SelectedBits

variable {ι : Type*}

/-- The subset encoded by a bit string. -/
def selectedSet [Fintype ι] (ω : ι → Bool) : Finset ι := univ.filter fun z ↦ ω z = true

theorem sum_bitCoord (s : Finset ι) (ω : ι → Bool) :
    (∑ z ∈ s, bitCoord z ω) = ((s.filter fun z ↦ ω z = true).card : ℝ) :=
  sum_boole _ _

theorem expect_bitCoord (s : Finset ι) (ω : ι → Bool) :
    (𝔼 z ∈ s, bitCoord z ω) = ((s.filter fun z ↦ ω z = true).card : ℝ) / s.card := by
  rw [expect_eq_sum_div_card, sum_bitCoord]

private theorem bitCoord_mem (ω : ι → Bool) (z : ι) : bitCoord z ω ∈ unitInterval := by
  cases h : ω z <;> simp [bitCoord, h, unitInterval]

/-- Centering a bit about any number in the unit interval gives a one-bounded value. -/
theorem abs_bitCoord_sub_le_one (ω : ι → Bool) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (z : ι) :
    |bitCoord z ω - δ| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := bitCoord_mem ω z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem expect_mem [Fintype ι] [Nonempty ι] {g : ι → ℝ} (hg : ∀ z, g z ∈ unitInterval) :
    (𝔼 z, g z) ∈ unitInterval :=
  ⟨expect_nonneg (fun z _ ↦ (hg z).1), expect_le univ_nonempty (fun z _ ↦ (hg z).2)⟩

variable {P : ℕ} [NeZero P]

def density (ω : ZMod P → Bool) : ℝ := ((selectedSet ω).card : ℝ) / P

def centered (ω : ZMod P → Bool) (z : ZMod P) : ℝ := bitCoord z ω - density ω

def centeringError (P : ℕ) : ℝ := 2 * Real.sqrt ((P : ℝ) * Real.log P) / P

theorem centered_eq_indicator (ω : ZMod P → Bool) (z : ZMod P) :
    centered ω z = (if z ∈ selectedSet ω then 1 else 0) - ((selectedSet ω).card : ℝ) / P := by
  simp [centered, density, selectedSet, bitCoord]

theorem mean_bitCoord (ω : ZMod P → Bool) : (𝔼 z, bitCoord z ω) = density ω := by
  simpa only [density, selectedSet, card_univ, ZMod.card] using expect_bitCoord univ ω

theorem mean_bitCoord_sub (ω : ZMod P → Bool) (δ : ℝ) :
    (𝔼 z, (bitCoord z ω - δ)) = density ω - δ := by
  rw [expect_sub_distrib, mean_bitCoord, Fintype.expect_const]

theorem mean_centered (ω : ZMod P → Bool) : (𝔼 z, centered ω z) = 0 :=
  (mean_bitCoord_sub ω (density ω)).trans (sub_self _)

theorem centering_shift (ω : ZMod P → Bool) (δ : ℝ) (z : ZMod P) :
    (bitCoord z ω - δ) - centered ω z = density ω - δ := by
  unfold centered
  ring

theorem density_mem_unitInterval (ω : ZMod P → Bool) : density ω ∈ unitInterval := by
  rw [← mean_bitCoord]
  exact expect_mem (bitCoord_mem ω)

theorem abs_centered_le_one (ω : ZMod P → Bool) (z : ZMod P) : |centered ω z| ≤ 1 :=
  abs_bitCoord_sub_le_one ω (density_mem_unitInterval ω).1 (density_mem_unitInterval ω).2 z

theorem unit_bounds (p : ZMod P → unitInterval) (ω : ZMod P → Bool) {δ : ℝ}
    (hmean : (𝔼 z, (p z : ℝ)) = δ) :
    (∀ z, |bitCoord z ω - δ| ≤ 1) ∧ (∀ z, |centered ω z| ≤ 1) := by
  have hδ : δ ∈ unitInterval := hmean ▸ expect_mem (fun z ↦ (p z).property)
  exact ⟨abs_bitCoord_sub_le_one ω hδ.1 hδ.2, abs_centered_le_one ω⟩

/-- The signed density shift is precisely the average rounding error. -/
theorem density_sub_eq_sum_div (p : ZMod P → unitInterval) (ω : ZMod P → Bool) {δ : ℝ}
    (hmean : (𝔼 z, (p z : ℝ)) = δ) :
    density ω - δ = (∑ z, (bitCoord z ω - (p z : ℝ))) / P := by
  rw [← mean_bitCoord, ← hmean, ← expect_sub_distrib, Fintype.expect_eq_sum_div_card, ZMod.card]

theorem density_error_le (p : ZMod P → unitInterval) (ω : ZMod P → Bool) {δ : ℝ}
    (hmean : (𝔼 z, (p z : ℝ)) = δ)
    (hwhole : |∑ z, (bitCoord z ω - (p z : ℝ))| ≤ 2 * Real.sqrt ((P : ℝ) * Real.log P)) :
    |density ω - δ| ≤ centeringError P := by
  rw [density_sub_eq_sum_div p ω hmean, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right hwhole (Nat.cast_nonneg P)

/-- The signed local error splits into the rounding sum and a constant density correction. -/
theorem sum_centered_error (p : ZMod P → unitInterval) (ω : ZMod P → Bool) (δ : ℝ) (Q : Finset ℕ) :
    (∑ n ∈ Q, (centered ω (n : ZMod P) - ((p (n : ZMod P) : ℝ) - δ))) =
      (∑ n ∈ Q, (bitCoord (n : ZMod P) ω - (p (n : ZMod P) : ℝ))) -
        (density ω - δ) * Q.card := by
  calc
    _ = ∑ n ∈ Q, ((bitCoord (n : ZMod P) ω - (p (n : ZMod P) : ℝ)) - (density ω - δ)) := by
      exact sum_congr rfl fun n _ ↦ by unfold centered; ring
    _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm (Q.card : ℝ)]

/-- This estimate applies to every finite set, in particular to each ordinary progression. -/
theorem progression_error_le (p : ZMod P → unitInterval) (ω : ZMod P → Bool) {δ : ℝ}
    (hmean : (𝔼 z, (p z : ℝ)) = δ)
    (hwhole : |∑ z, (bitCoord z ω - (p z : ℝ))| ≤ 2 * Real.sqrt ((P : ℝ) * Real.log P))
    (Q : Finset ℕ) {L : ℕ} (hcard : Q.card = L)
    (hQ : |∑ n ∈ Q, (bitCoord (n : ZMod P) ω - (p (n : ZMod P) : ℝ))| ≤
      2 * Real.sqrt ((L : ℝ) * Real.log P)) :
    |∑ n ∈ Q, (centered ω (n : ZMod P) - ((p (n : ZMod P) : ℝ) - δ))| ≤
      2 * Real.sqrt ((L : ℝ) * Real.log P) + centeringError P * L := by
  rw [sum_centered_error, hcard]
  refine (abs_sub _ _).trans (add_le_add hQ ?_)
  rw [abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right (density_error_le p ω hmean hwhole) (Nat.cast_nonneg L)

/-- A single sample outside the bad event satisfies both bounds simultaneously. -/
theorem centered_bounds_of_mem_compl (p : ZMod P → unitInterval) (ω : ZMod P → Bool) {δ : ℝ}
    (hmean : (𝔼 z, (p z : ℝ)) = δ) (hω : ω ∈ (CompletionAP.badUnion p)ᶜ) :
    |density ω - δ| ≤ centeringError P ∧
    ∀ a d L : ℕ, 0 < d → CompletionAP.ordinaryAP a d L ⊆ range P →
      |∑ n ∈ CompletionAP.ordinaryAP a d L, (centered ω (n : ZMod P) - ((p (n : ZMod P) : ℝ) - δ))| ≤
        2 * Real.sqrt ((L : ℝ) * Real.log P) + centeringError P * L := by
  have hwhole := CompletionAP.whole_bound_of_mem_compl p hω
  refine ⟨density_error_le p ω hmean hwhole, ?_⟩
  intro a d L hd hfit
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [CompletionAP.ordinaryAP]
  exact progression_error_le p ω hmean hwhole _ (CompletionAP.card_ordinaryAP a L hd)
    (CompletionAP.ordinary_bound_of_mem_compl p hω hd hL hfit)

end E138.SelectedBits

open Finset MeasureTheory ProbabilityTheory E138 E138.Concentration
open scoped BigOperators

/-- Independent Bernoulli completion preserves a large centered cube on one sample
that simultaneously controls the rounding error on every ordinary progression. -/
theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R1.H2 := by
  classical
  intro s P _ p δ α hδ₀ hδ₁ hα hp f e hlarge
  let X (z : ZMod P) (ω : ZMod P → Bool) := bitCoord z ω - δ
  obtain ⟨hind, hmeas, _, hmean⟩ := completion_bernoulli_coordinates p
  have hi : iIndepFun X (bernoulliProduct p) :=
    hind.comp (fun _ u => u - δ) (fun _ => measurable_id.sub_const δ)
  have hm (z : ZMod P) : AEStronglyMeasurable (X z) (bernoulliProduct p) :=
    ((hmeas z).sub_const δ).aestronglyMeasurable
  have hEX : (fun z => ∫ ω, X z ω ∂bernoulliProduct p) = f := by
    funext z
    change (∫ ω, (bitCoord z ω - δ) ∂bernoulliProduct p) = (p z : ℝ) - δ
    rw [integral_sub Integrable.of_finite (integrable_const δ), congrFun hmean z]
    simp
  have hcenter (ω : ZMod P → Bool) (hw : ω ∉ CompletionAP.badUnion p) :
      |SelectedBits.density ω - δ| ≤ e :=
    (SelectedBits.centered_bounds_of_mem_compl p ω hp hw).1
  have hselect := Erdos138Completion.select_sample (bernoulliProduct p) s P X
    SelectedBits.centered (fun ω => SelectedBits.density ω - δ) hi hm
    (fun z ω => SelectedBits.abs_bitCoord_sub_le_one ω hδ₀ hδ₁ z)
    SelectedBits.abs_centered_le_one (fun ω z => SelectedBits.centering_shift ω δ z)
    (CompletionAP.badUnion p) α (2 / (P : ℝ) ^ 5) e hα (by dsimp [e]; positivity)
    (CompletionAP.measure_badUnion p) hcenter
  obtain ⟨ω, hω, hcube⟩ := hselect (by rwa [hEX])
  refine ⟨SelectedBits.selectedSet ω, ?_, ?_⟩
  · simpa only [SelectedBits.centered_eq_indicator] using hcube
  · intro a d L _ hd _ _ _ Q hfit
    have hlocal := (SelectedBits.centered_bounds_of_mem_compl p ω hp hω).2 a d L hd hfit
    simpa only [Q, f, e, CompletionAP.ordinaryAP, SelectedBits.centeringError,
      SelectedBits.centered_eq_indicator] using hlocal
