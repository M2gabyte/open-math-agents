import Erdos138.ModularRefinement

/- Gowers's Lemma 5.13, including refinement of complex discrepancies. -/

namespace E138

open Finset
open scoped BigOperators Classical

/-- An indexed partition of the cyclic representatives into injective modular
progressions has an ordinary refinement with at most `3 * √(M*P)` parts.
The same refinement works for every complex function, even if it varies by parent. -/
theorem gowers_5_13 {M P : ℕ} [NeZero P] (a d : Fin M → ZMod P) (l : Fin M → ℕ)
    (hinj : ∀ i, Function.Injective (fun j : Fin (l i) => a i + (j.val : ZMod P)*d i)) :
    let Q (i : Fin M) := (range (l i)).image (fun j : ℕ => (a i + (j : ZMod P)*d i).val)
    (Set.univ : Set (Fin M)).PairwiseDisjoint Q → univ.biUnion Q = range P →
    ∃ (c : ℕ) (b e L : Fin c → ℕ) (parent : Fin c → Fin M),
      let R (t : Fin c) := (range (L t)).image (fun j => b t + j*e t)
      (c : ℝ) ≤ 3*Real.sqrt ((M : ℝ)*P) ∧
      (∀ t, b t < P ∧ 0 < e t ∧ e t ≤ P ∧ 0 < L t ∧ L t ≤ P ∧ R t ⊆ Q (parent t)) ∧
      (Set.univ : Set (Fin c)).PairwiseDisjoint R ∧ univ.biUnion R = range P ∧
      ∀ g : Fin M → ℕ → ℂ, (∑ i, ‖∑ x ∈ Q i, g i x‖) ≤
        ∑ t, ‖∑ x ∈ R t, g (parent t) x‖ := by
  classical
  intro Q hdis hcover
  choose c e b L h using fun i => gowers_5_12 (a i) (d i) (hinj i)
  let R (i) (t : Fin (c i)) := (range (L i t)).image (fun j => b i t + j*e i)
  have hcov (i) : univ.biUnion (R i) = Q i := (h i).2.2.2.2.2
  have hd (i) : (Set.univ : Set (Fin (c i))).PairwiseDisjoint (R i) := (h i).2.2.2.2.1
  have hsub (i) (t) : R i t ⊆ Q i := hcov i ▸ subset_biUnion_of_mem (R i) (mem_univ t)
  have hlen : ∑ i, l i = P := by
    have hl (i) : (Q i).card = l i := by
      apply (card_image_of_injOn ?_).trans (card_range _)
      intro x hx y hy hxy
      have hix : (⟨x, mem_range.mp hx⟩ : Fin (l i)) = ⟨y, mem_range.mp hy⟩ :=
        hinj i (ZMod.val_injective P hxy)
      exact congrArg Fin.val hix
    rw [← card_range P, ← hcover, card_biUnion (by simpa only [coe_univ] using hdis)]
    exact sum_congr rfl fun i _ => (hl i).symm
  have hsqrt : (∑ i, Real.sqrt (l i : ℝ)) ≤ Real.sqrt ((M : ℝ)*P) := by
    have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin M))
      (fun _ => (1:ℝ)) (fun i => Real.sqrt (l i : ℝ))
    have hl : ∑ i, (l i : ℝ) = P := by exact_mod_cast hlen
    apply Real.le_sqrt_of_sq_le
    simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_one, Real.sq_sqrt (Nat.cast_nonneg _), hl] using hs
  let I := (i : Fin M) × Fin (c i)
  let E := (Fintype.equivFin I).symm
  have hflat : (Set.univ : Set I).PairwiseDisjoint (fun t => R t.1 t.2) := by
    rintro ⟨i,t⟩ _ ⟨j,u⟩ _ hne
    by_cases hij : i = j
    · subst j
      exact hd i (Set.mem_univ _) (Set.mem_univ _) (fun heq => hne (by cases heq; rfl))
    · exact (hdis (Set.mem_univ _) (Set.mem_univ _) hij).mono (hsub i t) (hsub j u)
  refine ⟨Fintype.card I, fun t => b (E t).1 (E t).2, fun t => e (E t).1,
    fun t => L (E t).1 (E t).2, fun t => (E t).1, ?_, ?_, ?_, ?_, ?_⟩
  · change (Fintype.card ((i : Fin M) × Fin (c i)) : ℝ) ≤ _
    simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
    calc
      _ ≤ ∑ i, 3*Real.sqrt (l i : ℝ) := sum_le_sum fun i _ => (h i).1
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  · intro t
    have hp := (h (E t).1).2.2.2.1 (E t).2
    exact ⟨hp.1, (h _).2.1, (h _).2.2.1, hp.2.1, hp.2.2, hsub _ _⟩
  · intro t _ u _ htu
    exact hflat (Set.mem_univ (E t)) (Set.mem_univ (E u)) (fun heq => htu (E.injective heq))
  · refine Eq.trans ?_ hcover
    ext x
    constructor
    · intro hx
      obtain ⟨t, _, ht⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨(E t).1, mem_univ _, hsub _ _ ht⟩
    · intro hx
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
      rw [← hcov] at hi
      obtain ⟨t, _, ht⟩ := mem_biUnion.mp hi
      obtain ⟨u, hu⟩ := E.surjective (⟨i,t⟩ : I)
      refine mem_biUnion.mpr ⟨u, mem_univ _, ?_⟩
      change x ∈ R (E u).1 (E u).2
      rw [hu]
      exact ht
  · intro g
    let F (t : I) := ‖∑ x ∈ R t.1 t.2, g t.1 x‖
    change _ ≤ ∑ t, F (E t)
    rw [E.sum_comp, Fintype.sum_sigma]
    apply sum_le_sum
    intro i _
    rw [← hcov, sum_biUnion (by simpa only [coe_univ] using hd i)]
    exact norm_sum_le _ _

/-- Cyclic-input form of Lemma 5.13. The parent cells partition `ZMod P` and
the refined cells partition its ordinary representatives in `range P`. -/
theorem gowers_5_13_zmod {M P : ℕ} [NeZero P] (a d : Fin M → ZMod P) (l : Fin M → ℕ)
    (hinj : ∀ i, Function.Injective (fun j : Fin (l i) => a i+(j.val : ZMod P)*d i)) :
    let Q (i : Fin M) := (range (l i)).image (fun j : ℕ => a i+(j : ZMod P)*d i)
    (Set.univ : Set (Fin M)).PairwiseDisjoint Q → univ.biUnion Q = univ →
    ∃ (c : ℕ) (b e L : Fin c → ℕ) (parent : Fin c → Fin M),
      let R (t : Fin c) := (range (L t)).image (fun j => b t+j*e t)
      0 < c ∧ (c : ℝ) ≤ 3*Real.sqrt ((M : ℝ)*P) ∧
      (∀ t, b t < P ∧ 0 < e t ∧ e t ≤ P ∧ 0 < L t ∧ L t ≤ P ∧
        ∀ x ∈ R t, (x : ZMod P) ∈ Q (parent t)) ∧
      (Set.univ : Set (Fin c)).PairwiseDisjoint R ∧ univ.biUnion R = range P ∧
      ∀ g : ZMod P → ℂ, (∑ i, ‖∑ z ∈ Q i, g z‖) ≤ ∑ t, ‖∑ x ∈ R t, g (x : ZMod P)‖ := by
  classical
  intro Q hd hc
  let S (i : Fin M) := (range (l i)).image (fun j : ℕ => (a i+(j : ZMod P)*d i).val)
  have hs (i) : S i = (Q i).image ZMod.val := by simp only [Q, S, image_image, Function.comp_def]
  have hdS : (Set.univ : Set (Fin M)).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => ?_
    rw [hs] at hi hj
    obtain ⟨u,hu,he⟩ := mem_image.mp hi
    obtain ⟨v,hv,hf⟩ := mem_image.mp hj
    have huv := ZMod.val_injective P (he.trans hf.symm)
    exact disjoint_left.mp (hd (Set.mem_univ _) (Set.mem_univ _) hij) hu (huv ▸ hv)
  have hcS : univ.biUnion S = range P := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      rw [hs] at hi
      obtain ⟨z,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr z.val_lt
    · intro hx
      have hz : (x : ZMod P) ∈ univ.biUnion Q := hc ▸ mem_univ _
      obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hz
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rw [hs]
      exact mem_image.mpr ⟨_,hh,ZMod.val_natCast_of_lt (mem_range.mp hx)⟩
  obtain ⟨c,b,e,L,parent,hsize,hbounds,hdis,hcov,hg⟩ := gowers_5_13 a d l hinj hdS hcS
  let R (t : Fin c) := (range (L t)).image (fun j => b t+j*e t)
  have hpos : 0 < c := by
    have hh : 0 ∈ univ.biUnion R := hcov ▸ mem_range.mpr (NeZero.pos P)
    obtain ⟨t,_,_⟩ := mem_biUnion.mp hh
    exact Nat.zero_lt_of_lt t.isLt
  refine ⟨c,b,e,L,parent,hpos,hsize,?_,hdis,hcov,?_⟩
  · intro t
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hbounds t
    refine ⟨h1,h2,h3,h4,h5,?_⟩
    intro x hx
    have hh : x ∈ S (parent t) := h6 hx
    rw [hs] at hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    simpa only [ZMod.natCast_zmod_val] using hu
  · intro g
    have hsum (i) : (∑ x ∈ S i, g (x : ZMod P)) = ∑ z ∈ Q i, g z := by
      rw [hs, sum_image (fun _ _ _ _ h => ZMod.val_injective P h)]
      simp only [ZMod.natCast_zmod_val]
    have h := hg (fun _ x => g (x : ZMod P))
    change (∑ i, ‖∑ x ∈ S i, g (x : ZMod P)‖) ≤ _ at h
    simpa only [hsum] using h

end E138
