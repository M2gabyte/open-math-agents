import Mathlib

/- Pull back an ordinary partition of the smaller prime group to a modular cell.
Intersection with the coordinate interval truncates each parameter range at its top. -/

namespace E138

open Finset
open scoped BigOperators Classical

/-- Restricting an increasing natural progression to the representatives below
`l` keeps precisely the initial `n` parameters. -/
private lemma modular_clip_prefix (b r L l : ℕ) (hr : 0 < r) :
    ∃ n ≤ L, (∀ j, j < n ↔ j < L ∧ b+j*r < l) ∧
      ((range L).image (fun j => b+j*r)) ∩ range l = (range n).image (fun j => b+j*r) := by
  let n := if b < l then min L ((l-1-b)/r+1) else 0
  have hp (j) : j < n ↔ j < L ∧ b+j*r < l := by
    by_cases hb : b < l
    · simp only [n, if_pos hb, lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr]
      omega
    · simp only [n, if_neg hb, Nat.not_lt_zero, false_iff]
      omega
  refine ⟨n, by dsimp [n]; split <;> simp, hp, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨ha, hl⟩ := mem_inter.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨j,mem_range.mpr ((hp j).mpr ⟨mem_range.mp hj, mem_range.mp hl⟩),rfl⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hL, hl⟩ := (hp j).mp (mem_range.mp hj)
    exact mem_inter.mpr ⟨mem_image.mpr ⟨j, mem_range.mpr hL, rfl⟩,mem_range.mpr hl⟩

/-- Pullback of an ordinary partition of `range p`. The active cells cover the
original modular progression disjointly and retain exactly the clipped lengths.
For every complex function the cell sums agree term by term with its zero-padded copy. -/
theorem modular_copy_pullback {P p l M : ℕ} [NeZero P] [NeZero p] (hlp : l ≤ p)
    (a d : ZMod P) (hinj : Function.Injective (fun j : Fin l => a+(j.val : ZMod P)*d))
    (b r L : Fin M → ℕ) (hr : ∀ i, 0 < r i) :
    let emb (j : ℕ) := a+(j : ZMod P)*d
    let R (i : Fin M) := (range (L i)).image (fun j => b i+j*r i)
    let S (i : Fin M) := (R i ∩ range l).image emb
    (Set.univ : Set (Fin M)).PairwiseDisjoint R → univ.biUnion R = range p →
    ∃ (I : Finset (Fin M)) (n : Fin M → ℕ), I.card ≤ M ∧ (∀ i, i ∈ I ↔ 0 < n i) ∧
      (∀ i, n i ≤ L i ∧ (S i).card = n i ∧
        S i = (range (n i)).image (fun j : ℕ => emb (b i) + (j : ZMod P)*((r i : ZMod P)*d)) ∧
        Function.Injective (fun j : Fin (n i) => emb (b i) + (j.val : ZMod P)*((r i : ZMod P)*d))) ∧
      (I : Set (Fin M)).PairwiseDisjoint S ∧ I.biUnion S = (range l).image emb ∧
      (∑ i ∈ I, n i) = l ∧ ∀ g : ZMod P → ℂ,
        let f (z : ZMod p) := if z.val < l then g (emb z.val) else 0
        (∀ i, (∑ x ∈ R i, f (x : ZMod p)) = ∑ z ∈ S i, g z) ∧
        (∑ i, ‖∑ x ∈ R i, f (x : ZMod p)‖) = ∑ i ∈ I, ‖∑ z ∈ S i, g z‖ := by
  classical
  intro emb R S hdis hcover
  choose n hn hparam hclip using fun i => modular_clip_prefix (b i) (r i) (L i) l (hr i)
  have hcoord : Set.InjOn emb (range l : Finset ℕ) := by
    intro i hi j hj he
    have eq : (⟨i,mem_range.mp hi⟩ : Fin l) = ⟨j,mem_range.mp hj⟩ := hinj he
    exact congrArg Fin.val eq
  have hclip' (i) : R i ∩ range l = (range (n i)).image (fun j => b i+j*r i) := hclip i
  have hinner (i) : Set.InjOn emb ((R i ∩ range l : Finset ℕ) : Set ℕ) :=
    hcoord.mono (fun _ h => (mem_inter.mp h).2)
  have haff (i) : Function.Injective (fun j : ℕ => b i+j*r i) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_right (hr i) (Nat.add_left_cancel he)
  have hcard (i) : (S i).card = n i := by
    change ((R i ∩ range l).image emb).card = _
    rw [card_image_of_injOn (hinner i), hclip', card_image_of_injective _ (haff i), card_range]
  have hemb (i j) : emb (b i+j*r i) = emb (b i) + (j : ZMod P)*((r i : ZMod P)*d) := by
    dsimp [emb]; push_cast; ring
  let I := univ.filter fun i => (S i).Nonempty
  have hI (i) : i ∈ I ↔ (S i).Nonempty := by simp only [I, mem_filter, mem_univ, true_and]
  have hd : (I : Set (Fin M)).PairwiseDisjoint S := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => ?_
    obtain ⟨x, hx, he⟩ := mem_image.mp hi
    obtain ⟨y, hy, hf⟩ := mem_image.mp hj
    have hxy := hcoord (mem_inter.mp hx).2 (mem_inter.mp hy).2 (he.trans hf.symm)
    exact disjoint_left.mp (hdis (Set.mem_univ _) (Set.mem_univ _) hij)
      (mem_inter.mp hx).1 (hxy ▸ (mem_inter.mp hy).1)
  have hc : I.biUnion S = (range l).image emb := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hz
      obtain ⟨x,hx,he⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨x,(mem_inter.mp hx).2,he⟩
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      have hp : x ∈ univ.biUnion R := hcover ▸ mem_range.mpr ((mem_range.mp hx).trans_le hlp)
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      have hs : emb x ∈ S i := mem_image.mpr ⟨x,mem_inter.mpr ⟨hi,hx⟩,rfl⟩
      exact mem_biUnion.mpr ⟨i,(hI i).mpr ⟨_,hs⟩,hs⟩
  refine ⟨I,n,by simpa only [card_univ,Fintype.card_fin] using card_le_card (subset_univ I),
    fun i => (hI i).trans (card_pos.symm.trans (by rw [hcard])), ?_,hd,hc,?_,?_⟩
  · intro i
    refine ⟨hn i,hcard i,?_,?_⟩
    · change (R i ∩ range l).image emb = _
      rw [hclip', image_image]
      exact image_congr fun j _ => hemb i j
    · intro x y h
      have h' := (hemb i x.val).trans (h.trans (hemb i y.val).symm)
      apply Fin.ext
      apply haff i
      exact hcoord (mem_range.mpr ((hparam i _).mp x.isLt).2)
        (mem_range.mpr ((hparam i _).mp y.isLt).2) h'
  · calc
      _ = ∑ i ∈ I, (S i).card := sum_congr rfl fun i _ => (hcard i).symm
      _ = _ := by rw [← card_biUnion hd, hc, card_image_of_injOn hcoord, card_range]
  · intro g f
    have heq (i) : (∑ x ∈ R i, f (x : ZMod p)) = ∑ z ∈ S i, g z := by
      have hb : R i ⊆ range p := hcover ▸ subset_biUnion_of_mem R (mem_univ i)
      change _ = ∑ z ∈ (R i ∩ range l).image emb, g z
      rw [sum_image (hinner i)]
      calc
        _ = ∑ x ∈ R i, (if x < l then g (emb x) else 0) := by
          exact sum_congr rfl fun x hx => by simp only [f, ZMod.val_natCast_of_lt (mem_range.mp (hb hx))]
        _ = _ := by
          rw [← sum_filter]
          apply sum_congr _ (fun _ _ => rfl)
          ext x
          simp only [mem_filter, mem_inter, mem_range]
    refine ⟨heq, ?_⟩
    simp_rw [heq]
    symm
    apply sum_subset (subset_univ I)
    intro i _ hi
    have hempty : S i = ∅ := not_nonempty_iff_eq_empty.mp (fun hh => hi ((hI i).mpr hh))
    simp [hempty]

/-- Remove the empty clipped cells and reindex the pullback by `Fin c`. The map
to the original ordinary-cell indices is injective. -/
theorem modular_copy_pullback_indexed {P p l M : ℕ} [NeZero P] [NeZero p] (hlp : l ≤ p)
    (a d : ZMod P) (hinj : Function.Injective (fun j : Fin l => a+(j.val : ZMod P)*d))
    (b r L : Fin M → ℕ) (hr : ∀ i, 0 < r i) :
    let emb (j : ℕ) := a+(j : ZMod P)*d
    let R (i : Fin M) := (range (L i)).image (fun j => b i+j*r i)
    (Set.univ : Set (Fin M)).PairwiseDisjoint R → univ.biUnion R = range p →
    ∃ (c : ℕ) (parent : Fin c ↪ Fin M) (n : Fin c → ℕ),
      let S (t : Fin c) := (range (n t)).image (fun j : ℕ =>
        emb (b (parent t)) + (j : ZMod P)*((r (parent t) : ZMod P)*d))
      c ≤ M ∧ (∑ t, n t) = l ∧
      (∀ t, 0 < n t ∧ n t ≤ L (parent t) ∧ (S t).card = n t ∧
        Function.Injective (fun j : Fin (n t) =>
          emb (b (parent t)) + (j.val : ZMod P)*((r (parent t) : ZMod P)*d))) ∧
      (Set.univ : Set (Fin c)).PairwiseDisjoint S ∧ univ.biUnion S = (range l).image emb ∧
      ∀ g : ZMod P → ℂ, let f (z : ZMod p) := if z.val < l then g (emb z.val) else 0
        (∑ i, ‖∑ x ∈ R i, f (x : ZMod p)‖) = ∑ t, ‖∑ z ∈ S t, g z‖ := by
  classical
  intro emb R hdis hcov
  let U (i : Fin M) := (R i ∩ range l).image emb
  obtain ⟨I,n,hc,hactive,hu,hd,hh,hn,hg⟩ := modular_copy_pullback hlp a d hinj b r L hr hdis hcov
  let E := I.equivFin.symm
  let parent : Fin I.card ↪ Fin M := E.toEmbedding.trans (Function.Embedding.subtype _)
  have hp (t) : parent t ∈ I := (E t).property
  have hsum (f : Fin M → ℝ) : (∑ t, f (parent t)) = ∑ i ∈ I, f i :=
    (E.sum_comp (fun i => f i.val)).trans (sum_coe_sort I f)
  have hcell (t) : U (parent t) = (range (n (parent t))).image (fun j : ℕ =>
      emb (b (parent t)) + (j : ZMod P)*((r (parent t) : ZMod P)*d)) := (hu _).2.2.1
  refine ⟨I.card,parent,fun t => n (parent t),hc,?_,?_,?_,?_,?_⟩
  · exact (E.sum_comp (fun i => n i.val)).trans ((sum_coe_sort I n).trans hn)
  · intro t
    exact ⟨(hactive _).mp (hp t),(hu _).1,(congrArg card (hcell t)).symm.trans (hu _).2.1,
      (hu _).2.2.2⟩
  · intro t _ u _ hne
    change Disjoint ((range _).image _) ((range _).image _)
    rw [← hcell t, ← hcell u]
    exact hd (hp t) (hp u) (fun h => hne (parent.injective h))
  · refine Eq.trans ?_ hh
    ext z
    constructor
    · intro hz
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hz
      have hz' : z ∈ U (parent t) := by rw [hcell]; exact ht
      exact mem_biUnion.mpr ⟨parent t,hp t,hz'⟩
    · intro hz
      obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hz
      obtain ⟨t,he⟩ := E.surjective (⟨i,hi⟩ : ↥I)
      have he' : parent t = i := congrArg Subtype.val he
      refine mem_biUnion.mpr ⟨t,mem_univ _,?_⟩
      rw [← hcell, he']
      exact ht
  · intro g f
    refine (hg g).2.trans ?_
    change (∑ i ∈ I, ‖∑ z ∈ U i, g z‖) = _
    rw [← hsum (fun i => ‖∑ z ∈ U i, g z‖)]
    exact sum_congr rfl fun t _ => congrArg (fun s : Finset (ZMod P) => ‖∑ z ∈ s, g z‖) (hcell t)

end E138
