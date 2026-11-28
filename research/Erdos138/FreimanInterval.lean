import Mathlib

/-! An interval of length L has an order-k additive model modulo any p
exceeding k(L-1). The same prime and parametrization work for every
Freiman function carried by the interval in Corollary 7.11. -/

open Finset
open scoped BigOperators Classical

namespace Erdos138FreimanInterval

variable {G H : Type*} [AddCommMonoid G] [DecidableEq G] [AddCommMonoid H]

noncomputable def coordinates (p L : ℕ) [NeZero p] (a d : G) (A : Finset G) :
    Finset (ZMod p) :=
  univ.filter fun x => x.val < L ∧ a+x.val • d ∈ A

theorem coordinate_size {p L : ℕ} [NeZero p] (hp : L≤p) (a d : G) (A : Finset G)
    (hA : A ⊆ (range L).image (fun j : ℕ => a+j • d)) :
    A.card ≤ (coordinates p L a d A).card := by
  classical
  have h : A ⊆ (coordinates p L a d A).image (fun x => a+x.val • d) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hA ht)
    have hv : (j:ZMod p).val=j := ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hp)
    refine mem_image.mpr ⟨(j:ZMod p),mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [hv]⟩
    rw [hv]
    exact ⟨mem_range.mp hj,ht⟩
  exact (card_le_card h).trans card_image_le

omit [DecidableEq G] in
private theorem affine_sum {p : ℕ} [NeZero p] (a d : G) (s : Multiset (ZMod p)) :
    (s.map (fun x => a+x.val • d)).sum = s.card • a+(s.map ZMod.val).sum • d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih,succ_nsmul,add_nsmul]
    abel

private theorem val_sum {p : ℕ} [NeZero p] (s : Multiset (ZMod p)) :
    (((s.map ZMod.val).sum:ℕ):ZMod p) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]

theorem transfer {p L k : ℕ} [NeZero p] (hsmall : k*(L-1)<p)
    (a d : G) (A : Finset G) (φ : G → H) (hf : IsAddFreimanHom k (A:Set G) Set.univ φ) :
    IsAddFreimanHom k (coordinates p L a d A:Set (ZMod p)) Set.univ
      (fun x => φ (a+x.val • d)) := by
  refine ⟨fun _ _ => Set.mem_univ _,?_⟩
  intro s t hs ht hsc htc he
  let lift (x : ZMod p) := a+x.val • d
  have hbounded (q : Multiset (ZMod p)) (hq : ∀ ⦃z⦄, z ∈ q → z ∈ coordinates p L a d A)
      (hc : q.card=k) : (q.map ZMod.val).sum < p := by
    have h := (q.map ZMod.val).sum_le_card_nsmul (L-1) (by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
      have hzL := (mem_filter.mp (hq hz)).2.1
      omega)
    exact (by simpa only [Multiset.card_map,hc,smul_eq_mul] using h : (q.map ZMod.val).sum ≤ k*(L-1)).trans_lt hsmall
  have heq : (s.map ZMod.val).sum=(t.map ZMod.val).sum := by
    have hcast := (val_sum s).trans (he.trans (val_sum t).symm)
    exact (ZMod.val_natCast_of_lt (hbounded s hs hsc)).symm.trans
      ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt (hbounded t ht htc)))
  have memLift (q : Multiset (ZMod p)) (hq : ∀ ⦃z⦄, z ∈ q → z ∈ coordinates p L a d A) :
      ∀ ⦃z⦄, z ∈ q.map lift → z ∈ (A:Set G) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_filter.mp (hq hx)).2.2
  have hsum : (s.map lift).sum=(t.map lift).sum := by
    rw [affine_sum,affine_sum,hsc,htc,heq]
  simpa only [Multiset.map_map,Function.comp_def,lift] using
    hf.map_sum_eq_map_sum (memLift s hs) (memLift t ht) (by simpa using hsc)
      (by simpa using htc) hsum

/-- A common prime model and density bound for any family supported on one
arithmetic progression. No divisibility restriction on the codomain is needed. -/
theorem simultaneous_eight {ι : Type*} {L : ℕ} (hL : 0<L) (a d : G)
    (A : ι → Finset G) (φ : ι → G → H) {α : ℝ} (hα : 0≤α)
    (hA : ∀ i, A i ⊆ (range L).image (fun j : ℕ => a+j • d))
    (hdens : ∀ i, α*(L:ℝ) ≤ ((A i).card:ℝ))
    (hφ : ∀ i, IsAddFreimanHom 8 (A i:Set G) Set.univ (φ i)) :
    ∃ (p : ℕ) (hp : p.Prime), 8*L < p ∧ p ≤ 16*L ∧
      let _ : NeZero p := ⟨hp.ne_zero⟩
      ∀ i, α/16*(p:ℝ) ≤ ((coordinates p L a d (A i)).card:ℝ) ∧
        IsAddFreimanHom 8 (coordinates p L a d (A i):Set (ZMod p)) Set.univ (fun x => φ i (a+x.val • d)) := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (8*L) (by positivity)
  have hi : p ≤ 16*L := by omega
  refine ⟨p,hp,hlo,hi,?_⟩
  intro _ i
  refine ⟨?_,transfer (by omega) a d (A i) (φ i) (hφ i)⟩
  have hi' : (p:ℝ) ≤ 16*(L:ℝ) := by exact_mod_cast hi
  have h : α/16*(p:ℝ) ≤ α*(L:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hi' hα]
  exact (h.trans (hdens i)).trans (by exact_mod_cast coordinate_size (by omega : L≤p) a d (A i) (hA i))

end Erdos138FreimanInterval

