import Mathlib

open Finset
open scoped BigOperators Classical

namespace Erdos138Restriction

/-- Truncating the increasing progression at an upper endpoint retains an initial
segment of its parameter interval, including when the original start exceeds the endpoint. -/
private lemma clip_at_top (a d L N : ℕ) (hd : 0 < d) :
    ((range L).image (fun j => a + j*d)).filter (· ≤ N) =
      (range (if a ≤ N then min L ((N-a)/d+1) else 0)).image (fun j => a+j*d) := by
  ext x
  by_cases ha : a ≤ N
  · simp only [ha, if_true, mem_filter, mem_image, mem_range, lt_min_iff]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hx⟩
      refine ⟨j, ⟨hj, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hd).mpr ?_)⟩, rfl⟩
      omega
    · rintro ⟨j, ⟨hj, hq⟩, rfl⟩
      refine ⟨⟨j, hj, rfl⟩, ?_⟩
      have := (Nat.le_div_iff_mul_le hd).mp (Nat.le_of_lt_succ hq)
      omega
  · simp only [ha, if_false, range_zero, image_empty, notMem_empty, iff_false, mem_filter,
      mem_image, mem_range]
    rintro ⟨⟨j, hj, rfl⟩, h⟩
    omega

/-- The intersection with `[1,N]` is an ordinary zero-based progression of the same
positive step. Only the point at zero can be lost at the lower boundary. -/
theorem clip_interval (a d L N : ℕ) (hd : 0 < d) :
    ∃ b M : ℕ, ((range L).image (fun j => a+j*d)) ∩ Icc 1 N =
        (range M).image (fun j => b+j*d) := by
  let S := (range L).image fun j => a + j*d
  have hfilter : S ∩ Icc 1 N = (S.filter (fun x => 0 < x)).filter (· ≤ N) := by
    ext
    simp [and_assoc]
    omega
  have hfirst : ∃ b l : ℕ, S.filter (fun x => 0 < x) = (range l).image (fun j => b+j*d) := by
    cases a with
    | succ a =>
      refine ⟨a+1, L, filter_eq_self.mpr ?_⟩
      rintro x hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      omega
    | zero =>
      refine ⟨d,L-1,?_⟩
      ext x
      simp only [S, zero_add, mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hpos⟩
        obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by rintro rfl; simp at hpos)
        exact ⟨i, by omega, by rw [Nat.succ_mul]; omega⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j+1, by omega, by rw [Nat.succ_mul]; omega⟩, by omega⟩
  obtain ⟨b,l,hb⟩ := hfirst
  exact ⟨b,_, hfilter.trans ((congrArg (fun s : Finset ℕ => s.filter (· ≤ N)) hb).trans
      (clip_at_top b d l N hd))⟩

/-- A partition of cyclic representatives into ordinary progressions restricts to
an interval partition with at most its original number of cells. Empty cells are admissible. -/
theorem restrict_partition {P N m : ℕ} (h : N < P) (a d L : Fin m → ℕ)
    (Q : Fin m → Finset ℕ) (hQ : ∀ t, Q t = (range (L t)).image (fun j => a t+j*d t))
    (hd : ∀ t, 0 < d t) (hdis : (Set.univ : Set (Fin m)).PairwiseDisjoint Q)
    (hcover : univ.biUnion Q = range P) :
    ∃ b M : Fin m → ℕ,
      (∀ t, Q t ∩ Icc 1 N = (range (M t)).image (fun j => b t+j*d t)) ∧
      (Set.univ : Set (Fin m)).PairwiseDisjoint (fun t => Q t ∩ Icc 1 N) ∧
      univ.biUnion (fun t => Q t ∩ Icc 1 N) = Icc 1 N := by
  classical
  have hcut (t : Fin m) := clip_interval (a t) (d t) (L t) N (hd t)
  choose b M hrep using hcut
  have hi : Icc 1 N ⊆ range P := fun x hx => mem_range.mpr ((mem_Icc.mp hx).2.trans_lt h)
  refine ⟨b,M,fun t => (hQ t) ▸ hrep t, hdis.mono (fun _ => inter_subset_left), ?_⟩
  rw [← biUnion_inter, hcover, inter_eq_right.mpr hi]

end Erdos138Restriction
