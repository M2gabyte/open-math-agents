import Erdos138.PolynomialDropCauchy

open Finset Erdos138Cube
open scoped BigOperators Classical ComplexConjugate

namespace E138.PolynomialDrop

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] [DecidableEq H]

noncomputable def cut (cell : G → H) (t : H) (f : G → ℂ) (x : G) : ℂ :=
  if cell x = t then f x else 0

/-- A pattern modulo a common translation of the cell labels. -/
def shape {k : ℕ} (cell : G → H) (a : Fin k → G) (x : G) (w : Finset (Fin k)) : H :=
  cell (x - ∑ j ∈ w, a j) - cell x

omit [Fintype G] [Fintype H] in
private theorem cut_vertices {k : ℕ} (cell : G → H) (p : Finset (Fin k) → H) (t : H)
    (F : Finset (Fin k) → G → ℂ) (a : Fin k → G) (x : G) :
    vertices univ (fun w => cut cell (p w + t) (F w)) a x =
      if ∀ w, cell (x - ∑ j ∈ w, a j) = p w + t then vertices univ F a x else 0 := by
  classical
  by_cases he : ∀ w, cell (x - ∑ j ∈ w, a j) = p w + t
  · simp [vertices, cut, he]
  · rw [if_neg he, vertices, powerset_univ]
    obtain ⟨w, hw⟩ := not_forall.mp he
    exact prod_eq_zero (mem_univ w) (by simp [cut, hw, alternate])

private theorem sq_norm_sum {J : Type*} [Fintype J] (z : J → ℂ) :
    ‖∑ j, z j‖ ^ 2 ≤ (Fintype.card J : ℝ) * ∑ j, ‖z j‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa only [card_univ] using
    (sq_sum_le_card_mul_sum_sq (s := (univ : Finset J)) (f := fun j => ‖z j‖))

/-- Localized vertex selection from a restricted box of directions. The
unnormalized loss is exactly `|C|² |H|` for the cover by translated patterns. -/
theorem localize_select {k : ℕ} (B : Finset (Fin k → G)) (cell : G → H)
    (C : Finset (Finset (Fin k) → H)) (hc : ∀ p ∈ C, p ∅ = 0)
    (cover : ∀ a ∈ B, ∀ x, shape cell a x ∈ C)
    (F : Finset (Fin k) → G → ℂ) :
    ∃ η : Finset (Fin k),
      (∑ a ∈ B, ‖∑ x, vertices univ F a x‖ ^ 2) ≤
        (C.card : ℝ) ^ 2 * Fintype.card H * ∑ t, rawCube (k+1) (cut cell t (F η)) := by
  classical
  let J := C × H
  let K (j : J) (w : Finset (Fin k)) := cut cell (j.1.val w + j.2) (F w)
  have decompose (a) (ha : a ∈ B) (x : G) :
      vertices univ F a x = ∑ j : J, vertices univ (K j) a x := by
    let z : J := (⟨shape cell a x, cover a ha x⟩, cell x)
    symm
    rw [sum_eq_single z]
    · dsimp only [K]
      rw [cut_vertices, if_pos]
      intro w
      simp [z, shape]
    · intro j _ hj
      dsimp only [K]
      rw [cut_vertices, if_neg]
      intro he
      have ht : cell x = j.2 := by simpa [hc j.1.val j.1.prop] using he ∅
      apply hj
      apply Prod.ext _ ht.symm
      apply Subtype.ext
      funext w
      change j.1.val w = _ - cell x
      rw [he w, ht, add_sub_cancel_right]
    · simp
  have row (a) (ha : a ∈ B) : ‖∑ x, vertices univ F a x‖ ^ 2 ≤
      (Fintype.card J : ℝ) * ∑ j : J, ‖∑ x, vertices univ (K j) a x‖ ^ 2 := by
    simp_rw [decompose a ha]
    rw [sum_comm]
    exact sq_norm_sum _
  obtain ⟨η, hη⟩ := localized_vertex k K
  refine ⟨η, ?_⟩
  have extend (j : J) : (∑ a ∈ B, ‖∑ x, vertices univ (K j) a x‖ ^ 2) ≤ energy (K j) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have regroup : (∑ j : J, rawCube (k+1) (K j η)) =
      (C.card : ℝ) * ∑ t, rawCube (k+1) (cut cell t (F η)) := by
    change (∑ j : C × H, _) = _
    rw [Fintype.sum_prod_type]
    have shift (p : C) : (∑ t : H, rawCube (k+1) (K (p,t) η)) =
        ∑ t, rawCube (k+1) (cut cell t (F η)) :=
      Equiv.sum_comp (Equiv.addLeft (p.val η)) (fun t => rawCube (k+1) (cut cell t (F η)))
    simp only [shift, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  calc
    _ ≤ _ := sum_le_sum row
    _ = (Fintype.card J : ℝ) * ∑ j : J, ∑ a ∈ B, ‖∑ x, vertices univ (K j) a x‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (Fintype.card J : ℝ) * ∑ j : J, rawCube (k+1) (K j η) := by
      exact mul_le_mul_of_nonneg_left ((sum_le_sum fun j _ => extend j).trans hη) (by positivity)
    _ = _ := by rw [regroup]; simp [J, Fintype.card_prod]; ring


end E138.PolynomialDrop
