import Erdos138.StructuredSpectrum

/-! Ordinary boxes and the final two finite averaging arguments for Gowers's
Corollary 16.11. The density conclusion tracks the number of models on the
selected box, with no assumption that the boxes have equal cardinality. -/

open Finset
open scoped BigOperators Classical

namespace Erdos138MultilinearBox

abbrev Domain (P n : ℕ) := Fin n → ZMod P
abbrev Coefficients (P n : ℕ) := Finset (Fin n) → ZMod P

def evaluate {P n : ℕ} (c : Coefficients P n) (x : Domain P n) : ZMod P :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, x i

/-- Boxes have the same positive integer step in each coordinate. The order
conditions are on representatives, so no coordinate wraps around the modulus. -/
structure Box (P n : ℕ) where
  start : Fin n → ℕ
  length : Fin n → ℕ
  step : ℕ
  step_pos : 0 < step
  length_pos : ∀ i, 0 < length i
  inside : ∀ i (j : Fin (length i)), start i + j.val * step < P

noncomputable def Box.points {P n : ℕ} [NeZero P] (Q : Box P n) : Finset (Domain P n) :=
  univ.filter fun x => ∀ i, ∃ j : Fin (Q.length i), (x i).val = Q.start i + j.val * Q.step

def Box.widthAtLeast {P n : ℕ} (Q : Box P n) (w : ℝ) : Prop :=
  ∀ i, w ≤ (Q.length i : ℝ)

theorem dense_part {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (π : Finpartition (univ : Finset X)) (D : Finset X) (δ : ℝ)
    (hD : δ * Fintype.card X ≤ (D.card : ℝ)) :
    ∃ Q ∈ π.parts, δ * (Q.card : ℝ) ≤ ((D ∩ Q).card : ℝ) := by
  classical
  have hcov : D ⊆ π.parts.biUnion (fun Q => D ∩ Q) := fun x hx =>
    mem_biUnion.mpr ⟨π.part x, π.part_mem.mpr (mem_univ _),
      mem_inter.mpr ⟨hx,π.mem_part (mem_univ _)⟩⟩
  have hupper : D.card ≤ ∑ Q ∈ π.parts, (D ∩ Q).card :=
    (card_le_card hcov).trans card_biUnion_le
  have hsize : (∑ Q ∈ π.parts, (Q.card : ℝ)) = Fintype.card X := by
    exact_mod_cast π.sum_card_parts.trans (card_univ : (univ : Finset X).card = _)
  apply exists_le_of_sum_le (π.parts_nonempty univ_nonempty.ne_empty)
  rw [← mul_sum, hsize]
  exact hD.trans (by exact_mod_cast hupper)

/-- From a dense set, an exceptional set, and model covers on the individual
parts, select a single model and part. A model may cover a point multiple times. -/
theorem dense_model {X M : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (π : Finpartition (univ : Finset X)) (C H : Finset X) (ok : M → X → Prop)
    [∀ m, DecidablePred (ok m)] {ρ ε d T : ℝ} (hd : 0 < ρ-ε) (hd' : 0 ≤ d)
    (hnum : d*T ≤ ρ-ε) (hC : ρ*Fintype.card X ≤ (C.card : ℝ))
    (hH : (1-ε)*Fintype.card X ≤ (H.card : ℝ))
    (hcover : ∀ Q ∈ π.parts, ∃ F : Finset M, (F.card : ℝ) ≤ T ∧
      ∀ x ∈ (C ∩ H) ∩ Q, ∃ m ∈ F, ok m x) :
    ∃ Q ∈ π.parts, ∃ m : M, d*(Q.card : ℝ) ≤ ((Q.filter (ok m)).card : ℝ) := by
  classical
  let D := C ∩ H
  have hD : (ρ-ε)*Fintype.card X ≤ (D.card : ℝ) := by
    have h1 : ((C ∪ H).card : ℝ) + (D.card : ℝ) = C.card + (H.card : ℝ) := by
      exact_mod_cast card_union_add_card_inter C H
    have h2 : ((C ∪ H).card : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ (C ∪ H)
    linarith
  obtain ⟨Q,hQ,hcount⟩ := dense_part π D (ρ-ε) hD
  obtain ⟨F,hF,hcover⟩ := hcover Q hQ
  have hcpos : 0 < (Q.card : ℝ) := by exact_mod_cast (π.nonempty_of_mem_parts hQ).card_pos
  have hDQ : (D ∩ Q).Nonempty := by
    rw [← card_pos]
    exact_mod_cast (mul_pos hd hcpos).trans_le hcount
  obtain ⟨x,hx⟩ := hDQ
  obtain ⟨m,hm,_⟩ := hcover x hx
  have hsub : D ∩ Q ⊆ F.biUnion (fun m => Q.filter (ok m)) := by
    intro y hy
    obtain ⟨m,hm,hok⟩ := hcover y hy
    exact mem_biUnion.mpr ⟨m,hm,mem_filter.mpr ⟨(mem_inter.mp hy).2,hok⟩⟩
  have htotal : ((D ∩ Q).card : ℝ) ≤ ∑ m ∈ F, ((Q.filter (ok m)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hmodel : ∑ _ ∈ F, d*(Q.card : ℝ) ≤ ∑ m ∈ F, ((Q.filter (ok m)).card : ℝ) := by
    calc
      _ = (d*(F.card:ℝ))*(Q.card:ℝ) := by simp; ring
      _ ≤ (d*T)*(Q.card:ℝ) := by gcongr
      _ ≤ (ρ-ε)*(Q.card:ℝ) := mul_le_mul_of_nonneg_right hnum hcpos.le
      _ ≤ _ := hcount.trans htotal
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le ⟨m,hm⟩ hmodel
  exact ⟨Q,hQ,j,hj⟩

end Erdos138MultilinearBox

