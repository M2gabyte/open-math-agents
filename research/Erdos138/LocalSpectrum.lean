import Erdos138.MultilinearBox
import Erdos138.DensePieceScales

/-! A single large graph from the peeling proof of Theorem 16.2 suffices for
Corollary 16.11. Keep the dependence of local model count and width explicit. -/

open Finset Erdos138MultilinearBox Erdos138DensePieceScales
open Erdos138StructuredSpectrum
open scoped BigOperators Classical

namespace Erdos138LocalSpectrum

/-- The instance of (b,1)-multiple multilinearity used on the whole cyclic
box. Only the graph over C is constrained, and the exceptional set is measured
relative to the whole box. -/
def HasLocalCovers {P n : ℕ} [NeZero P] (b : ℝ) (C : Finset (Domain P n))
    (φ : Domain P n → ZMod P) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (H : Finset (Domain P n)) (π : Finpartition (univ : Finset (Domain P n))),
      (1-ε)*(P:ℝ)^n ≤ (H.card:ℝ) ∧
      ∀ Q ∈ π.parts, ∃ (box : Box P n) (F : Finset (Coefficients P n)),
        box.points=Q ∧ box.widthAtLeast ((P:ℝ)^((b*ε)^exponent (n+8))) ∧
        (F.card:ℝ) ≤ ((b*ε)^exponent (n+8))⁻¹ ∧
        ∀ x ∈ (C ∩ H) ∩ Q, ∃ m ∈ F, φ x = evaluate m x

def HasLargePiece {P n : ℕ} [NeZero P] (b : ℝ)
    (Γ : Finset (Domain P n × ZMod P)) : Prop :=
  ∃ (C : Finset (Domain P n)) (φ : Domain P n → ZMod P),
    (b*(b/2)/2)^exponent (n+6)*(P:ℝ)^n ≤ (C.card:ℝ) ∧
    (∀ x ∈ C, (x,φ x) ∈ Γ) ∧ HasLocalCovers b C φ

def HasLocalModel {P n : ℕ} [NeZero P] (Γ : Finset (Domain P n × ZMod P))
    (d : ℝ) : Prop := ∃ (q : Box P n) (m : Coefficients P n),
  q.widthAtLeast ((P:ℝ)^d) ∧ d*(q.points.card:ℝ) ≤
    ((q.points.filter (fun x => (x,evaluate m x) ∈ Γ)).card:ℝ)

theorem local_model_of_single_piece {P n : ℕ} [NeZero P] {b : ℝ}
    (hb : 0 < b) (hb2 : b ≤ 1/2) (Γ : Finset (Domain P n × ZMod P))
    (piece : HasLargePiece b Γ) : HasLocalModel Γ (b^exponent (n+9)) := by
  classical
  let ρ := b^(4*exponent (n+6))
  let c := (b*(ρ/2))^exponent (n+8)
  let d := b^exponent (n+9)
  have hscale := single_piece_scales n hb hb2
  obtain ⟨hρ,hρ1,hc,hdc,hdq⟩ := hscale
  obtain ⟨C,φ,hsize,hgraph,hcover⟩ := piece
  obtain ⟨H,π,hH,hlocal⟩ := hcover (ρ/2) (half_pos hρ) (by linarith)
  have hcard : (Fintype.card (Domain P n):ℝ) = (P:ℝ)^n := by
    simp [Domain]
  have hC : ρ*Fintype.card (Domain P n) ≤ (C.card:ℝ) := by
    rw [hcard]
    exact (mul_le_mul_of_nonneg_right (first_piece_budget n hb hb2) (by positivity)).trans hsize
  have hH' : (1-ρ/2)*Fintype.card (Domain P n) ≤ (H.card:ℝ) := by rwa [hcard]
  let ok := fun (m : Coefficients P n) (x : Domain P n) => (x,evaluate m x) ∈ Γ
  obtain ⟨Q,hQ,m,hm⟩ := dense_model π C H ok (d:=d) (T:=c⁻¹)
    (by linarith : 0 < ρ-ρ/2) (pow_pos hb _).le (by linarith : d*c⁻¹ ≤ ρ-ρ/2) hC hH' (by
      intro Q hQ
      obtain ⟨box,F,_,_,hF,hcoverF⟩ := hlocal Q hQ
      refine ⟨F,hF,?_⟩
      intro x hx
      obtain ⟨m,hm,he⟩ := hcoverF x hx
      refine ⟨m,hm,?_⟩
      change (x,evaluate m x) ∈ Γ
      rw [← he]
      exact hgraph x (mem_inter.mp (mem_inter.mp hx).1).1)
  obtain ⟨box,_,heq,hw,_,_⟩ := hlocal Q hQ
  refine ⟨box,m,?_,?_⟩
  · intro i
    have hP : (1:ℝ) ≤ P := by exact_mod_cast (NeZero.one_le (n:=P))
    exact (Real.rpow_le_rpow_of_exponent_le hP hdc).trans (hw i)
  · simpa only [heq] using hm

/-- Explicit input-output interface of the analytic and structural parts. -/
theorem local_spectrum_of_large_cube {P : ℕ} [NeZero P] (n : ℕ)
    (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0<α) (hα1 : α≤1)
    (hbig : α≤Erdos138Cube.cube (n+2) f)
    (extract : ∀ Γ : Finset (Domain P n × ZMod P),
      (Γ.card:ℝ)≤(α/2)⁻¹^2*(P:ℝ)^n → HasGraphProduct Γ (α/2) →
      (α/2)*(P:ℝ)^n ≤ ((Γ.image Prod.fst).card:ℝ) → HasLargePiece (α/2) Γ) :
    HasLocalModel (spectrumGraph n f (α/2)) ((α/2)^exponent (n+9)) := by
  obtain ⟨hsize,hprod,hproj⟩ := spectrum_inputs n f hf hα hbig
  exact local_model_of_single_piece (half_pos hα) (by linarith) _
    (extract _ hsize hprod hproj)

end Erdos138LocalSpectrum

