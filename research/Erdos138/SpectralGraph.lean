import Erdos138.ComplexCube
import Erdos138.GraphEnergy

/-! A large three-dimensional complex cube forces additive energy on its graph of
selected derivative frequencies, with an explicit density and energy lower bound. -/

open Finset Erdos138Cube E138.GraphEnergy
open scoped BigOperators Classical ComplexConjugate

namespace Erdos138SpectralGraph

/-- The first structural conclusion for a nonuniform function of degree two. -/
theorem graph_energy_of_large_cube {P : ℕ} [NeZero P] (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0 ≤ α) (hbig : α ≤ cube 3 f) :
    ∃ (B : Finset (ZMod P)) (φ : B → ZMod P),
      α/2*P ≤ (B.card:ℝ) ∧ (∀ r : B, α/2 ≤ ‖derivativeCoeff f r (φ r)‖) ∧
      (α/2)^12*(P:ℝ)^3 ≤ ((frequencyGraph B φ).addEnergy (frequencyGraph B φ) : ℝ) := by
  obtain ⟨S,ψ,hS,hψ⟩ := select_derivative_frequencies 1 f hf hα hbig
  let e : ZMod P ≃ (Fin 1 → ZMod P) :=
    ⟨fun r _ => r, fun h => h 0, fun _ => rfl, fun h => by
      funext j
      have hj : j=0 := Subsingleton.elim j _
      rw [hj]⟩
  let B := S.map e.symm.toEmbedding
  let φ (r : B) := ψ (e r)
  have hB : α/2*P ≤ (B.card:ℝ) := by
    simpa only [B, card_map, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one] using hS
  have hlocal (r : B) : α/2 ≤ ‖derivativeCoeff f r (φ r)‖ := by
    have hs : e r ∈ S := by
      obtain ⟨t,ht,he⟩ := mem_map.mp r.property
      change e.symm t = (r:ZMod P) at he
      rwa [← he,e.apply_symm_apply]
    have hh : e r = Fin.cons (r:ZMod P) (fun _ : Fin 0 => (r:ZMod P)) := by
      funext j
      exact Fin.cases rfl (fun i => Fin.elim0 i) j
    have hd (x : ZMod P) : face univ f (e r) x = f x * conj (f (x-r)) := by
      rw [hh,face_cons]
      simp only [show (univ:Finset (Fin 0))=∅ by rfl,face_empty]
    have heq := funext hd
    simpa only [heq,derivativeCoeff,φ] using hψ (e r) hs
  refine ⟨B,φ,hB,hlocal,?_⟩
  have hh : 0≤α/2 := by positivity
  have hpow (r : B) := pow_le_pow_left₀ hh (hlocal r) 2
  have h := gowers_prop_6_1_of_many f hf B φ hh (sq_nonneg (α/2)) hB hpow
  calc
    (α/2)^12*(P:ℝ)^3 = ((α/2)*(α/2)^2)^4*(P:ℝ)^3 := by ring
    _ ≤ _ := h

end Erdos138SpectralGraph
