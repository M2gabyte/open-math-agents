import Erdos138.AffineProgression
import Erdos138.BoxGeometry
import Erdos138.CubicFreiman

/-! An ordinary arithmetic progression and an affine function witnessing
the one-dimensional derivative-spectrum conclusion of Corollary 16.11. -/

open Finset Erdos138MultilinearBox Erdos138DensePieceScales Erdos138LocalSpectrum
open Erdos138StructuredSpectrum Erdos138Cube Erdos138BoxGeometry E138.GraphEnergy
open scoped BigOperators Classical ComplexConjugate

namespace Erdos138CubicLocalSpectrum

private def affineCoefficients {P : ℕ} (c b : ZMod P) : Coefficients P 1 :=
  fun S => if S = ∅ then b else c

private theorem evaluate_affine {P : ℕ} (c b x : ZMod P) :
    evaluate (affineCoefficients c b) (fun _ : Fin 1 => x) = c*x+b := by
  have hu : (univ : Finset (Finset (Fin 1))) = {∅,{0}} := by decide
  simp [evaluate,affineCoefficients,hu,add_comm]

private theorem spectrum_one {P : ℕ} [NeZero P] (f : ZMod P → ℂ)
    (x ξ : ZMod P) {γ : ℝ} (h : γ ≤ ‖derivativeCoeff f x ξ‖) :
    ((fun _ : Fin 1 => x),ξ) ∈ spectrumGraph 1 f γ := by
  have hf : face univ f (fun _ : Fin 1 => x) = fun y => f y*conj (f (y-x)) := by
    funext y
    rw [show (univ : Finset (Fin 1)) = insert 0 ∅ by decide,face_insert _ (by simp),
      face_empty,face_empty]
  exact mem_filter.mpr ⟨mem_univ _,by simpa only [hf,derivativeCoeff] using h⟩

private theorem local_model_of_progression {P : ℕ} [NeZero P] (f : ZMod P → ℂ)
    (B : Finset (ZMod P)) (ψ : ZMod P → ZMod P) {γ s : ℝ}
    (hspec : ∀ x ∈ B, γ ≤ ‖derivativeCoeff f x (ψ x)‖)
    (a d L : ℕ) (c b : ZMod P) (hd : 0 < d) (hL : 0 < L)
    (hw : (P:ℝ)^s ≤ L) (hinside : ∀ j < L, a+j*d < P)
    (hcount : s*(L:ℝ) ≤ ((B.image ZMod.val ∩ (range L).image (fun j => a+j*d)).card:ℝ))
    (haff : ∀ x ∈ B.image ZMod.val ∩ (range L).image (fun j => a+j*d),
      ψ (x:ZMod P) = c*(x:ZMod P)+b) : HasLocalModel (spectrumGraph 1 f γ) s := by
  classical
  let Q : Box P 1 := ⟨fun _ => a,fun _ => L,d,hd,fun _ => hL,fun _ j => hinside _ j.isLt⟩
  let D := B.image ZMod.val ∩ (range L).image (fun j => a+j*d)
  let embed (x : ℕ) : Domain P 1 := fun _ => (x:ZMod P)
  have hc : Q.points.card = L := by rw [box_card]; simp [Q]
  have hlt (x) (hx : x ∈ D) : x < P := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    exact hinside j (mem_range.mp hj)
  have hi : (D : Set ℕ).InjOn embed := by
    intro x hx y hy he
    have heq := congrArg (fun z : Domain P 1 => (z 0).val) he
    simpa only [embed,ZMod.val_natCast_of_lt (hlt x hx),ZMod.val_natCast_of_lt (hlt y hy)] using heq
  have hmap : Set.MapsTo embed D
      (Q.points.filter (fun z => (z,evaluate (affineCoefficients c b) z) ∈ spectrumGraph 1 f γ)) := by
    intro x hx
    have hpoint : embed x ∈ Q.points := by
      obtain ⟨j,hj,he⟩ := mem_image.mp (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,fun _ => ⟨⟨j,mem_range.mp hj⟩,
        (ZMod.val_natCast_of_lt (hlt _ hx)).trans he.symm⟩⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp (mem_inter.mp hx).1
    have hmem : (x:ZMod P) ∈ B := by rw [← he,ZMod.natCast_zmod_val]; exact hv
    apply mem_filter.mpr
    refine ⟨hpoint,?_⟩
    change ((fun _ : Fin 1 => (x:ZMod P)),evaluate _ (fun _ : Fin 1 => (x:ZMod P))) ∈ _
    rw [evaluate_affine,← haff x hx]
    exact spectrum_one f _ _ (hspec _ hmem)
  refine ⟨Q,affineCoefficients c b,fun _ => hw,?_⟩
  rw [hc]
  exact hcount.trans (by exact_mod_cast card_le_card_of_injOn embed hmap hi)

/-- For every prime modulus and every complex one-bounded function, the cubic
moment at least α forces an affine derivative frequency on the specified fraction
of one nonwrapping progression of length at least P to that same exponent. -/
theorem local_spectrum_one {P : ℕ} [Fact P.Prime] (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hbig : α ≤ cube 3 f) :
    HasLocalModel (spectrumGraph 1 f (α/2)) ((α/2)^exponent (1+9)) := by
  let b := α/2
  let s := b^exponent (1+9)
  have hb : 0 < b := half_pos hα
  have hb2 : b ≤ 1/2 := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by linarith
  by_cases hw : (P:ℝ)^s ≤ 2
  · exact small_width_of_cube (Fact.out : P.Prime).two_le f hf hα hα1 hbig hw
  have hE : 2434*4+25 ≤ exponent (1+9) := calc
    _ ≤ 2^14 := by decide
    _ ≤ 2^(2^(1+9)) := Nat.pow_le_pow_right (by decide) (by decide : 14 ≤ 2^(1+9))
  have hcap : s ≤ (b^2434)^4/33554432 := calc
    _ ≤ b^(2434*4+25) := pow_le_pow_of_le_one hb.le hb1 hE
    _ = (b^2434)^4*b^25 := by rw [pow_add,pow_mul]
    _ ≤ (b^2434)^4*(1/2:ℝ)^25 := by gcongr
    _ = _ := by rw [show (1/2:ℝ)^25 = (33554432:ℝ)⁻¹ by norm_num,div_eq_mul_inv]
  have hsβ : s ≤ b^2434 := pow_le_pow_of_le_one hb.le hb1 (by omega)
  obtain ⟨B,ψ,hB,hψ,hF⟩ := Erdos138CubicFreiman.freiman_frequencies_of_cube f hf hα hα1 hbig
  obtain ⟨a,d,L,c,u,hd,hL,hwidth,hin,hct,ha⟩ :=
    Erdos138AffineProgression.dense_affine_progression B ψ hF (pow_pos hb _) (pow_le_one₀ hb.le hb1)
      hB hcap (le_of_not_ge hw)
  exact local_model_of_progression f B ψ hψ a d L c u hd hL hwidth hin
    ((mul_le_mul_of_nonneg_right hsβ (Nat.cast_nonneg L)).trans hct) ha

end Erdos138CubicLocalSpectrum
