import Erdos138.LocalSpectrum
import Erdos138.SetInverseBoxEnergy

namespace E138

open Finset Erdos138Cube Erdos138MultilinearBox Erdos138StructuredSpectrum
  Erdos138LocalSpectrum Erdos138DensePieceScales
open scoped BigOperators Classical

/-- The nonwrapping natural coordinates enumerate the actual points of an
ordinary box exactly once. This includes dimension zero. -/
theorem setInverse_box_coordinates {P r : ℕ} [NeZero P] (q : Box P r) :
    let e (j : (i : Fin r) → Fin (q.length i)) (i : Fin r) :=
      (q.start i : ZMod P) + ((j i).val : ZMod P)*(q.step : ZMod P)
    Function.Injective e ∧ univ.image e = q.points := by
  intro e
  have hv (j : (i : Fin r) → Fin (q.length i)) (i) :
      (e j i).val = q.start i + (j i).val*q.step := by
    dsimp only [e]
    rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast_of_lt (q.inside i (j i))]
  refine ⟨?_,?_⟩
  · intro j j' he
    funext i
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_right q.step_pos
    apply Nat.add_left_cancel (n := q.start i)
    simpa only [hv] using congrArg (fun y : Domain P r => (y i).val) he
  · ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _,fun i => ⟨j i,hv j i⟩⟩
    · intro hx
      choose j hj using (mem_filter.mp hx).2
      exact mem_image.mpr ⟨j,mem_univ _,funext fun i =>
        ZMod.val_injective P ((hv j i).trans (hj i).symm)⟩

/-- From the published §16 local model obtain an actual ordinary box of common
odd side m and the unnormalized §17 Fourier energy over its points. The axis
step and all polynomial coefficients are retained under cropping. -/
theorem setInverse_odd_box_of_local_model {P r : ℕ} [NeZero P] (hr : 0 < r) (hP : 1 < P)
    (f : ZMod P → ℂ) {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1/2)
    (hlocal : HasLocalModel (spectrumGraph r f (α/2)) ((α/2)^exponent (r+9))) :
    let w := (α/2)^exponent (r+9)
    ∃ (m : ℕ) (q : Box P r) (c : Coefficients P r),
      Odd m ∧ 0 < m ∧ (m:ℝ) ≤ (P:ℝ)^w ∧ (P:ℝ)^w < (m:ℝ)+2 ∧ m*m ≤ P ∧
      q.step < P ∧ (∀ i, q.length i = m) ∧
      ((α^2/4*w)/(2:ℝ)^r)*(P:ℝ)^2*(m:ℝ)^r ≤ ∑ x ∈ q.points,
        ‖ZMod.dft (face univ f x) (evaluate c x)‖^2 := by
  intro w
  obtain ⟨q,c,hwidth,hgood⟩ := hlocal
  let e (j : (i : Fin r) → Fin (q.length i)) (i : Fin r) :=
    (q.start i : ZMod P) + ((j i).val : ZMod P)*(q.step : ZMod P)
  obtain ⟨hinj,hpoints⟩ := setInverse_box_coordinates q
  change Function.Injective e at hinj
  change univ.image e = q.points at hpoints
  have hcount : q.points.card = ∏ i, q.length i := by
    rw [← hpoints, card_image_of_injective _ hinj, card_univ, Fintype.card_pi]
    simp
  let v (j : (i : Fin r) → Fin (q.length i)) := ZMod.dft (face univ f (e j)) (evaluate c (e j))
  have norm_iff (j : (i : Fin r) → Fin (q.length i)) :
      (e j,evaluate c (e j)) ∈ spectrumGraph r f (α/2) ↔ α/2*P ≤ ‖v j‖ := by
    simp only [spectrumGraph, mem_filter, mem_univ, true_and, norm_div, Complex.norm_natCast]
    exact le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos P))
  have hfreq : w*(∏ i, (q.length i : ℝ)) ≤ ((univ.filter (fun j => α/2*P ≤ ‖v j‖)).card:ℝ) := by
    rw [hcount, Nat.cast_prod, ← hpoints, filter_image, card_image_of_injective _ hinj] at hgood
    simpa only [norm_iff] using hgood
  obtain ⟨m,b,hb,hm,hm0,hmw,hmw',hmP,henergy⟩ := setInverse_cor16_box_to_prop17 hα hhalf
    q.length (fun i => (q.start i : ZMod P)) (q.step : ZMod P) f (evaluate c) hwidth hfreq
  let q' : Box P r := {
    start := fun i => q.start i + b i*q.step
    length := fun _ => m
    step := q.step
    step_pos := q.step_pos
    length_pos := fun _ => hm0
    inside := fun i j => by
      rw [show q.start i + b i*q.step + j.val*q.step = q.start i+(b i+j.val)*q.step by ring]
      exact q.inside i ⟨b i+j.val,by have := j.isLt; have := hb i; omega⟩ }
  have hstep : q.step < P := by
    let i : Fin r := ⟨0,hr⟩
    have hwp : 0 < w := pow_pos (half_pos hα) _
    have hl : 1 < (q.length i : ℝ) := (Real.one_lt_rpow (by exact_mod_cast hP) hwp).trans_le (hwidth i)
    have hj := q.inside i ⟨1,by exact_mod_cast hl⟩
    simpa only [one_mul] using Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hj
  refine ⟨m,q',c,hm,hm0,hmw,hmw',hmP,hstep,fun _ => rfl,?_⟩
  obtain ⟨hi,hbox⟩ := setInverse_box_coordinates q'
  rw [← hbox, sum_image hi.injOn]
  refine henergy.trans_eq (sum_congr rfl fun j _ => ?_)
  have he (i : Fin r) : (q.start i : ZMod P)+((b i + (j i).val : ℕ) : ZMod P)*(q.step : ZMod P) =
      (q'.start i : ZMod P)+((j i).val : ZMod P)*(q'.step : ZMod P) := by
    dsimp only [q']; push_cast; ring
  exact congrArg (fun x : Domain P r => ‖ZMod.dft (face univ f x) (evaluate c x)‖^2)
    (funext he)

end E138
