import Erdos138.LocalSpectrum

/-! Cardinality and interpolation on ordinary boxes, including the small-width
case of the local spectral model in every dimension. -/

open Finset Erdos138MultilinearBox Erdos138DensePieceScales Erdos138LocalSpectrum
open Erdos138StructuredSpectrum
open scoped BigOperators Classical

namespace Erdos138BoxGeometry

variable {P n : ℕ} [NeZero P]

def point (Q : Box P n) (j : ∀ i, Fin (Q.length i)) : Domain P n :=
  fun i => ((Q.start i+(j i).val*Q.step:ℕ):ZMod P)

omit [NeZero P] in
theorem point_val (Q : Box P n) (j : ∀ i, Fin (Q.length i)) (i : Fin n) :
    (point Q j i).val=Q.start i+(j i).val*Q.step :=
  ZMod.val_natCast_of_lt (Q.inside i (j i))

theorem pointEquiv (Q : Box P n) : Nonempty ((∀ i, Fin (Q.length i)) ≃ Q.points) := by
  classical
  let f (j : ∀ i, Fin (Q.length i)) : Q.points :=
    ⟨point Q j,mem_filter.mpr ⟨mem_univ _,fun i => ⟨j i,point_val Q j i⟩⟩⟩
  apply Nonempty.intro (Equiv.ofBijective f ?_)
  constructor
  · intro j l h
    funext i
    apply Fin.ext
    have h' := congrArg (fun z : Q.points => (z.val i).val) h
    change (point Q j i).val=(point Q l i).val at h'
    rw [point_val,point_val] at h'
    exact Nat.eq_of_mul_eq_mul_right Q.step_pos (Nat.add_left_cancel h')
  · intro x
    choose j hj using (mem_filter.mp x.property).2
    refine ⟨j,Subtype.ext (funext fun i => ZMod.val_injective P ?_)⟩
    exact (point_val Q j i).trans (hj i).symm

theorem box_card (Q : Box P n) : Q.points.card=∏ i, Q.length i := by
  obtain ⟨e⟩ := pointEquiv Q
  simpa only [Fintype.card_pi,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

def around (x : Domain P n) (m : ℕ) (hm : 0 < m) (hP : m ≤ P) : Box P n where
  start i := min (x i).val (P-m)
  length _ := m
  step := 1
  step_pos := zero_lt_one
  length_pos _ := hm
  inside i j := by have := min_le_right (x i).val (P-m); have := j.isLt; simpa using (by omega : min (x i).val (P-m)+j.val<P)

theorem mem_around (x : Domain P n) (m : ℕ) (hm : 0 < m) (hp : m ≤ P) :
    x ∈ (around x m hm hp).points := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun i => ?_⟩
  let a := min (x i).val (P-m)
  have ha : a≤(x i).val := min_le_left _ _
  have hmax := (x i).val_lt
  have hdist : (x i).val-a < m := by dsimp [a]; omega
  exact ⟨⟨(x i).val-a,hdist⟩,by change _ = a+((x i).val-a)*1; omega⟩

noncomputable def constant (y : ZMod P) : Coefficients P n :=
  fun S => if S=∅ then y else 0

omit [NeZero P] in
@[simp] theorem evaluate_constant (y : ZMod P) (x : Domain P n) :
    evaluate (constant y) x=y := by classical simp [evaluate,constant,ite_mul]

/-- A nonempty graph already supplies the full conclusion when one point of
a prescribed-width box suffices for the required fraction. -/
theorem model_from_one {Γ : Finset (Domain P n × ZMod P)} (hΓ : Γ.Nonempty)
    {s : ℝ} (m : ℕ) (hm : 0 < m) (hp : m ≤ P) (hw : (P:ℝ)^s ≤ m)
    (hfrac : s*(m:ℝ)^n ≤ 1) : HasLocalModel Γ s := by
  obtain ⟨⟨x,y⟩,hg⟩ := hΓ
  let Q := around x m hm hp
  have hc : Q.points.card=m^n := by rw [box_card]; simp [Q,around]
  have hx := mem_around x m hm hp
  have hex : (Q.points.filter (fun z => (z,evaluate (constant y) z)∈Γ)).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,by simpa only [evaluate_constant] using hg⟩⟩
  refine ⟨Q,constant y,fun _ => hw,?_⟩
  rw [hc,Nat.cast_pow]
  exact hfrac.trans (by exact_mod_cast hex.card_pos)

/-- The small-width case of Corollary 16.11 needs no structural extraction,
in any dimension. -/
theorem small_width_of_cube (hP : 2 ≤ P) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖≤1) {α : ℝ} (hα : 0<α) (hα1 : α≤1)
    (hbig : α ≤ Erdos138Cube.cube (n+2) f)
    (hw : (P:ℝ)^((α/2)^exponent (n+9)) ≤ 2) :
    HasLocalModel (spectrumGraph n f (α/2)) ((α/2)^exponent (n+9)) := by
  let Γ := spectrumGraph n f (α/2)
  obtain ⟨_,_,hproj⟩ := spectrum_inputs n f hf hα hbig
  have hpos : 0 < ((Γ.image Prod.fst).card:ℝ) :=
    (mul_pos (half_pos hα) (pow_pos (by exact_mod_cast NeZero.pos P : 0<(P:ℝ)) _)).trans_le hproj
  have hΓ := (card_pos.mp (Nat.cast_pos.mp hpos)).of_image
  apply model_from_one hΓ 2 (by decide) hP (by simpa using hw)
  have hle : n ≤ exponent (n+9) := by
    have h1 := Nat.lt_two_pow_self (n:=n+9)
    have h2 := Nat.lt_two_pow_self (n:=2^(n+9))
    dsimp [exponent]
    omega
  have hb : (0:ℝ) ≤ α/2 := by positivity
  have hb2 : α/2 ≤ 1/2 := by linarith
  calc
    _ ≤ (α/2)^n*(2:ℝ)^n := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb (by linarith) hle) (by positivity)
    _ ≤ (1/2:ℝ)^n*2^n := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

end Erdos138BoxGeometry
