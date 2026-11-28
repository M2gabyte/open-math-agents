import Erdos138.SetInverseModelStep

namespace E138

open Finset Polynomial Erdos138Cube Erdos138MultilinearBox Erdos138DensePieceScales
  Erdos138LocalSpectrum Erdos138StructuredSpectrum
open scoped BigOperators Classical

local notation "OrdAP" => (fun U : Finset ℕ =>
  ∃ a d l : ℕ, 0 < d ∧ U = image (fun j => a+j*d) (range l))

set_option quotPrecheck false in
local notation "PartitionEstimate" => (fun (P : ℕ) (f : ZMod P → ℂ) (u : ℝ) =>
  ∃ H : Finpartition (range P), (∀ U ∈ Finpartition.parts H, OrdAP U) ∧
    ((card (Finpartition.parts H)):ℝ) ≤ (P:ℝ)^(1-u) ∧
    u*P ≤ ∑ U ∈ Finpartition.parts H, ‖∑ x ∈ U, f (x:ZMod P)‖)

set_option quotPrecheck false in
local notation "PhasePartition" => (fun (P k : ℕ) =>
  let K : ℕ := Nat.factorial k ^ 2 * 2^((k+1)^2)
  ∀ q : (ZMod P)[X], Polynomial.natDegree q ≤ k →
    ∀ U : Finset ℕ, U ⊆ range P → OrdAP U → (2:ℝ)^(2^(40*k^2) : ℕ) < card U →
    ∀ n : ℕ, n ≤ card U → (card U:ℝ)^(1-1/(K:ℝ)) ≤ n →
    ∃ R : Finpartition U, card (Finpartition.parts R) ≤ n ∧
      (∀ V ∈ Finpartition.parts R, OrdAP V) ∧ ∀ V ∈ Finpartition.parts R, ∃ b : ZMod P,
        ∀ x ∈ V, ∃ t : ℤ, Polynomial.eval (x:ZMod P) q = b+(t:ZMod P) ∧
          |(t:ℝ)| ≤ P/(card U:ℝ)^(1/(K:ℝ)))

set_option quotPrecheck false in
local notation "IntervalPhasePartition" => (fun (P k : ℕ) =>
  let K : ℕ := Nat.factorial k ^ 2 * 2^((k+1)^2)
  ∀ q : (ZMod P)[X], Polynomial.natDegree q ≤ k →
    ∀ l : ℕ, l ≤ P → (2:ℝ)^(2^(40*k^2) : ℕ) < (l:ℝ) →
    ∀ n : ℕ, n ≤ l → (l:ℝ)^(1-1/(K:ℝ)) ≤ n →
    ∃ R : Finpartition (range l), card (Finpartition.parts R) ≤ n ∧
      (∀ V ∈ Finpartition.parts R, OrdAP V) ∧ ∀ V ∈ Finpartition.parts R, ∃ b : ZMod P,
        ∀ x ∈ V, ∃ t : ℤ, Polynomial.eval (x:ZMod P) q = b+(t:ZMod P) ∧
          |(t:ℝ)| ≤ P/(l:ℝ)^(1/(K:ℝ)))

private theorem setInverse_linear_phase {P : ℕ} [NeZero P] (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0 < α) (hbig : α ≤ cube 2 f) :
    ∃ q : (ZMod P)[X], q.natDegree ≤ 1 ∧
      α/2*P ≤ ‖∑ x ∈ range P, f (x:ZMod P)*ZMod.stdAddChar (q.eval (x:ZMod P))‖ := by
  obtain ⟨B,φ,hB,hs⟩ := select_derivative_frequencies 0 f hf hα.le hbig
  have hb : 0 < (B.card:ℝ) := (mul_pos (half_pos hα) (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hB
  obtain ⟨h,hh⟩ := card_pos.mp (Nat.cast_pos.mp hb)
  let ξ := φ h
  let q : (ZMod P)[X] := -(X*C ξ)
  have hq (x : ZMod P) : q.eval x = -(x*ξ) := by
    simp only [q,eval_neg,eval_mul,eval_X,eval_C]
  have hface : face univ f h = f := by
    funext x; rw [show (univ : Finset (Fin 0)) = ∅ by rfl,face_empty]
  have hcoef : α/2*P ≤ ‖ZMod.dft f ξ‖ := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos P) : (0:ℝ) < P)).mp
    simpa only [hface,norm_div,Complex.norm_natCast]
      using hs h hh
  have hval : (univ : Finset (ZMod P)).image ZMod.val = range P := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr x.val_lt
    · intro hj
      exact mem_image.mpr ⟨(j:ZMod P),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
  refine ⟨q,?_,?_⟩
  · dsimp only [q]; rw [natDegree_neg]
    exact (natDegree_mul_le ..).trans (by simpa using natDegree_X_le)
  · rw [← hval,sum_image (ZMod.val_injective P).injOn]
    simpa only [ZMod.dft_apply,smul_eq_mul,ZMod.natCast_zmod_val,hq,mul_comm (ZMod.stdAddChar _)]
      using hcoef

private theorem setInverse_partition_of_global_twist {P k : ℕ} [NeZero P] (hk : 1 ≤ k)
    (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1/2)
    (q : (ZMod P)[X]) (hq : q.natDegree ≤ k)
    (htwist : α/2*P ≤ ‖∑ x ∈ range P, f (x:ZMod P)*ZMod.stdAddChar (q.eval (x:ZMod P))‖)
    (hbig : 2 < (P:ℝ)^(α^exponent (k+10))) (h56 : PhasePartition P k) :
    PartitionEstimate P f (α^exponent (k+10)) := by
  let F : ℕ := 2^(2^(k+8))
  let e := α^(8*F^3)
  let u := α^exponent (k+10)
  let w := (α/2)^F
  obtain ⟨_,_,he,h64,_,_,_,hw,hs,_,hu,hcost,hK,hT⟩ := setInverse_induction_exponents hk hα hhalf
  change 0 < e at he
  change e ≤ 1/64 at h64
  change e ≤ w at hw
  change u ≤ e^8 at hu
  have hP : 1 ≤ (P:ℝ) := by exact_mod_cast (NeZero.pos P)
  have hP0 : 0 < (P:ℝ) := zero_lt_one.trans_le hP
  have hw1 : w ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hwidth : (P:ℝ)^w ≤ 12*(k:ℝ)*P := by
    calc
      _ ≤ (P:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hP hw1
      _ ≤ _ := by
        rw [Real.rpow_one]; have hkR : 1 ≤ (k:ℝ) := by exact_mod_cast hk
        nlinarith only [mul_le_mul_of_nonneg_right hkR hP0.le,hP]
  let K : ℕ := k.factorial^2*2^((k+1)^2)
  have hK1 : 1 ≤ (K:ℝ) := by exact_mod_cast (show 0 < K by dsimp [K]; positivity)
  obtain ⟨_,hTX,hZX,hπ,_⟩ := setInverse_length_budget hP hP (Nat.cast_pos.mpr (by omega : 0 < k))
    hK1 he h64 hu hw hs hcost hK hT hwidth hbig
  let B := (P:ℝ)^(e^4)
  let Z := (P:ℝ)^(3*u)
  have hB : 1 ≤ B := Real.one_le_rpow hP (pow_nonneg he.le _)
  have hu0 : 0 ≤ u := pow_nonneg hα.le _
  have hZ : 1 ≤ Z := Real.one_le_rpow hP (by positivity)
  have hue : u ≤ e := hu.trans (pow_le_of_le_one he.le (by linarith only [h64]) (by decide))
  have hcount : B ≤ P/Z := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hZ)).mpr
    dsimp only [B,Z]
    rw [← Real.rpow_add hP0]
    apply (Real.rpow_le_rpow_of_exponent_le hP _).trans_eq (Real.rpow_one _)
    linarith only [pow_le_of_le_one he.le (by linarith only [h64]) (by decide : 4 ≠ 0),hue,h64]
  have heα : e ≤ α/4 := calc
    _ ≤ α^3 := pow_le_pow_of_le_one hα.le (by linarith only [hhalf]) (by
      have : 0 < F^3 := pow_pos (by dsimp [F]; positivity) _
      omega)
    _ ≤ _ := by
      have h2 := pow_le_pow_left₀ hα.le hhalf 2
      nlinarith only [mul_le_mul_of_nonneg_right h2 hα.le]
  let T := Finpartition.indiscrete (show range P ≠ (⊥ : Finset ℕ) by simpa using NeZero.ne P)
  have hTparts : ∀ U ∈ T.parts, OrdAP U := by
    intro U hU
    have : U = range P := mem_singleton.mp hU
    exact ⟨0,1,P,by decide,by simpa using this⟩
  obtain ⟨H,hH,hc,hd⟩ := setInverse_flatten_phase T hTparts (fun x => f (x:ZMod P)) (fun _ => hf _)
    (fun x => q.eval (x:ZMod P)) hK1 hB hZ he.le
    hTX hZX hπ (h56 q hq)
  refine ⟨H,hH,?_,?_⟩
  · have hh : (H.parts.card:ℝ) ≤ B+2*P/Z := by simpa only [T,Finpartition.indiscrete,
      card_singleton,Nat.cast_one,one_mul] using hc
    calc
      _ ≤ P/Z+2*P/Z := hh.trans (add_le_add hcount le_rfl)
      _ = 3*P/Z := by ring
      _ ≤ _ := setInverse_partition_count hP0 hbig
  · simp only [T,Finpartition.indiscrete,sum_singleton] at hd
    linarith only [htwist,hd,mul_le_mul_of_nonneg_right heα hP0.le,
      mul_le_mul_of_nonneg_right hue hP0.le]

/-- Degree one for disk-valued functions, using a single global Fourier coefficient. -/
theorem setInverse_degree_one {P : ℕ} [NeZero P] (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1/2) (hcube : α ≤ cube 2 f)
    (hbig : 2 < (P:ℝ)^(α^exponent 11)) (h56 : IntervalPhasePartition P 1) :
    PartitionEstimate P f (α^exponent 11) := by
  obtain ⟨q,hq,htwist⟩ := setInverse_linear_phase f hf hα hcube
  exact setInverse_partition_of_global_twist le_rfl f hf hα hhalf q hq htwist hbig
    (setInverse_affine_phase_partition h56)

/-- Induct on the degree of a disk-valued function, consuming the §16 box
model only at the parameters of an actual large cube. -/
theorem setInverse_partition_from_local_models (k : ℕ) : 1 ≤ k →
    (∀ r : ℕ, 1 ≤ r → r < k → ∀ (P : ℕ) [Fact P.Prime] (f : ZMod P → ℂ) (α : ℝ),
      (∀ x, ‖f x‖ ≤ 1) → 0 < α → α ≤ 1/2 → α ≤ cube (r+2) f →
      2 < (P:ℝ)^(α^exponent (r+11)) →
      HasLocalModel (spectrumGraph r f (α/2)) ((α/2)^exponent (r+9))) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ (p : ℕ) [Fact p.Prime], IntervalPhasePartition p j) →
    ∀ (P : ℕ) [Fact P.Prime] (f : ZMod P → ℂ) (α : ℝ), (∀ x, ‖f x‖ ≤ 1) →
      0 < α → α ≤ 1/2 → α ≤ cube (k+1) f → 2 < (P:ℝ)^(α^exponent (k+10)) →
      PartitionEstimate P f (α^exponent (k+10)) := by
  induction k with
  | zero => intro hk; omega
  | succ r rec =>
    intro _ boxes carve P inst f α hf hα hhalf hcube hbig
    cases r with
    | zero =>
      exact setInverse_degree_one f hf hα hhalf hcube hbig (carve 1 le_rfl le_rfl P)
    | succ n =>
      have hr : 1 ≤ n+1 := by omega
      have hk : 1 ≤ n+2 := by omega
      have model := boxes (n+1) hr (Nat.lt_succ_self _) P f α hf hα hhalf hcube hbig
      apply setInverse_degree_of_local_model hr f hf hα hhalf model hbig _
        (setInverse_affine_phase_partition (carve (n+2) hk le_rfl P))
      intro p _ hp hpbig g hg hfail
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨_,_,_,_,hτ,hτhalf,_⟩ := setInverse_induction_exponents hk hα hhalf
      exact rec hr (fun j hj hjr => boxes j hj (Nat.lt_succ_of_lt hjr))
        (fun j hj hjr => carve j hj (Nat.le_succ_of_le hjr)) p g _ hg hτ hτhalf hfail.le hpbig

/-- The large-ambient branch of §18 in all positive degrees. The §16 input
is requested only on the actual spectrum graph, with its three checked
certificates. A single extracted graph with a multiplicity-one local cover
suffices at each higher degree. The second input is Corollary 5.6. -/
theorem setInverse_partition_from_single_piece (k : ℕ) : 1 ≤ k →
    (∀ r : ℕ, 1 ≤ r → r < k → ∀ (p : ℕ) [Fact p.Prime] (g : ZMod p → ℂ) (b : ℝ),
      (∀ x, ‖g x‖ ≤ 1) → 0 < b → b ≤ 1/4 →
      let Γ := spectrumGraph r g b
      (Γ.card:ℝ) ≤ b⁻¹^2*(p:ℝ)^r → HasGraphProduct Γ b →
      b*(p:ℝ)^r ≤ ((Γ.image Prod.fst).card:ℝ) → HasLargePiece b Γ) →
    (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ (p : ℕ) [Fact p.Prime], IntervalPhasePartition p j) →
    ∀ (P : ℕ) [Fact P.Prime] (f : ZMod P → ℂ) (α : ℝ), (∀ x, ‖f x‖ ≤ 1) →
      0 < α → α ≤ 1/2 → α ≤ cube (k+1) f → 2 < (P:ℝ)^(α^exponent (k+10)) →
      PartitionEstimate P f (α^exponent (k+10)) := by
  intro hk firstPiece
  refine setInverse_partition_from_local_models k hk ?_
  intro r hr hrk P _ f α hf hα hhalf hcube _
  obtain ⟨hsize,hprod,hproj⟩ := spectrum_inputs r f hf hα hcube
  have piece := firstPiece r hr hrk P f (α/2) hf (half_pos hα)
    (by linarith only [hhalf]) hsize hprod hproj
  exact local_model_of_single_piece (half_pos hα) (by linarith only [hhalf]) _ piece

end E138
