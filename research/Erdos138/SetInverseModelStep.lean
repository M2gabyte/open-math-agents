import Erdos138.SetInverseLocalModel
import Erdos138.SetInverseStep
import Erdos138.PolynomialDropDegree

namespace E138

open Finset Polynomial Erdos138Cube Erdos138MultilinearBox Erdos138DensePieceScales
  Erdos138StructuredSpectrum Erdos138LocalSpectrum PolynomialDrop
open scoped BigOperators Classical

local notation "OrdAP" => (fun U : Finset ℕ =>
  ∃ a d l : ℕ, 0 < d ∧ U = image (fun j => a+j*d) (range l))

/-- The precise centered spectral inequality consumed by gowers17_7.
The center is the vector of axis midpoints of the selected odd box. -/
theorem setInverse_centered_energy_of_local_model {P r : ℕ} [Fact P.Prime]
    (hr : 1 ≤ r) (f : ZMod P → ℂ) {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1/2)
    (hlocal : HasLocalModel (spectrumGraph r f (α/2)) ((α/2)^exponent (r+9))) :
    let w := (α/2)^exponent (r+9)
    ∃ (l : ℕ) (d : (ZMod P)ˣ) (c : Coefficients P r) (center : Domain P r),
      let m := 2*l+1
      (m:ℝ) ≤ (P:ℝ)^w ∧ (P:ℝ)^w < (m:ℝ)+2 ∧ m*m ≤ P ∧
      ((α^2/4*w)/(2:ℝ)^r)*(P:ℝ)^2*(m:ℝ)^r ≤ ∑ a ∈ centeredBox r d l,
        ‖ZMod.dft (face univ f (a+center)) (frequency c (a+center))‖^2 := by
  intro w
  obtain ⟨m,q,c,⟨l,rfl⟩,_,hmw,hw',hsmall,hstep,hside,henergy⟩ :=
    setInverse_odd_box_of_local_model hr (Fact.out : P.Prime).one_lt f hα hhalf hlocal
  have hne : (q.step : ZMod P) ≠ 0 := by
    intro h
    have hz : q.step = 0 := by
      simpa only [ZMod.val_natCast_of_lt hstep, ZMod.val_zero] using congrArg ZMod.val h
    exact q.step_pos.ne' hz
  let d := Units.mk0 (q.step : ZMod P) hne
  let center : Domain P r := fun i => (q.start i : ZMod P)+(l : ZMod P)*d
  let sub (x : Domain P r) := x-center
  have hi : Function.Injective sub := fun _ _ he => sub_left_inj.mp he
  have hsub : q.points.image sub ⊆ centeredBox r d l := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    choose j hj using (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _,fun i => ((j i).val : ℤ)-l,fun i => ⟨?_,?_⟩⟩
    · have hx' : x i = (q.start i : ZMod P) + ((j i).val : ZMod P)*d := by
        rw [← ZMod.natCast_zmod_val (x i), hj i, Nat.cast_add, Nat.cast_mul]
        rfl
      change x i - ((q.start i : ZMod P)+(l : ZMod P)*d) = _
      rw [hx',Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      ring
    · have hj' := (j i).isLt.trans_eq (hside i)
      change |((j i).val:ℤ)-(l:ℤ)| ≤ (l:ℤ)
      exact abs_le.mpr (by omega)
  refine ⟨l,d,c,center,hmw,hw',hsmall,henergy.trans ?_⟩
  let V (a : Domain P r) := ‖ZMod.dft (face univ f (a+center)) (frequency c (a+center))‖^2
  calc
    _ = ∑ a ∈ q.points.image sub, V a := by
      rw [sum_image hi.injOn]
      simp only [V,sub,sub_add_cancel,frequency,evaluate]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

private theorem setInverse_characteristic {P k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : 0 < α) (hhalf : α ≤ 1/2) (hbig : 2 < (P:ℝ)^(α^exponent (k+10))) : k < P := by
  let F : ℕ := exponent (k+8)
  let e := α^(8*F^3)
  let u := α^exponent (k+10)
  obtain ⟨_,_,he,h64,_,_,_,_,_,_,hu,hcost,_,_⟩ := setInverse_induction_exponents hk hα hhalf
  change 0 < e at he
  change e ≤ 1/64 at h64
  change u ≤ e^8 at hu
  change e*(12*(k:ℝ)) ≤ 1 at hcost
  have hue : u ≤ e := hu.trans (pow_le_of_le_one he.le (by linarith only [h64]) (by decide))
  have hku : (k:ℝ)*u ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hue (Nat.cast_nonneg (α := ℝ) k),
      hcost,mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) k)]
  by_contra! h
  apply hbig.not_ge
  calc
    _ ≤ ((2:ℝ)^k)^u := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast h.trans (Nat.lt_two_pow_self.le : k ≤ 2^k)) (pow_nonneg hα.le _)
    _ = (2:ℝ)^((k:ℝ)*u) := by rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
    _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hku
    _ = _ := Real.rpow_one _

/-- Assemble §§16–18 from a single published local model. Proposition 17.7
constructs the polynomial twist and balanced AP partition. The only recursive
call is at degree r; the other input is the one-AP statement of Corollary 5.6. -/
theorem setInverse_degree_of_local_model {P r : ℕ} [Fact P.Prime] (hr : 1 ≤ r)
    (f : ZMod P → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1/2)
    (hlocal : HasLocalModel (spectrumGraph r f (α/2)) ((α/2)^exponent (r+9))) :
    let k := r+1
    let w := (α/2)^exponent (r+9)
    let β := α^2/8*w
    let τ := (β/(2:ℝ)^(2*(k+4)^3))/(2*(k:ℝ))
    let s := τ^exponent (k+9)
    let u := α^exponent (k+10)
    let K : ℕ := k.factorial^2 * 2^((k+1)^2)
    2 < (P:ℝ)^u →
    (∀ (p : ℕ) [NeZero p], p.Prime → 2 < (p:ℝ)^s → ∀ h : ZMod p → ℂ,
      (∀ x, ‖h x‖ ≤ 1) → τ < cube k h →
      ∃ R : Finpartition (range p), (∀ U ∈ R.parts, OrdAP U) ∧
        (R.parts.card:ℝ) ≤ (p:ℝ)^(1-s) ∧ s*p ≤ ∑ U ∈ R.parts, ‖∑ x ∈ U, h (x:ZMod p)‖) →
    (∀ q : (ZMod P)[X], q.natDegree ≤ k →
      ∀ U : Finset ℕ, U ⊆ range P → OrdAP U → (2:ℝ)^(2^(40*k^2) : ℕ) < U.card →
      ∀ n : ℕ, n ≤ U.card → (U.card:ℝ)^(1-1/(K:ℝ)) ≤ n →
      ∃ R : Finpartition U, R.parts.card ≤ n ∧ (∀ V ∈ R.parts, OrdAP V) ∧
        ∀ V ∈ R.parts, ∃ b : ZMod P, ∀ x ∈ V, ∃ t : ℤ,
          q.eval (x:ZMod P) = b+(t:ZMod P) ∧ |(t:ℝ)| ≤ P/(U.card:ℝ)^(1/(K:ℝ))) →
    ∃ H : Finpartition (range P), (∀ U ∈ H.parts, OrdAP U) ∧
      (H.parts.card:ℝ) ≤ (P:ℝ)^(1-u) ∧ u*P ≤ ∑ U ∈ H.parts, ‖∑ x ∈ U, f (x:ZMod P)‖ := by
  intro k w β τ s u K hbig ih h56
  have hP : P.Prime := Fact.out
  have hkP : r+1 < P := setInverse_characteristic (k := k) (by dsimp [k]; omega) hα hhalf hbig
  obtain ⟨l,d,c,center,_,hwidth,hsmall,henergy⟩ :=
    setInverse_centered_energy_of_local_model hr f hα hhalf hlocal
  let m := 2*l+1
  let A := (α^2/4*w)/(2:ℝ)^r
  obtain ⟨q,ℓ,M,Q,hq,B,hlower,_⟩ := gowers17_7 (m := m) hr hkP rfl hsmall d c center f (α := A) henergy
  choose a ha using B.progression
  let L (i : Fin M) := (Q i).card
  let R (i : Fin M) := (range (L i)).image (fun j : ℕ => a i+(j:ZMod P)*d)
  have hR (i) : R i = Q i := by simpa only [R,L,mul_comm (d : ZMod P)] using (ha i).symm
  have hlen (i) : ℓ ≤ L i ∧ L i ≤ ℓ+1 ∧ L i*L i ≤ P :=
    ⟨(B.size i).1,(B.size i).2,(Nat.mul_le_mul (B.size_le i) (B.size_le i)).trans hsmall⟩
  have hsep : (Set.univ : Set (Fin M)).PairwiseDisjoint R := by
    intro i _ j _ hij
    change Disjoint (R i) (R j)
    rw [hR,hR]
    exact disjoint_left.mpr fun x hx hy => hij ((B.partition x).unique hx hy)
  have hcover : univ.biUnion R = univ := by
    ext x
    obtain ⟨i,hi,_⟩ := B.partition x
    simp only [mem_univ,iff_true]
    exact mem_biUnion.mpr ⟨i,mem_univ _,(hR i).symm ▸ hi⟩
  have hinj (i : Fin M) : Function.Injective (fun j : Fin (L i) => a i+(j.val:ZMod P)*d) := by
    have H : (R i).card = (range (L i)).card := by rw [hR,card_range]
    have inj := card_image_iff.mp H
    exact fun x y h => Fin.ext (inj (mem_range.mpr x.isLt) (mem_range.mpr y.isLt) h)
  have hbudget : β/(2:ℝ)^(2*(k+3)^3+1) ≤ A/(2:ℝ)^(2*k^3) :=
    setInverse_box_loss_budget r (pow_nonneg (by positivity : 0 ≤ α/2) _)
  have hℓm : (ℓ:ℝ) ≤ m := by exact_mod_cast B.length_le
  have hscore : β/(2:ℝ)^(2*(k+3)^3+1)*M*(ℓ:ℝ)^(k+1) ≤
      ∑ i, supportedCube k (Q i) (fun x => f x*ZMod.stdAddChar (-q.eval x)) := by
    apply le_trans _ hlower
    change _ ≤ A/(2:ℝ)^(2*k^3)*M*(m:ℝ)^(k+1)
    apply mul_le_mul (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓm _) (by positivity)
    dsimp only [A,w]; positivity
  apply setInverse_degree_step hP (k := k) (m := m) (by dsimp [k]; omega) B.length_pos
    (B.length_lower.trans (Nat.mul_le_mul_right ℓ (by dsimp [k]; omega))) hα hhalf
    a (fun _ => (d:ZMod P)) L hlen hinj f hf (fun x => -q.eval x)
    hwidth hbig hsep hcover _ ih
  · simpa only [Polynomial.eval_neg] using h56 (-q) (by simpa using hq)
  · have heq : R = Q := funext hR
    rw [← heq] at hscore
    exact hscore

end E138
