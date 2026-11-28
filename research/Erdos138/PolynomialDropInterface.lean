import Erdos138.PolynomialDropDegree
import Erdos138.SetInverseBoxEnergy

open Finset Polynomial Erdos138Cube
open scoped BigOperators Classical

namespace E138.PolynomialDrop

/-- Reindex an odd box by the same tuple of `Fin m` indices used in
`E138.setInverse_cor16_box_to_prop17`. The equality preserves the Fourier sum exactly. -/
theorem centeredBox_sum {P k l m : ℕ} [NeZero P] {A : Type*} [AddCommMonoid A]
    (hm : m = 2*l+1) (hshort : m ≤ P) (d : (ZMod P)ˣ) (b : Fin k → ZMod P)
    (F : (Fin k → ZMod P) → A) :
    (∑ a ∈ centeredBox k d l, F (a + fun i => b i + (l : ZMod P)*d)) =
      ∑ j : Fin k → Fin m, F (fun i => b i + ((j i).val : ZMod P)*d) := by
  let off (j : Fin k → Fin m) (i : Fin k) : ZMod P := d * (((j i).val : ZMod P) - l)
  have inj : Function.Injective off := by
    intro j j' he
    funext i
    apply Fin.ext
    have hz := congrArg (fun v : ZMod P => (↑d⁻¹ : ZMod P)*v + l) (congrFun he i)
    simp only [off, ← mul_assoc, Units.inv_mul, one_mul, sub_add_cancel] at hz
    simpa only [ZMod.val_natCast_of_lt ((j i).isLt.trans_le hshort),
      ZMod.val_natCast_of_lt ((j' i).isLt.trans_le hshort)] using congrArg ZMod.val hz
  have hs : centeredBox k d l = univ.image off := by
    ext a
    constructor
    · intro ha
      obtain ⟨v,hv⟩ := (mem_filter.mp ha).2
      have hb i := abs_le.mp (hv i).2
      let j (i : Fin k) : Fin m := ⟨(v i + l).toNat, by have := hb i; omega⟩
      refine mem_image.mpr ⟨j, mem_univ _, funext fun i => ?_⟩
      have hz : ((j i).val : ℤ) = v i + l := Int.toNat_of_nonneg (by have := hb i; omega)
      have he := congrArg (Int.cast (R := ZMod P)) hz
      push_cast at he
      simp only [off, he, add_sub_cancel_right, (hv i).1]
    · intro ha
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun i => ((j i).val : ℤ)-l, fun i => ⟨by simp [off], ?_⟩⟩
      change |((j i).val : ℤ)-(l : ℤ)| ≤ l
      rw [abs_le]
      have := (j i).isLt
      omega
  rw [hs, sum_image inj.injOn]
  refine sum_congr rfl fun j _ => congrArg F (funext fun i => ?_)
  simp only [off, Pi.add_apply]
  ring

/-- Express the checked partition in the AP parameterization used in
`SetInverseStep.lean`, including injectivity, the short-cell square bound,
pairwise disjointness and the finite union. -/
theorem BalancedPartition.setInverse_data {P k m ℓ M : ℕ} [NeZero P] {d : (ZMod P)ˣ}
    {Q : Fin M → Finset (ZMod P)} (h : BalancedPartition k m ℓ M d Q) (hsmall : m*m ≤ P) :
    ∃ b : Fin M → ZMod P,
      (∀ i, Q i = (range (Q i).card).image (fun j : ℕ => b i + (j : ZMod P)*d)) ∧
      (∀ i, ℓ ≤ (Q i).card ∧ (Q i).card ≤ ℓ+1 ∧ (Q i).card*(Q i).card ≤ P) ∧
      (∀ i, Function.Injective (fun j : Fin (Q i).card => b i + (j.val : ZMod P)*d)) ∧
      (Set.univ : Set (Fin M)).PairwiseDisjoint Q ∧ univ.biUnion Q = univ := by
  choose b hb using h.progression
  refine ⟨b,fun i => by simpa only [mul_comm (↑d : ZMod P)] using hb i,
    fun i => ⟨(h.size i).1,(h.size i).2,(Nat.mul_le_mul (h.size_le i) (h.size_le i)).trans hsmall⟩,
    ?_, h.disjoint_cover⟩
  intro i j j' he
  apply Fin.ext
  have hc : (Q i).card ≤ P := by simpa using (Q i).card_le_univ
  have hz := congrArg (fun v : ZMod P => (v-b i)*(↑d⁻¹ : ZMod P)) he
  simp only [add_sub_cancel_left, mul_assoc, Units.mul_inv, mul_one] at hz
  simpa only [ZMod.val_natCast_of_lt (j.isLt.trans_le hc),
    ZMod.val_natCast_of_lt (j'.isLt.trans_le hc)] using congrArg ZMod.val hz

/-- Compose the degree drop with p. 584 at the actual parameters from the odd
subbox. One polynomial, partition and set of good cells work simultaneously. -/
theorem gowers17_7_local_cells {P k l m : ℕ} [Fact P.Prime] (hk : 1 ≤ k) (hP : k+1 < P)
    (hm : m = 2*l+1) (hsmall : m*m ≤ P) (d : (ZMod P)ˣ)
    (c : Finset (Fin k) → ZMod P) (b : Fin k → ZMod P) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) {α w : ℝ} (hw : 0 ≤ w)
    (hin : ((α^2/4*w)/(2:ℝ)^k)*(P:ℝ)^2*(m:ℝ)^k ≤ ∑ j : Fin k → Fin m,
      let x i := b i + ((j i).val : ZMod P)*d
      ‖ZMod.dft (face univ f x) (frequency c x)‖^2) :
    ∃ (q : (ZMod P)[X]) (ℓ M : ℕ) (Q : Fin M → Finset (ZMod P)),
      q.natDegree ≤ k+1 ∧ BalancedPartition k m ℓ M d Q ∧
      let n := k+1
      let β := α^2/8*w
      let g (x : ZMod P) := f x * ZMod.stdAddChar (-q.eval x)
      let S (i : Fin M) := supportedCube n (Q i) g
      let ρ := β / (2:ℝ)^(2*(n+4)^3)
      let I := univ.filter fun i => (2*(n:ℝ))^n * ρ < S i / (ℓ:ℝ)^(n+1)
      β / (2:ℝ)^(2*(n+3)^3+1) * M * (ℓ:ℝ)^(n+1) ≤ ∑ i, S i ∧
      2*ρ*M ≤ (I.card : ℝ) ∧
      ρ * (∑ i, ((Q i).card : ℝ)) ≤ ∑ i ∈ I, ((Q i).card : ℝ) ∧
      ∀ i ∈ I, ∀ p : ℝ, 0 < p → p ≤ 2*(n:ℝ)*ℓ → ρ/(2*(n:ℝ)) < S i / p^(n+1) := by
  let r (i : Fin k) := b i + (l : ZMod P)*d
  let γ := (α^2/4*w)/(2:ℝ)^k
  have hmP : m ≤ P := (Nat.le_mul_of_pos_left m (by omega)).trans hsmall
  have he := centeredBox_sum hm hmP d b (fun x => ‖ZMod.dft (face univ f x) (frequency c x)‖^2)
  obtain ⟨q,ℓ,M,Q,hq,hQ,hraw,_⟩ := gowers17_7 hk hP hm hsmall d c r f (hin.trans_eq he.symm)
  refine ⟨q,ℓ,M,Q,hq,hQ,?_⟩
  intro n β g S ρ I
  have hg (x) : ‖g x‖ ≤ 1 := by simpa [g, norm_mul] using hf x
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have budget : β / (2:ℝ)^(2*(n+3)^3+1) ≤ γ / (2:ℝ)^(2*n^3) :=
    E138.setInverse_box_loss_budget k hw
  exact ⟨setInverse_energy_of_drop hβ hQ.length_le budget hraw,
    setInverse_of_polynomial_drop hQ.length_pos hQ.length_le Q hQ.size g hg hβ budget hraw⟩


end E138.PolynomialDrop
