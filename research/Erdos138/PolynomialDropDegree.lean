import Erdos138.PolynomialDrop
import Erdos138.PolynomialDropPartition

open Finset Polynomial Erdos138Cube
open scoped BigOperators Classical

namespace E138.PolynomialDrop

/-- The geometric conclusions of the partition in Proposition 17.7. -/
structure BalancedPartition {P : ℕ} [NeZero P] (k m ℓ M : ℕ)
    (d : (ZMod P)ˣ) (Q : Fin M → Finset (ZMod P)) : Prop where
  length_pos : 0 < ℓ
  count_pos : 0 < M
  length_le : ℓ ≤ m
  length_lower : m ≤ 3*k*ℓ
  partition : ∀ x, ∃! i, x ∈ Q i
  size : ∀ i, ℓ ≤ (Q i).card ∧ (Q i).card ≤ ℓ+1
  size_le : ∀ i, (Q i).card ≤ m
  progression : ∀ i, ∃ b : ZMod P,
    Q i = (range (Q i).card).image (fun j : ℕ => b + d * (j : ZMod P))

theorem BalancedPartition.disjoint_cover {P k m ℓ M : ℕ} [NeZero P] {d : (ZMod P)ˣ}
    {Q : Fin M → Finset (ZMod P)} (h : BalancedPartition k m ℓ M d Q) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint Q ∧ univ.biUnion Q = univ := by
  constructor
  · intro i _ j _ hij
    exact disjoint_left.mpr fun x hxi hxj => hij ((h.partition x).unique hxi hxj)
  · apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i,hi,_⟩ := h.partition x
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩

theorem BalancedPartition.total_card {P k m ℓ M : ℕ} [NeZero P] {d : (ZMod P)ˣ}
    {Q : Fin M → Finset (ZMod P)} (h : BalancedPartition k m ℓ M d Q) :
    (∑ i, (Q i).card) = P := by
  obtain ⟨hd,hu⟩ := h.disjoint_cover
  rw [← card_biUnion (by simpa using hd), hu, card_univ, ZMod.card]

private theorem normalize_drop {k m P M ℓ L : ℕ} (hm : 0 < m) (hP : 0 < P)
    (hM : 0 < M) (hℓ : 0 < ℓ) (hlen : m ≤ 3*k*ℓ) (lo : M*ℓ ≤ P)
    (hL : 3*k*L ≤ 2^((k+1)^3)) {α S : ℝ} (hS : 0 ≤ S)
    (hin : α*(P:ℝ)^2*(m:ℝ)^k ≤ (L:ℝ)^2*M*S) :
    let lower := α / (2:ℝ)^(2*(k+1)^3) * M * (m:ℝ)^(k+2)
    lower ≤ S ∧ (0 < α → lower < S) := by
  intro lower
  let E : ℝ := 2^((k+1)^3)
  have hlt : 3*k*L < 2^((k+1)^3) := hL.lt_of_ne (by
    intro he
    have hd : 3 ∣ 2^((k+1)^3) := by rw [← he]; exact ⟨k*L, by ring⟩
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  have hnat : L*M*m < 2^((k+1)^3)*P := calc
    _ ≤ L*M*(3*k*ℓ) := Nat.mul_le_mul_left _ hlen
    _ = (3*k*L)*(M*ℓ) := by ring
    _ < 2^((k+1)^3)*(M*ℓ) := Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hM hℓ)
    _ ≤ _ := Nat.mul_le_mul_left _ lo
  have hreal : (L:ℝ)*M*m < E*P := by dsimp [E]; exact_mod_cast hnat
  have hsquare : ((L:ℝ)*M*m)^2 < E^2*(P:ℝ)^2 := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ hreal (by positivity) (by decide)
  have hD : 0 < E^2*(P:ℝ)^2 := by dsimp [E]; positivity
  have hscale : (E^2*(P:ℝ)^2)*lower ≤ ((L:ℝ)*M*m)^2*S := calc
    _ = (α*(P:ℝ)^2*(m:ℝ)^k)*(M*(m:ℝ)^2) := by
      dsimp [lower, E]
      rw [show 2*(k+1)^3 = (k+1)^3*2 by omega, pow_mul, pow_add (m:ℝ) k 2]
      field_simp
    _ ≤ ((L:ℝ)^2*M*S)*(M*(m:ℝ)^2) := mul_le_mul_of_nonneg_right hin (by positivity)
    _ = _ := by ring
  refine ⟨(mul_le_mul_iff_of_pos_left hD).mp
    (hscale.trans (mul_le_mul_of_nonneg_right hsquare.le hS)), fun ha => ?_⟩
  have hs : 0 < S := by
    by_contra! hz
    rw [le_antisymm hz hS, mul_zero] at hin
    exact (not_lt_of_ge hin) (by positivity)
  exact (mul_lt_mul_iff_of_pos_left hD).mp (hscale.trans_lt (mul_lt_mul_of_pos_right hsquare hs))

/-- Gowers 2001, Proposition 17.7. The input is the unnormalized Fourier
energy on a translated product of odd-length progressions, with the paper's
squarefree polynomial frequency. The conclusion retains the side length `m`
in the raw cube bound, including the strict inequality for positive `α`. -/
theorem gowers17_7 {P k l m : ℕ} [Fact P.Prime] (hk : 1 ≤ k) (hP : k+1 < P)
    (hm : m = 2*l+1) (hsmall : m*m ≤ P) (d : (ZMod P)ˣ)
    (c : Finset (Fin k) → ZMod P) (r : Fin k → ZMod P) (f : ZMod P → ℂ) {α : ℝ}
    (hin : α*(P:ℝ)^2*(m:ℝ)^k ≤ ∑ a ∈ centeredBox k d l,
      ‖ZMod.dft (face univ f (a+r)) (frequency c (a+r))‖^2) :
    ∃ (q : (ZMod P)[X]) (ℓ M : ℕ) (Q : Fin M → Finset (ZMod P)),
      q.natDegree ≤ k+1 ∧ BalancedPartition k m ℓ M d Q ∧
      let g (x : ZMod P) := f x * ZMod.stdAddChar (-q.eval x)
      let S := ∑ i, supportedCube (k+1) (Q i) g
      let lower := α / (2:ℝ)^(2*(k+1)^3) * M * (m:ℝ)^(k+2)
      lower ≤ S ∧ (0 < α → lower < S) := by
  have hmp : 0 < m := by omega
  obtain ⟨ℓ,M,hℓ,hM,hle,hlen,lo,hi,hmcap⟩ := grid_parameters hk hmp hsmall
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨C,hcard,hzero,hcover⟩ := grid_shape_cover hk lo (hm ▸ hlen) d
  obtain ⟨q,z,hq,hd⟩ := polynomial_drop_of_shapes hP c r f (centeredBox k d l)
    (cellLabel M d) C hzero hcover
  let Q := cellSet d z (M := M)
  have hQ := cellSet_progression lo hi d z
  refine ⟨q,ℓ,M,Q,hq,⟨hℓ,hM,hle,hlen,cellSet_partition d z,
    fun i => ⟨(hQ i).1,(hQ i).2.1⟩,fun i => (hQ i).2.2.1 m hmcap,fun i => (hQ i).2.2.2⟩, ?_⟩
  intro g S lower
  let e := (ZMod.finEquiv M).toEquiv
  have cell_eq (i : Fin M) : supportedCube (k+1) (Q i) g =
      rawCube (k+1) (cut (fun x => cellLabel M d (x+z)) (e i) g) := by
    unfold supportedCube
    congr 1
    funext x
    simp [cut, Q, cellSet, e]
  have heq : S = ∑ t, rawCube (k+1) (cut (fun x => cellLabel M d (x+z)) t g) := by
    dsimp only [S]
    simp_rw [cell_eq]
    exact e.sum_comp (fun t => rawCube (k+1) (cut (fun x => cellLabel M d (x+z)) t g))
  have hS : 0 ≤ S := sum_nonneg fun i _ => rawCube_nonneg k _
  apply normalize_drop hmp (NeZero.pos P) hM hℓ hlen lo hcard hS
  rw [heq]
  simpa only [ZMod.card] using hin.trans hd


end E138.PolynomialDrop
