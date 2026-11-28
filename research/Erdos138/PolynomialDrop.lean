import Erdos138.PolynomialDropLocalization
import Erdos138.PolynomialDifference
import Erdos138.SetInverseLocalCells

open Finset Polynomial Erdos138Cube
open scoped BigOperators Classical ComplexConjugate

namespace E138.PolynomialDrop

variable {P k : ℕ} [Fact P.Prime]

def frequency (c : Finset (Fin k) → ZMod P) (h : Fin k → ZMod P) : ZMod P :=
  ∑ A, c A * ∏ j ∈ A, h j

private theorem sum_mapped_subsets {ι κ A : Type*} [AddCommMonoid A] (e : ι ↪ κ)
    (D : Finset ι) (g : Finset κ → A) :
    (∑ T ∈ (D.map e).powerset, g T) = ∑ T ∈ D.powerset, g (T.map e) := by
  classical
  rw [map_eq_image, powerset_image, sum_image (image_injOn_powerset_of_injOn e.injective.injOn)]
  simp only [map_eq_image]

private theorem slopes (hP : k+1 < P) (c : Finset (Fin k) → ZMod P) (r : Fin k → ZMod P) :
    ∃ φ : Finset (Fin k) → (ZMod P)[X], (∀ w, (φ w).natDegree ≤ k+1) ∧
      ∀ a : Fin k → ZMod P, ∃ u, ∀ s, s * frequency c (a+r) =
        (∑ T, (-1 : ZMod P)^T.card * (φ T).eval (s - ∑ j ∈ T, a j)) + u := by
  let e : Fin k ↪ Option (Fin k) := ⟨some, Option.some_injective _⟩
  let S := (univ : Finset (Fin k)).map e
  let cp (T : Finset (Option (Fin k))) := c (T.preimage e e.injective.injOn)
  let lift (a : Fin k → ZMod P) (o : Option (Fin k)) := o.elim 0 a
  have hn : none ∉ S := by simp [S, e]
  have hcard : S.card = k := by simp [S]
  obtain ⟨φ, hd, he⟩ := PolynomialDifference.gowers17_2_vertex_slope S none hn
    (by simpa [hcard] using hP) cp (lift r)
  refine ⟨fun T => φ (T.map e), fun T => by simpa [hcard] using hd (T.map e), fun a => ?_⟩
  obtain ⟨u, hu⟩ := he (lift a)
  refine ⟨u, fun s => ?_⟩
  have hcp (w : Finset (Fin k)) : cp (w.map e) = c w := by
    unfold cp
    rw [preimage_map]
  have hl (b : Fin k → ZMod P) (j : Fin k) : lift b (e j) = b j := rfl
  simpa only [S, sum_mapped_subsets, powerset_univ, hcp, card_map,
    sum_map, prod_map, hl, frequency,
    Pi.add_apply] using hu s

private theorem raw_translate {G : Type*} [Fintype G] [AddCommGroup G] (n : ℕ)
    (f : G → ℂ) (z : G) : rawCube n (fun x => f (x-z)) = rawCube n f := by
  simp only [rawCube, face_translate]
  exact Equiv.sum_comp (Equiv.subRight z) (fun x => ∑ h : Fin n → G, (face univ f h x).re)

private theorem translated_rows (hP : k+1 < P) (c : Finset (Fin k) → ZMod P)
    (r : Fin k → ZMod P) (f : ZMod P → ℂ) :
    ∃ φ : Finset (Fin k) → (ZMod P)[X], (∀ w, (φ w).natDegree ≤ k+1) ∧
      ∀ a, ‖ZMod.dft (face univ f (a+r)) (frequency c (a+r))‖ =
        ‖∑ x, vertices univ (fun T z => f (z - ∑ j ∈ T, r j) *
          ZMod.stdAddChar (-(φ T).eval z)) a x‖ := by
  obtain ⟨φ, hd, he⟩ := slopes hP c r
  refine ⟨φ, hd, fun a => ?_⟩
  obtain ⟨u, hu⟩ := he a
  rw [ZMod.dft_apply]
  conv_rhs => rw [← one_mul ‖_‖, ← AddChar.norm_apply ZMod.stdAddChar (-u), ← norm_mul]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, hu, neg_add, AddChar.map_add_eq_mul, mul_comm _ (ZMod.stdAddChar (-u)),
    mul_assoc]
  apply congrArg (ZMod.stdAddChar (-u) * ·)
  rw [← powerset_univ (α := Fin k), PolynomialDifference.character_of_signed_sum]
  unfold face vertices
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro w _
  simp only [Pi.add_apply, sum_add_distrib, sub_add_eq_sub_sub, alternate]
  by_cases hw : Even w.card <;> simp [hw, mul_comm]

/-- The analytic implication of Proposition 17.7 with the exact pattern loss.
The resulting label function is a single translate of the supplied AP partition. -/
theorem polynomial_drop_of_shapes {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hP : k+1 < P) (c : Finset (Fin k) → ZMod P) (r : Fin k → ZMod P) (f : ZMod P → ℂ)
    (B : Finset (Fin k → ZMod P)) (cell : ZMod P → H) (C : Finset (Finset (Fin k) → H))
    (hc : ∀ p ∈ C, p ∅ = 0) (cover : ∀ a ∈ B, ∀ x, shape cell a x ∈ C) :
    ∃ (q : (ZMod P)[X]) (z : ZMod P), q.natDegree ≤ k+1 ∧
      (∑ a ∈ B, ‖ZMod.dft (face univ f (a+r)) (frequency c (a+r))‖^2) ≤
        (C.card : ℝ)^2 * Fintype.card H *
          ∑ t, rawCube (k+1) (cut (fun x => cell (x+z)) t
            (fun x => f x * ZMod.stdAddChar (-q.eval x))) := by
  obtain ⟨φ, hd, hφ⟩ := translated_rows hP c r f
  let F (w : Finset (Fin k)) (x : ZMod P) :=
    f (x - ∑ j ∈ w, r j) * ZMod.stdAddChar (-(φ w).eval x)
  obtain ⟨η, hη⟩ := localize_select B cell C hc cover F
  let z := ∑ j ∈ η, r j
  let q := taylor z (φ η)
  let g (x : ZMod P) := f x * ZMod.stdAddChar (-q.eval x)
  refine ⟨q, z, by simpa [q, natDegree_taylor] using hd η, ?_⟩
  simp_rw [hφ]
  apply hη.trans_eq
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [← raw_translate (k+1) (cut (fun x => cell (x+z)) t g) z]
  congr 1
  funext x
  simp [cut, g, F, q, z, taylor_eval]


/-- Unnormalized cube sum of the zero extension from a single cell. -/
noncomputable def supportedCube {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (n : ℕ) (Q : Finset G) (g : G → ℂ) : ℝ :=
  rawCube n (fun x => if x ∈ Q then g x else 0)

/-- Convert the Proposition 17.7 lower bound into the energy premise on p. 584. -/
theorem setInverse_energy_of_drop {k M ℓ m : ℕ} {α β S : ℝ} (hβ : 0 ≤ β) (hlen : ℓ ≤ m)
    (budget : β / (2:ℝ)^(2*((k+1)+3)^3+1) ≤ α / (2:ℝ)^(2*(k+1)^3))
    (hdrop : α / (2:ℝ)^(2*(k+1)^3) * M * (m:ℝ)^(k+2) ≤ S) :
    β / (2:ℝ)^(2*((k+1)+3)^3+1) * M * (ℓ:ℝ)^(k+2) ≤ S := by
  have hcoef : 0 ≤ α / (2:ℝ)^(2*(k+1)^3) :=
    (by positivity : 0 ≤ β / (2:ℝ)^(2*((k+1)+3)^3+1)).trans budget
  apply le_trans _ hdrop
  exact mul_le_mul (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hlen) _)
    (by positivity) (mul_nonneg hcoef (Nat.cast_nonneg _))

/-- Input adapter to the cell extraction on p. 584. Here the dimension of the
supported cube supplied to `setInverse_many_local_cubes` is `k+1`. The two
energy parameters may be chosen using `E138.setInverse_box_loss_budget`. -/
theorem setInverse_of_polynomial_drop {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {k M ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hlen : ℓ ≤ m) (Q : Fin M → Finset G)
    (hsize : ∀ i, ℓ ≤ (Q i).card ∧ (Q i).card ≤ ℓ+1)
    (g : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) {α β : ℝ} (hβ : 0 ≤ β)
    (budget : β / (2:ℝ)^(2*((k+1)+3)^3+1) ≤ α / (2:ℝ)^(2*(k+1)^3))
    (hdrop : α / (2:ℝ)^(2*(k+1)^3) * M * (m:ℝ)^(k+2) ≤
      ∑ i, supportedCube (k+1) (Q i) g) :
    let n := k+1
    let S (i : Fin M) := supportedCube n (Q i) g
    let ρ := β / (2:ℝ)^(2*(n+4)^3)
    let I := univ.filter fun i => (2*(n:ℝ))^n * ρ < S i / (ℓ:ℝ)^(n+1)
    2*ρ*M ≤ (I.card : ℝ) ∧
      ρ * (∑ i, ((Q i).card : ℝ)) ≤ ∑ i ∈ I, ((Q i).card : ℝ) ∧
      ∀ i ∈ I, ∀ p : ℝ, 0 < p → p ≤ 2*(n:ℝ)*ℓ → ρ/(2*(n:ℝ)) < S i / p^(n+1) := by
  intro n S ρ I
  have hbound : β / (2:ℝ)^(2*(n+3)^3+1) * M * (ℓ:ℝ)^(n+1) ≤ ∑ i, S i :=
    setInverse_energy_of_drop hβ hlen budget hdrop
  have hex (i : Fin M) : supportedCube n (Q i) g = ∑ x, ∑ h : Fin n → G,
      (∏ w : Finset (Fin n), (if Even w.card then
        (if x - ∑ j ∈ w, h j ∈ Q i then g (x - ∑ j ∈ w, h j) else 0)
        else star (if x - ∑ j ∈ w, h j ∈ Q i then g (x - ∑ j ∈ w, h j) else 0))).re := by
    simp only [supportedCube, rawCube, face, powerset_univ, alternate]
    rfl
  have hcell := E138.setInverse_many_local_cubes (k := n) (by dsimp [n]; omega)
    hℓ Q hsize g hg hβ
  dsimp only at hcell
  dsimp only [S, I]
  simp only [hex] at hbound ⊢
  apply hcell
  simpa only [S, hex] using hbound


end E138.PolynomialDrop
