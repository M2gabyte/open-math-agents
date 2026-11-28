import Erdos138.ComplexCube

open Finset Erdos138Cube
open scoped BigOperators ComplexConjugate Classical

namespace E138.PolynomialDrop

variable {G ι J : Type*} [AddCommGroup G]

noncomputable def vertices (S : Finset ι) (F : Finset ι → G → ℂ) (h : ι → G) (x : G) : ℂ :=
  ∏ T ∈ S.powerset, alternate T.card (F T (x - ∑ j ∈ T, h j))

private theorem alt_succ (n : ℕ) (z : ℂ) : alternate (n+1) z = conj (alternate n z) := by
  by_cases he : Even n <;> simp [alternate, Nat.even_add_one, he]

private theorem vertices_insert [DecidableEq ι] {S : Finset ι} {i : ι} (hi : i ∉ S)
    (F : Finset ι → G → ℂ) (h : ι → G) (x : G) :
    vertices (insert i S) F h x =
      vertices S F h x * conj (vertices S (fun w => F (insert i w)) h (x - h i)) := by
  rw [vertices, prod_powerset_insert hi]
  congr 1
  rw [vertices, map_prod]
  refine prod_congr rfl fun w hw => ?_
  have hj := notMem_mono (mem_powerset.mp hw) hi
  rw [card_insert_of_notMem hj, sum_insert hj, alt_succ,
    show x - (h i + ∑ j ∈ w, h j) = x - h i - ∑ j ∈ w, h j by abel]

private theorem vertices_congr (S : Finset ι) {F K : Finset ι → G → ℂ} {h t : ι → G}
    (hF : ∀ w ⊆ S, F w = K w) (ht : ∀ j ∈ S, h j = t j) (x : G) :
    vertices S F h x = vertices S K t x := by
  unfold vertices
  refine prod_congr rfl fun w hw => ?_
  have hw' := mem_powerset.mp hw
  rw [hF w hw', sum_congr rfl (fun j hj => ht j (hw' hj))]

variable [Fintype G] [Fintype ι] [DecidableEq ι]

/-- Counting measure on all base points and directions. -/
noncomputable def mixed (F : Finset ι → G → ℂ) : ℝ :=
  ∑ h : ι → G, ∑ x, (vertices univ F h x).re

private theorem pair_sum_complex (f g : G → ℂ) :
    (∑ x, ∑ u, f x * conj (g (x-u))) = (∑ x, f x) * conj (∑ x, g x) := by
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact (Equiv.subLeft x).sum_comp (fun z => f x * conj (g z))

private theorem pair_sum (f g : G → ℂ) :
    (∑ x, ∑ u, (f x * conj (g (x-u))).re) = ((∑ x, f x) * conj (∑ x, g x)).re := by
  simpa only [Complex.re_sum] using congrArg Complex.re (pair_sum_complex f g)

private noncomputable def slice (i : ι) (F : Finset ι → G → ℂ)
    (v : {j // j ≠ i} → G) : ℂ :=
  ∑ x, vertices (univ.erase i) F ((Equiv.funSplitAt i G).symm (0,v)) x

private theorem mixed_split (i : ι) (F : Finset ι → G → ℂ) :
    mixed F = ∑ v, (slice i F v * conj (slice i (fun w => F (insert i w)) v)).re := by
  let e := Equiv.funSplitAt i G
  unfold mixed
  rw [← e.symm.sum_comp (fun h => ∑ x, (vertices univ F h x).re), Fintype.sum_prod_type_right]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  unfold slice
  rw [← pair_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  let h := e.symm (u,v)
  have hh : h i = u := congrArg Prod.fst (e.apply_symm_apply (u,v))
  have same (j : ι) (hj : j ∈ univ.erase i) : h j = e.symm (0,v) j := by
    have hj' := ne_of_mem_erase hj
    simp [h, e, Equiv.funSplitAt, Equiv.piSplitAt, hj']
  change (vertices univ F h x).re = _
  nth_rw 1 [← insert_erase (mem_univ i)]
  rw [vertices_insert (notMem_erase i univ), hh,
    vertices_congr _ (fun _ _ => rfl) same, vertices_congr _ (fun _ _ => rfl) same]

private theorem slice_congr (i : ι) {F K : Finset ι → G → ℂ}
    (he : ∀ T, i ∉ T → F T = K T) (v : {j // j ≠ i} → G) :
    slice i F v = slice i K v := by
  apply sum_congr rfl
  exact fun x _ => vertices_congr _ (fun w hw => he w (notMem_mono hw (notMem_erase i univ)))
    (fun _ _ => rfl) x

private theorem reflect_le (i : ι) (F : Finset ι → G → ℂ) :
    2 * mixed F ≤ mixed (fun w => F (w.erase i)) + mixed (fun w => F (insert i w)) := by
  rw [mixed_split i, mixed_split i, mixed_split i, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have h₀ : slice i (fun w => F (w.erase i)) v = slice i F v :=
    slice_congr i (fun w hw => by rw [erase_eq_of_notMem hw]) v
  have h₁ : slice i (fun w => F ((insert i w).erase i)) v = slice i F v :=
    slice_congr i (fun w hw => by rw [erase_insert hw]) v
  rw [h₀, h₁]
  simp only [insert_idem]
  generalize slice i F v = z
  generalize slice i (fun w => F (insert i w)) v = t
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (z.re-t.re), sq_nonneg (z.im-t.im)]

/-- Simultaneous arithmetic-mean form of Gowers–Cauchy–Schwarz: one vertex
works for the sum over all labels, even when their individual maximizers differ. -/
theorem mixed_select [Fintype J] (F : J → Finset ι → G → ℂ) :
    ∃ η : Finset ι, (∑ j, mixed (F j)) ≤ ∑ j, mixed (fun _ : Finset ι => F j η) := by
  classical
  have freeze (S : Finset ι) (A : J → Finset ι → G → ℂ) :
      ∃ η ⊆ S, (∑ j, mixed (A j)) ≤ ∑ j, mixed (fun w => A j ((w \ S) ∪ η)) := by
    induction S using Finset.induction_on generalizing A with
    | empty => exact ⟨∅, by simp, by simp⟩
    | @insert i S hi ih =>
      let A₀ (j : J) (w : Finset ι) := A j (w.erase i)
      let A₁ (j : J) (w : Finset ι) := A j (insert i w)
      have h := sum_le_sum (s := (univ : Finset J)) (fun j _ => reflect_le i (A j))
      rw [← mul_sum, sum_add_distrib] at h
      by_cases hh : (∑ j, mixed (A j)) ≤ ∑ j, mixed (A₀ j)
      · obtain ⟨η, hη, het⟩ := ih A₀
        refine ⟨η, hη.trans (subset_insert ..), (hh.trans het).trans_eq ?_⟩
        have he (w : Finset ι) : ((w \ S) ∪ η).erase i = (w \ insert i S) ∪ η := by
          ext j
          have hn := notMem_mono hη hi
          by_cases hj : j = i <;> simp [hj, hn]
        simp only [A₀, he]
      · have hh' : (∑ j, mixed (A j)) ≤ ∑ j, mixed (A₁ j) := by
          change 2 * (∑ j, mixed (A j)) ≤ (∑ j, mixed (A₀ j)) + ∑ j, mixed (A₁ j) at h
          linarith
        obtain ⟨η, hη, het⟩ := ih A₁
        refine ⟨insert i η, insert_subset_insert _ hη, (hh'.trans het).trans_eq ?_⟩
        have he (w : Finset ι) : insert i ((w \ S) ∪ η) = (w \ insert i S) ∪ insert i η := by
          ext j
          by_cases hj : j = i <;> simp [hj]
        simp only [A₁, he]
  obtain ⟨η, _, hη⟩ := freeze univ F
  exact ⟨η, by simpa [sdiff_eq_empty_iff_subset.mpr (subset_univ _)] using hη⟩

/-- Squared row sums retain positivity when restricted directions are extended. -/
noncomputable def energy (F : Finset ι → G → ℂ) : ℝ :=
  ∑ h : ι → G, ‖∑ x, vertices univ F h x‖ ^ 2

/-- The counting-measure cube in the order used by `setInverse_many_local_cubes`. -/
noncomputable def rawCube (n : ℕ) (g : G → ℂ) : ℝ :=
  ∑ x, ∑ h : Fin n → G, (face univ g h x).re

private def diffFamily (F : Finset ι → G → ℂ) (v : G) (w : Finset ι) (x : G) :=
  F w x * conj (F w (x - v))

omit [Fintype G] [DecidableEq ι] in
private theorem vertices_deriv (F : Finset ι → G → ℂ) (v : G) (h : ι → G) (x : G) :
    vertices univ (diffFamily F v) h x =
      vertices univ F h x * conj (vertices univ F h (x-v)) := by
  unfold vertices
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun w _ => ?_
  by_cases he : Even w.card <;> simp [alternate, he, diffFamily, sub_right_comm]

private theorem energy_eq_mixed (F : Finset ι → G → ℂ) :
    energy F = ∑ v, mixed (diffFamily F v) := by
  unfold energy mixed
  rw [sum_comm (f := fun v h => ∑ x, (vertices univ (diffFamily F v) h x).re)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  simp only [vertices_deriv]
  rw [pair_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem sum_face_eq_energy (n : ℕ) (g : G → ℂ) :
    (∑ x, ∑ h : Fin (n+1) → G, face univ g h x) =
      (energy (fun _ : Finset (Fin n) => g) : ℂ) := by
  rw [energy, Complex.ofReal_sum]
  calc
    _ = ∑ x, ∑ h : Fin n → G, ∑ v : G,
        face univ g h x * conj (face univ g h (x-v)) := by
      refine sum_congr rfl fun x _ => ?_
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => G)).sum_comp, Fintype.sum_prod_type_right]
      simp [Fin.consEquiv, face_cons]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [pair_sum_complex, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl

theorem rawCube_succ (n : ℕ) (g : G → ℂ) :
    rawCube (n+1) g = energy (fun _ : Finset (Fin n) => g) := by
  simpa only [rawCube, Complex.re_sum, Complex.ofReal_re] using
    congrArg Complex.re (sum_face_eq_energy n g)

/-- The full complex sum in the paper equals the real counting-measure cube. -/
theorem sum_face_eq_rawCube (n : ℕ) (g : G → ℂ) :
    (∑ x, ∑ h : Fin (n+1) → G, face univ g h x) = (rawCube (n+1) g : ℂ) := by
  rw [rawCube_succ, sum_face_eq_energy]

theorem rawCube_nonneg (n : ℕ) (g : G → ℂ) : 0 ≤ rawCube (n+1) g := by
  rw [rawCube_succ, energy]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- One vertex controls the total localized energy, with factor one. -/
theorem localized_vertex [Fintype J] (n : ℕ) (F : J → Finset (Fin n) → G → ℂ) :
    ∃ η : Finset (Fin n), (∑ j, energy (F j)) ≤ ∑ j, rawCube (n+1) (F j η) := by
  obtain ⟨η, hη⟩ := mixed_select (fun p : J × G => diffFamily (F p.1) p.2)
  refine ⟨η, ?_⟩
  simp only [Fintype.sum_prod_type] at hη
  simp only [rawCube_succ, energy_eq_mixed]
  exact hη


end E138.PolynomialDrop
