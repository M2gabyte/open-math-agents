import Mathlib

/- Unnormalized supported complex cube sums depend only on the additive
quadruples among the support coordinates. This gives the local copy in §17. -/

namespace E138

open Finset
open scoped Classical BigOperators ComplexConjugate

/-- Reindex the nonvanishing cubes by their support labels. The displayed
four-term equations express that every edge in direction `i` has the same
displacement as the edge at the base point. -/
private theorem cube_sum_by_labels {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (k : ℕ) (e : ι → G) (he : Function.Injective e) (g : G → ℂ)
    (hs : ∀ x, x ∉ Set.range e → g x = 0) :
    (∑ x : G, ∑ h : Fin k → G, ∏ w : Finset (Fin k),
      (if Even w.card then g (x-∑ i ∈ w, h i) else conj (g (x-∑ i ∈ w, h i)))) =
    ∑ v : Finset (Fin k) → ι with (∀ w i, i ∉ w →
      e (v (insert i w)) + e (v ∅) = e (v w) + e (v {i})),
      ∏ w : Finset (Fin k), (if Even w.card then g (e (v w)) else conj (g (e (v w)))) := by
  classical
  let vertex (u : G × (Fin k → G)) (w : Finset (Fin k)) := u.1 - ∑ i ∈ w, u.2 i
  let weight (w : Finset (Fin k)) (x : G) := if Even w.card then g x else conj (g x)
  let good := univ.filter fun u : G × (Fin k → G) => ∀ w, vertex u w ∈ Set.range e
  let fits (v : Finset (Fin k) → ι) := ∀ w i, i ∉ w →
    e (v (insert i w)) + e (v ∅) = e (v w) + e (v {i})
  let enc (v : Finset (Fin k) → ι) : G × (Fin k → G) := (e (v ∅), fun i => e (v ∅)-e (v {i}))
  have decode (v) (hv : fits v) (w) : vertex (enc v) w = e (v w) := by
    induction w using Finset.induction_on with
    | empty => simp [vertex, enc]
    | @insert i w hi ih =>
      have hface := hv w i hi
      calc
        _ = vertex (enc v) w - (e (v ∅)-e (v {i})) := by
          simp only [vertex, enc, sum_insert hi]; abel
        _ = e (v (insert i w)) := by
          rw [ih]
          apply add_right_cancel (b := e (v ∅))
          rw [hface]
          abel
  calc
    _ = ∑ u : G × (Fin k → G), ∏ w, weight w (vertex u w) :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ u ∈ good, ∏ w, weight w (vertex u w) := by
      symm
      refine sum_subset (subset_univ _) fun u _ hu => ?_
      obtain ⟨w, hw⟩ : ∃ w, vertex u w ∉ Set.range e := by simpa [good] using hu
      apply prod_eq_zero (mem_univ w)
      simp [weight, hs _ hw]
    _ = _ := by
      symm
      apply sum_bij (fun v _ => enc v)
      · intro v hv
        exact mem_filter.mpr ⟨mem_univ _, fun w => ⟨v w, (decode v (mem_filter.mp hv).2 w).symm⟩⟩
      · intro v hv v' hv' hh
        funext w
        apply he
        rw [← decode v (mem_filter.mp hv).2, ← decode v' (mem_filter.mp hv').2, hh]
      · intro u hu
        choose v hv using (mem_filter.mp hu).2
        refine ⟨v, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · intro w i hi
          simp only [hv, vertex, sum_insert hi, sum_empty, sum_singleton, sub_zero]
          abel
        · apply Prod.ext
          · simp [enc, hv, vertex]
          · funext i
            simp [enc, hv, vertex]
      · intro v hv
        exact prod_congr rfl fun w _ => congrArg (weight w) (decode v (mem_filter.mp hv).2 w).symm

/-- A common labelling which preserves and reflects equality of two-term sums
gives identical unnormalized supported cube sums, in every dimension. -/
theorem freiman_copy_cube_sum {G H ι : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [Fintype ι] (k : ℕ) (e : ι → G) (e' : ι → H)
    (he : Function.Injective e) (he' : Function.Injective e')
    (hfour : ∀ a b c d, e a + e b = e c + e d ↔ e' a + e' b = e' c + e' d)
    (g : G → ℂ) (f : H → ℂ) (hg : ∀ x, x ∉ Set.range e → g x = 0)
    (hf : ∀ x, x ∉ Set.range e' → f x = 0) (heq : ∀ i, g (e i) = f (e' i)) :
    (∑ x : G, ∑ h : Fin k → G, ∏ w : Finset (Fin k),
      (if Even w.card then g (x-∑ i ∈ w, h i) else conj (g (x-∑ i ∈ w, h i)))) =
    (∑ x : H, ∑ h : Fin k → H, ∏ w : Finset (Fin k),
      (if Even w.card then f (x-∑ i ∈ w, h i) else conj (f (x-∑ i ∈ w, h i)))) := by
  rw [cube_sum_by_labels k e he g hg, cube_sum_by_labels k e' he' f hf]
  simp_rw [hfour, heq]

private lemma short_pair_sum {n l : ℕ} (hn : 2*(l-1) < n) (i j u v : Fin l) :
    ((i.val + j.val : ℕ) : ZMod n) = ((u.val + v.val : ℕ) : ZMod n) ↔
      i.val + j.val = u.val + v.val := by
  constructor
  · intro h
    have hlt (x y : Fin l) : x.val + y.val < n := by
      have := x.isLt; have := y.isLt; omega
    simpa only [ZMod.val_natCast_of_lt (hlt i j), ZMod.val_natCast_of_lt (hlt u v)]
      using congrArg ZMod.val h
  · exact congrArg (fun t : ℕ => (t : ZMod n))

/-- For a prime source, the §17 size condition puts the coordinate pair sums
below the period of the step. A constant progression has at most one index. -/
theorem modular_cell_period {P l : ℕ} (hP : P.Prime) (hshort : 2*(l-1) < P)
    (a d : ZMod P) (hinj : Function.Injective (fun i : Fin l => a + (i.val : ZMod P)*d))
    : 2*(l-1) < addOrderOf d := by
  let _ : Fact P.Prime := ⟨hP⟩
  by_cases hd : d = 0
  · have hl : l ≤ 1 := by
      by_contra! hh
      have heq : (⟨0,by omega⟩ : Fin l) = ⟨1,hh⟩ := hinj (by simp [hd])
      exact Nat.zero_ne_one (congrArg Fin.val heq)
    rw [hd, addOrderOf_zero]
    omega
  · have horder : addOrderOf d = P := addOrderOf_eq_prime (by simp [nsmul_eq_mul]) hd
    rwa [horder]

/-- Below the period of the modular step, equality of coordinate pair sums is
reflected exactly, including when the source modulus is composite. -/
theorem modular_cell_pair_sums {P l : ℕ} (a d : ZMod P)
    (hperiod : 2*(l-1) < addOrderOf d) (i j u v : Fin l) :
    (a+(i.val : ZMod P)*d) + (a+(j.val : ZMod P)*d) =
      (a+(u.val : ZMod P)*d) + (a+(v.val : ZMod P)*d) ↔ i.val+j.val = u.val+v.val := by
  have pair (x y : Fin l) : (a+(x.val : ZMod P)*d) + (a+(y.val : ZMod P)*d) =
      a+a+(x.val+y.val) • d := by rw [nsmul_eq_mul, Nat.cast_add]; ring
  rw [pair, pair, add_right_inj]
  constructor
  · intro h
    have hlt (x y : Fin l) : x.val+y.val < addOrderOf d := by
      have := x.isLt; have := y.isLt; omega
    exact nsmul_injOn_Iio_addOrderOf (x := d) (hlt i j) (hlt u v) h
  · intro h
    rw [h]

/-- The exact §17 cube copy with explicit zero extensions. The source period
and the target modulus exceed the largest sum of two interval coordinates. -/
theorem modular_copy_cube_sum {P p l : ℕ} [NeZero P] [NeZero p] (k : ℕ) (a d : ZMod P)
    (hperiod : 2*(l-1) < addOrderOf d) (hp : 2*(l-1) < p)
    (hinj : Function.Injective (fun i : Fin l => a + (i.val : ZMod P)*d)) (g : ZMod P → ℂ) :
    let Q := (range l).image (fun j : ℕ => a + (j : ZMod P)*d)
    let F (x : ZMod P) := if x ∈ Q then g x else 0
    let f (z : ZMod p) := if z.val < l then g (a + (z.val : ZMod P)*d) else 0
    (∑ x : ZMod P, ∑ h : Fin k → ZMod P, ∏ w : Finset (Fin k),
      (if Even w.card then F (x-∑ i ∈ w, h i) else conj (F (x-∑ i ∈ w, h i)))) =
    (∑ z : ZMod p, ∑ h : Fin k → ZMod p, ∏ w : Finset (Fin k),
      (if Even w.card then f (z-∑ i ∈ w, h i) else conj (f (z-∑ i ∈ w, h i)))) := by
  classical
  intro Q F f
  let e (i : Fin l) := a + (i.val : ZMod P)*d
  let e' (i : Fin l) := (i.val : ZMod p)
  have hlp : l ≤ p := by omega
  have hval (i : Fin l) : (e' i).val = i.val := ZMod.val_natCast_of_lt (i.isLt.trans_le hlp)
  have hQ (x) : x ∈ Q ↔ x ∈ Set.range e := by
    constructor
    · intro hx
      obtain ⟨j,hj,h⟩ := mem_image.mp hx
      exact ⟨⟨j,mem_range.mp hj⟩, h⟩
    · rintro ⟨i, rfl⟩
      exact mem_image.mpr ⟨i.val, mem_range.mpr i.isLt, rfl⟩
  apply freiman_copy_cube_sum k e e' hinj
  · intro i j h
    exact Fin.ext (by simpa only [hval] using congrArg ZMod.val h)
  · intro i j u v
    refine (modular_cell_pair_sums a d hperiod i j u v).trans ?_
    simpa only [e', Nat.cast_add] using (short_pair_sum hp i j u v).symm
  · exact fun x hx => if_neg (fun hh => hx ((hQ x).mp hh))
  · intro z hz
    apply if_neg
    exact fun h => hz ⟨⟨z.val,h⟩, ZMod.natCast_zmod_val z⟩
  · intro i
    have hmem := (hQ (e i)).mpr ⟨i,rfl⟩
    simp only [F, if_pos hmem, f, hval, if_pos i.isLt, e]

/-- Bertrand supplies a single target for cells of lengths `l` and `l+1`:
even two coordinates from the longer cell sum to at most `2*l < p`. -/
theorem modular_copy_prime {k l : ℕ} (hk : 2 ≤ k) (hl : 0 < l) :
    ∃ p : ℕ, p.Prime ∧ k*l < p ∧ p < 2*(k*l) ∧ 2*l < p := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (k*l) (by positivity)
  have hkl : 2 ≤ k*l := hk.trans (Nat.le_mul_of_pos_right k hl)
  have hne : p ≠ 2*(k*l) := by
    intro heq
    have hd := (Nat.dvd_prime hp).mp (show 2 ∣ p from ⟨k*l,heq⟩)
    omega
  exact ⟨p, hp, hlo, lt_of_le_of_ne hhi hne, (Nat.mul_le_mul_right l hk).trans_lt hlo⟩

/-- The square-root bound on a §17 cell suffices on the source side. -/
theorem modular_copy_short_of_sq_le {l P : ℕ} (hP : 0 < P) (hsmall : l*l ≤ P) :
    2*(l-1) < P := by
  cases l with
  | zero => simpa using hP
  | succ n =>
    simp only [Nat.add_one_sub_one]
    nlinarith

/-- A single prime in the §18 size window works simultaneously for all cells
of length at most `l+1` obeying the source pair-sum bound, all complex functions,
and all cube orders. Taking real parts gives the statistic in the degree induction. -/
theorem exists_prime_modular_copy {P k l : ℕ} [NeZero P] (hP : P.Prime)
    (hk : 2 ≤ k) (hl : 0 < l) :
    ∃ (p : ℕ) (hp : p.Prime),
      let _ : NeZero p := ⟨hp.ne_zero⟩
      k*l < p ∧ p < 2*(k*l) ∧ ∀ m ≤ l+1, 2*(m-1) < P → ∀ (a d : ZMod P),
        Function.Injective (fun i : Fin m => a + (i.val : ZMod P)*d) → ∀ (s : ℕ) (g : ZMod P → ℂ),
        let Q := (range m).image (fun j : ℕ => a + (j : ZMod P)*d)
        let F (x : ZMod P) := if x ∈ Q then g x else 0
        let f (z : ZMod p) := if z.val < m then g (a + (z.val : ZMod P)*d) else 0
        (∑ x : ZMod P, ∑ h : Fin s → ZMod P, (∏ w : Finset (Fin s),
          (if Even w.card then F (x-∑ i ∈ w, h i) else conj (F (x-∑ i ∈ w, h i)))).re) =
        (∑ z : ZMod p, ∑ h : Fin s → ZMod p, (∏ w : Finset (Fin s),
          (if Even w.card then f (z-∑ i ∈ w, h i) else conj (f (z-∑ i ∈ w, h i)))).re) := by
  obtain ⟨p,hp,lo,hi,hn⟩ := modular_copy_prime hk hl
  refine ⟨p,hp,lo,hi,?_⟩
  intro m hm hshort a d hinj s g
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hperiod := modular_cell_period hP hshort a d hinj
  have htarget : 2*(m-1) < p := by omega
  simpa only [Complex.re_sum] using congrArg Complex.re
    (modular_copy_cube_sum s a d hperiod htarget hinj g)

set_option maxRecDepth 12000 in
/-- An injectively parameterized four-point interval can have extra supported
parallelograms in its source group. Here `11` is in the prime window for `k = 2`. -/
theorem modular_copy_wrap_example :
    (∑ x : ZMod 5, ∑ u : ZMod 5, ∑ v : ZMod 5, if
      x.val < 4 ∧ (x-u).val < 4 ∧ (x-v).val < 4 ∧ (x-u-v).val < 4
      then (1 : ℕ) else 0) = 52 ∧
    (∑ x : ZMod 11, ∑ u : ZMod 11, ∑ v : ZMod 11, if
      x.val < 4 ∧ (x-u).val < 4 ∧ (x-v).val < 4 ∧ (x-u-v).val < 4
      then (1 : ℕ) else 0) = 44 := by decide

end E138
