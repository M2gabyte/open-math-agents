import Mathlib

open Finset Polynomial
open scoped BigOperators

namespace E138.PolynomialDifference

variable {ι V R : Type*} [AddCommGroup V] [CommRing R]

/-- Gowers's backward differences, with a separate step for each index of `S`. -/
def mixedDifference (S : Finset ι) (h : ι → V) (f : V → R) (s : V) : R :=
  ∑ T ∈ S.powerset, (-1 : R) ^ T.card * f (s - ∑ i ∈ T, h i)

@[simp] theorem mixedDifference_empty (h : ι → V) (f : V → R) (s : V) :
    mixedDifference ∅ h f s = f s := by simp [mixedDifference]

theorem mixedDifference_insert [DecidableEq ι] {i : ι} {S : Finset ι} (hi : i ∉ S)
    (h : ι → V) (f : V → R) (s : V) :
    mixedDifference (insert i S) h f s =
      mixedDifference S h (fun x => f x - f (x - h i)) s := by
  unfold mixedDifference
  rw [sum_powerset_insert hi]
  simp only [mul_sub, sum_sub_distrib]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hiT := notMem_mono (mem_powerset.mp hT) hi
  rw [card_insert_of_notMem hiT, sum_insert hiT, pow_succ]
  simp only [mul_neg_one, neg_mul]
  congr 3
  abel

private theorem step_degree {q : R[X]} {n : ℕ} (hq : q.natDegree ≤ n + 1) (u : R) :
    (q - taylor (-u) q).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  by_cases hjq : j = q.natDegree
  · rw [hjq, coeff_taylor_natDegree, coeff_natDegree, sub_self]
  · have hlt : q.natDegree < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt, coeff_eq_zero_of_natDegree_lt, sub_zero]
    rwa [natDegree_taylor]

private theorem step_coeff {q : R[X]} {n : ℕ} (hq : q.natDegree ≤ n + 1) (u : R) :
    (q - taylor (-u) q).coeff n = (n + 1 : R) * u * q.coeff (n + 1) := by
  have hle := natDegree_hasseDeriv_le q n
  have hdeg : (hasseDeriv n q).natDegree < 2 := by omega
  rw [coeff_sub, taylor_coeff, eval_eq_sum_range' hdeg]
  simp [sum_range_succ, hasseDeriv_coeff, Nat.add_comm 1 n,
    Nat.choose_succ_self_right]
  ring

/-- With `r = S.card`, mixed differences lower degree from at most `d+r` to at
most `d`. Their coefficient in degree `d` is the original coefficient times
`(d+1) ⋯ (d+r)` and the product of the steps. This also holds over rings with
zero divisors and when a step vanishes. -/
theorem mixedDifference_polynomial (S : Finset ι) (h : ι → R) (q : R[X]) (d : ℕ)
    (hq : q.natDegree ≤ d + S.card) :
    ∃ p : R[X], p.natDegree ≤ d ∧
      p.coeff d = q.coeff (d + S.card) * ((d + 1).ascFactorial S.card : R) *
        ∏ i ∈ S, h i ∧
      ∀ s, mixedDifference S h q.eval s = p.eval s := by
  classical
  induction S using Finset.induction_on generalizing q with
  | empty => exact ⟨q, by simpa using hq, by simp, by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, ← Nat.add_assoc] at hq
    obtain ⟨p, hp, hc, he⟩ := ih (q - taylor (-(h i)) q) (step_degree hq (h i))
    refine ⟨p, hp, ?_, ?_⟩
    · rw [hc, step_coeff hq, card_insert_of_notMem hi, prod_insert hi,
        Nat.ascFactorial_succ, Nat.cast_mul, ← Nat.add_assoc]
      push_cast
      ring
    · intro s
      rw [mixedDifference_insert hi, ← he]
      congr 1
      funext z
      rw [eval_sub, taylor_eval, sub_eq_add_neg z]

/-- The top mixed difference of any polynomial of degree at most the cube dimension. -/
theorem mixedDifference_eq_coeff (S : Finset ι) (h : ι → R) (q : R[X])
    (hq : q.natDegree ≤ S.card) (s : R) :
    mixedDifference S h q.eval s = q.coeff S.card * (S.card.factorial : R) *
      ∏ i ∈ S, h i := by
  obtain ⟨p, hp, hc, he⟩ := mixedDifference_polynomial S h q 0 (by simpa using hq)
  rw [he, eq_C_of_natDegree_le_zero hp, eval_C]
  simpa using hc

theorem mixedDifference_eq_zero (S : Finset ι) (h : ι → R) (q : R[X])
    (hq : q.natDegree < S.card) (s : R) : mixedDifference S h q.eval s = 0 := by
  rw [mixedDifference_eq_coeff S h q hq.le, coeff_eq_zero_of_natDegree_lt hq]
  simp

/-- The signed polarization of a monomial in arbitrary distinct or repeated directions. -/
theorem mixedDifference_monomial (S : Finset ι) (h : ι → R) (c s : R) :
    mixedDifference S h (fun x => c * x ^ S.card) s =
      c * (S.card.factorial : R) * ∏ i ∈ S, h i := by
  simpa [eval_monomial] using
    mixedDifference_eq_coeff S h (monomial S.card c) (natDegree_monomial_le c) s

/-- Collecting the vertices with the same number of equal steps gives the
usual binomial signs for the backward difference. -/
theorem binomial_monomial (d : ℕ) (u c s : R) :
    (∑ j ∈ range (d + 1), (d.choose j : R) * (-1 : R) ^ j *
      (c * (s - j • u) ^ d)) = c * (d.factorial : R) * u ^ d := by
  have hm := mixedDifference_monomial (univ : Finset (Fin d)) (fun _ => u) c s
  simp only [mixedDifference, card_univ, Fintype.card_fin, sum_const, prod_const] at hm
  rw [sum_powerset] at hm
  simp only [card_univ, Fintype.card_fin] at hm
  rw [← hm]
  refine sum_congr rfl fun j _ => ?_
  simpa only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc] using
    (sum_powersetCard j (univ : Finset (Fin d))
      (fun t => (-1 : R) ^ t * (c * (s - t • u) ^ d))).symm

private theorem mixedDifference_translate (S : Finset ι) (h : ι → V) (f : V → R)
    (s u : V) : mixedDifference S h (fun x => f (x + u)) s =
      mixedDifference S h f (s + u) := by
  unfold mixedDifference
  refine sum_congr rfl fun T _ => ?_
  apply congrArg ((-1 : R) ^ T.card * ·)
  apply congrArg f
  abel

/-- Mathlib's iterated forward difference, written as a translated backward cube. -/
theorem fwdDiff_iter_eq_mixedDifference (S : Finset ι) (u : V) (f : V → R) (s : V) :
    ((fwdDiff u)^[S.card] f) s = mixedDifference S (fun _ => u) f (s + S.card • u) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi, Function.iterate_succ_apply, ih, mixedDifference_insert hi]
    have he : fwdDiff u f = fun x => (fun y => f y - f (y - u)) (x + u) := by
      funext x
      simp [fwdDiff]
    rw [he, mixedDifference_translate S (fun _ => u) (fun y => f y - f (y - u)) _ u,
      succ_nsmul, add_assoc]

theorem fwdDiff_iter_monomial (d : ℕ) (u c s : R) :
    ((fwdDiff u)^[d] (fun x => c * x ^ d)) s = c * (d.factorial : R) * u ^ d := by
  have hb := fwdDiff_iter_eq_mixedDifference (univ : Finset (Fin d)) u (fun x => c * x ^ d) s
  have hm := mixedDifference_monomial (univ : Finset (Fin d)) (fun _ => u) c (s + d • u)
  simp only [card_univ, Fintype.card_fin, prod_const] at hb hm
  exact hb.trans hm

section Polarization

variable {k : ℕ} [Module R V]

private def cornerVector (s : V) (h : Fin k → V) (T : Finset (Fin k)) :
    Option (Fin k) → V
  | none => s
  | some j => if j ∈ T then -h j else 0

private theorem sum_cornerVector (s : V) (h : Fin k → V) (T : Finset (Fin k)) :
    ∑ j, cornerVector s h T j = s - ∑ i ∈ T, h i := by
  rw [Fintype.sum_option]
  simp [cornerVector, sub_eq_add_neg]

private def somePerm (k : ℕ) : Equiv.Perm (Fin k) ↪ (Fin k → Option (Fin k)) where
  toFun e i := some (e i)
  inj' := by
    intro e e' he
    exact Equiv.ext fun i => Option.some.inj (congrFun he i)

private theorem somePerm_apply (e : Equiv.Perm (Fin k)) (i : Fin k) :
    somePerm k e i = some (e i) := rfl

private theorem missing_direction (f : Fin k → Option (Fin k))
    (hf : f ∉ univ.map (somePerm k)) : ∃ j, ∀ i, f i ≠ some j := by
  classical
  by_contra! hn
  choose g hg using hn
  have hinj : Function.Injective g := by
    intro i j hij
    exact Option.some.inj ((hg i).symm.trans ((congrArg f hij).trans (hg j)))
  let e := Equiv.ofBijective g hinj.bijective_of_finite
  apply hf
  refine mem_map.mpr ⟨e.symm, mem_univ _, funext fun i => ?_⟩
  have he : g (e.symm i) = i := e.apply_symm_apply i
  exact (hg (e.symm i)).symm.trans (congrArg f he)

private theorem cancel_unused_direction {S : Finset (Fin k)} {j : Fin k} (hj : j ∈ S)
    (F : Finset (Fin k) → R) (hF : ∀ T ⊆ S.erase j, F (insert j T) = F T) :
    (∑ T ∈ S.powerset, (-1 : R) ^ T.card * F T) = 0 := by
  conv_lhs => rw [← insert_erase hj, sum_powerset_insert (notMem_erase j S),
    ← sum_add_distrib]
  refine sum_eq_zero fun T ht => ?_
  have hT := mem_powerset.mp ht
  rw [card_insert_of_notMem (notMem_mono hT (notMem_erase j S)), hF T hT, pow_succ]
  ring

/-- Polarization with arbitrary base point: every permutation of the directions
appears exactly once. No symmetry or invertible factorial is needed here. -/
theorem polarize_diagonal (B : MultilinearMap R (fun _ : Fin k => V) R)
    (h : Fin k → V) (s : V) :
    mixedDifference univ h (fun x => B (fun _ => x)) s =
      ∑ e : Equiv.Perm (Fin k), B (h ∘ e) := by
  classical
  let term (f : Fin k → Option (Fin k)) (T : Finset (Fin k)) :=
    B (fun i => cornerVector s h T (f i))
  let weight (f : Fin k → Option (Fin k)) :=
    ∑ T ∈ (univ : Finset (Fin k)).powerset, (-1 : R) ^ T.card * term f T
  have expand (T : Finset (Fin k)) :
      B (fun _ => s - ∑ i ∈ T, h i) = ∑ f, term f T := by
    rw [← sum_cornerVector]
    exact B.map_sum (fun _ j => cornerVector s h T j)
  have vanish (f) (hf : f ∉ univ.map (somePerm k)) : weight f = 0 := by
    obtain ⟨j, hj⟩ := missing_direction f hf
    apply cancel_unused_direction (mem_univ j)
    intro T _
    apply congrArg B
    funext i
    cases hi : f i with
    | none => rfl
    | some l =>
      have hlj : l ≠ j := fun e => hj i (hi.trans (congrArg some e))
      simp [cornerVector, hlj]
  have perm_weight (e : Equiv.Perm (Fin k)) : weight (somePerm k e) = B (h ∘ e) := by
    unfold weight
    rw [sum_eq_single univ]
    · simp only [card_univ, Fintype.card_fin, term, somePerm_apply,
        cornerVector, mem_univ, if_true]
      have hneg := B.map_smul_univ (fun _ : Fin k => (-1 : R)) (h ∘ e)
      simp only [neg_one_smul, prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at hneg
      rw [show B (fun i => -h (e i)) = _ from hneg, ← mul_assoc, ← mul_pow]
      simp
    · intro T _ hT
      obtain ⟨j, hj⟩ : ∃ j, j ∉ T := by simpa [eq_univ_iff_forall] using hT
      have hz : term (somePerm k e) T = 0 := by
        apply B.map_coord_zero (e.symm j)
        simp [somePerm_apply, cornerVector, hj]
      rw [hz, mul_zero]
    · simp
  calc
    _ = ∑ f, weight f := by
      simp only [mixedDifference, expand, mul_sum, weight]
      exact sum_comm
    _ = ∑ f ∈ univ.map (somePerm k), weight f :=
      (sum_subset (subset_univ _) fun f _ hf => vanish f hf).symm
    _ = _ := by rw [sum_map]; exact sum_congr rfl fun e _ => perm_weight e

end Polarization

section PrimeField

variable {P : ℕ} [Fact P.Prime]

private theorem factorial_ne_zero {d : ℕ} (hd : d < P) : (d.factorial : ZMod P) ≠ 0 :=
  ((IsUnit.natCast_factorial_iff_of_charP P).mpr hd).ne_zero

/-- The homogeneous polynomial phase of a symmetric form on *any* vector
space over the prime field is its diagonal divided by the factorial. -/
theorem integrate_symmetric {k : ℕ} [Module (ZMod P) V] (hk : k < P)
    (B : MultilinearMap (ZMod P) (fun _ : Fin k => V) (ZMod P))
    (hsymm : ∀ (e : Equiv.Perm (Fin k)) (v : Fin k → V), B (v ∘ e) = B v)
    (h : Fin k → V) (s : V) :
    mixedDifference univ h (fun x => B (fun _ => x) / (k.factorial : ZMod P)) s = B h := by
  calc
    _ = mixedDifference univ h (fun x => B (fun _ => x)) s / (k.factorial : ZMod P) := by
      simp only [mixedDifference, sum_div, mul_div_assoc]
    _ = B h := by
      rw [polarize_diagonal]
      simp only [hsymm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ (factorial_ne_zero hk)

/-- In coordinates the normalized diagonal is represented by an actual
multivariate polynomial of total degree at most the arity. -/
theorem integrate_symmetric_coordinates {n k : ℕ} (hk : k < P)
    (B : MultilinearMap (ZMod P) (fun _ : Fin k => Fin n → ZMod P) (ZMod P))
    (hsymm : ∀ (e : Equiv.Perm (Fin k)) (v : Fin k → Fin n → ZMod P), B (v ∘ e) = B v) :
    ∃ q : MvPolynomial (Fin n) (ZMod P), q.totalDegree ≤ k ∧
      (∀ x, MvPolynomial.eval x q = B (fun _ => x) / (k.factorial : ZMod P)) ∧
      ∀ h s, mixedDifference univ h (fun x => MvPolynomial.eval x q) s = B h := by
  classical
  let basis (i : Fin n) : Fin n → ZMod P := Pi.single i 1
  let coeff (a : Fin k → Fin n) := B (basis ∘ a) / (k.factorial : ZMod P)
  let q : MvPolynomial (Fin n) (ZMod P) :=
    ∑ a : Fin k → Fin n, MvPolynomial.C (coeff a) * ∏ i, MvPolynomial.X (a i)
  have decomp (x : Fin n → ZMod P) : ∑ j, x j • basis j = x := by
    funext j
    simp [basis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have hq (x : Fin n → ZMod P) :
      MvPolynomial.eval x q = B (fun _ => x) / (k.factorial : ZMod P) := by
    have hB := B.map_sum (fun (_ : Fin k) (j : Fin n) => x j • basis j)
    simp only [decomp, B.map_smul_univ, smul_eq_mul] at hB
    rw [hB]
    simp only [q, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X,
      sum_div]
    refine sum_congr rfl fun a _ => ?_
    dsimp only [coeff, Function.comp_def]
    ring
  refine ⟨q, ?_, hq, fun h s => ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro a _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp)
  · simp_rw [hq]
    exact integrate_symmetric hk B hsymm h s

theorem integrate_monomial (S : Finset ι) (h : ι → ZMod P) (c s : ZMod P)
    (hP : S.card < P) :
    mixedDifference S h (monomial S.card (c / (S.card.factorial : ZMod P))).eval s =
      c * ∏ i ∈ S, h i := by
  simpa only [eval_monomial, div_mul_cancel₀ _ (factorial_ne_zero hP)] using
    mixedDifference_monomial S h (c / (S.card.factorial : ZMod P)) s

/-- On the one-dimensional space in §17, every scalar multilinear map is
symmetric and the normalized diagonal is a single univariate polynomial. -/
theorem integrate_multilinear {k : ℕ} (hk : k < P)
    (B : MultilinearMap (ZMod P) (fun _ : Fin k => ZMod P) (ZMod P)) :
    ∃ q : (ZMod P)[X], q.natDegree ≤ k ∧
      (∀ x, q.eval x = B (fun _ => x) / (k.factorial : ZMod P)) ∧
      ∀ h s, mixedDifference univ h q.eval s = B h := by
  have hB (x : Fin k → ZMod P) : B x = B (fun _ => 1) * ∏ i, x i := by
    simpa [smul_eq_mul, mul_comm] using B.map_smul_univ x (fun _ => 1)
  refine ⟨monomial k (B (fun _ => 1) / (k.factorial : ZMod P)),
    natDegree_monomial_le _, ?_, ?_⟩
  · intro x
    rw [eval_monomial, hB (fun _ => x)]
    simp [div_eq_mul_inv, mul_right_comm]
  · intro h s
    simpa only [card_univ, Fintype.card_fin, ← hB] using
      integrate_monomial (univ : Finset (Fin k)) h (B (fun _ => 1)) s (by simpa using hk)

/-- The polynomial step of Proposition 17.2 for a homogeneous frequency.
Its `k`-fold difference has slope `B h` and a base-point-independent offset. -/
theorem gowers17_2_slope {k : ℕ} (hk : k + 1 < P)
    (B : MultilinearMap (ZMod P) (fun _ : Fin k => ZMod P) (ZMod P)) :
    ∃ q : (ZMod P)[X], q.natDegree ≤ k + 1 ∧ ∀ h : Fin k → ZMod P,
      ∃ u : ZMod P, ∀ s, mixedDifference univ h q.eval s = s * B h + u := by
  let c := B (fun _ => 1)
  let q := monomial (k + 1) (c / ((k + 1).factorial : ZMod P))
  have hq : q.natDegree ≤ k + 1 := natDegree_monomial_le _
  refine ⟨q, hq, fun h => ?_⟩
  obtain ⟨p, hp, hc, he⟩ := mixedDifference_polynomial univ h q 1 (by
    simpa only [card_univ, Fintype.card_fin, Nat.add_comm 1 k] using hq)
  have hf : (2 : ℕ).ascFactorial k = (k + 1).factorial := by
    simpa [Nat.add_comm 1 k] using Nat.factorial_mul_ascFactorial 1 k
  have hB : B h = c * ∏ i, h i := by
    simpa [c, smul_eq_mul, mul_comm] using B.map_smul_univ h (fun _ => 1)
  have hp1 : p.coeff 1 = B h := by
    simpa only [card_univ, Fintype.card_fin, Nat.add_comm 1 k, Nat.reduceAdd, hf, q,
      coeff_monomial, if_true, div_mul_cancel₀ _ (factorial_ne_zero hk), hB] using hc
  refine ⟨p.coeff 0, fun s => ?_⟩
  rw [he, eval_eq_sum_range' (n := 2) (by omega : p.natDegree < 2)]
  simp [sum_range_succ, hp1, mul_comm, add_comm]

theorem no_top_difference_with_nonzero_slope (D : Finset ι) (h : ι → R)
    (q : R[X]) (hq : q.natDegree ≤ D.card) (v u : R) (hv : v ≠ 0) :
    ¬ ∀ s, mixedDifference D h q.eval s = s * v + u := by
  intro he
  have h0 := he 0
  have h1 := he 1
  rw [mixedDifference_eq_coeff D h q hq, zero_mul, zero_add] at h0
  rw [mixedDifference_eq_coeff D h q hq, one_mul, h0] at h1
  exact hv (add_right_cancel (show v + u = 0 + u by simpa using h1.symm))

private theorem char_sum {α : Type*} (χ : AddChar (ZMod P) ℂ) (J : Finset α)
    (f : α → ZMod P) : χ (∑ i ∈ J, f i) = ∏ i ∈ J, χ (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [sum_insert hi, prod_insert hi, χ.map_add_eq_mul, ih]

/-- Passage from the alternating polynomial identity to the conjugated complex
phase product, with the negative Fourier sign used on p. 582. -/
theorem character_of_signed_sum (D : Finset ι) (χ : AddChar (ZMod P) ℂ)
    (v : Finset ι → ZMod P) :
    χ (-(∑ T ∈ D.powerset, (-1 : ZMod P) ^ T.card * v T)) =
      ∏ T ∈ D.powerset, if Even T.card then χ (-v T) else star (χ (-v T)) := by
  rw [← sum_neg_distrib, char_sum]
  refine prod_congr rfl fun T _ => ?_
  by_cases hT : Even T.card
  · simp [hT, hT.neg_one_pow]
  · simp [hT, neg_one_pow_eq_ite, χ.map_neg_eq_conj]

/-- Gowers's multiplicative derivative with backward shifts and complex conjugation. -/
noncomputable def multiplicativeCube (D : Finset ι) (h : ι → ZMod P)
    (f : ZMod P → ℂ) (s : ZMod P) : ℂ :=
  ∏ T ∈ D.powerset, if Even T.card then f (s - ∑ i ∈ T, h i)
    else star (f (s - ∑ i ∈ T, h i))

private theorem cube_twist (D : Finset ι) (h : ι → ZMod P) (f : ZMod P → ℂ)
    (q : (ZMod P)[X]) (s : ZMod P) :
    multiplicativeCube D h (fun x => f x * ZMod.stdAddChar (-q.eval x)) s =
      multiplicativeCube D h f s * ZMod.stdAddChar (-mixedDifference D h q.eval s) := by
  unfold mixedDifference multiplicativeCube
  rw [character_of_signed_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun T _ => ?_
  by_cases ht : Even T.card <;> simp [ht]

/-- In the homogeneous case one degree-`≤ k+1` twist attains the original
Fourier magnitudes at zero, simultaneously for every tuple of directions. -/
theorem gowers17_2_homogeneous {k : ℕ} (hk : k + 1 < P)
    (B : MultilinearMap (ZMod P) (fun _ : Fin k => ZMod P) (ZMod P)) (f : ZMod P → ℂ) :
    ∃ q : (ZMod P)[X], q.natDegree ≤ k + 1 ∧ ∀ h : Fin k → ZMod P,
      ‖∑ s, multiplicativeCube univ h (fun x => f x * ZMod.stdAddChar (-q.eval x)) s‖ =
        ‖ZMod.dft (multiplicativeCube univ h f) (B h)‖ := by
  obtain ⟨q, hq, hphase⟩ := gowers17_2_slope hk B
  refine ⟨q, hq, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hphase h
  have he : (∑ s, multiplicativeCube univ h (fun x => f x * ZMod.stdAddChar (-q.eval x)) s) =
      ZMod.stdAddChar (-u) * ZMod.dft (multiplicativeCube univ h f) (B h) := by
    rw [ZMod.dft_apply, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [cube_twist, hu, neg_add, AddChar.map_add_eq_mul, smul_eq_mul]
    ring
  rw [he, norm_mul, AddChar.norm_apply, one_mul]

/-- The degree in the printed Proposition 17.2 fails already for a quadratic
phase on the three-element field: at arity one the input energy is 27, while
every twist by a polynomial of degree at most one gives output energy 9. -/
theorem gowers17_2_printed_degree_counterexample :
    ∃ f : ZMod 3 → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧
      (∑ h : ZMod 3, ‖ZMod.dft (multiplicativeCube {()} (fun _ => h) f) (2 * h)‖ ^ 2) = 27 ∧
      ∀ q : (ZMod 3)[X], q.natDegree ≤ 1 →
        (∑ h : ZMod 3, ‖∑ s, multiplicativeCube {()} (fun _ => h)
          (fun x => f x * ZMod.stdAddChar (-q.eval x)) s‖ ^ 2) = 9 := by
  let f (x : ZMod 3) := ZMod.stdAddChar (x ^ 2)
  have hpow : ({()} : Finset Unit).powerset = {∅, {()}} := by decide
  have hder (h s : ZMod 3) : multiplicativeCube {()} (fun _ => h) f s =
      ZMod.stdAddChar (s * (2 * h) - h ^ 2) := by
    rw [show s * (2 * h) - h ^ 2 = s ^ 2 + -((s - h) ^ 2) by ring,
      AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    simp [multiplicativeCube, hpow, f]
  have orth (w : ZMod 3) : (∑ s, ZMod.stdAddChar (w * s)) = if w = 0 then 3 else 0 := by
    split_ifs with hw
    · simp [hw, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 hw)
  have hdft (h v : ZMod 3) : ZMod.dft (multiplicativeCube {()} (fun _ => h) f) v =
      ZMod.stdAddChar (-(h ^ 2)) * (if 2 * h = v then 3 else 0) := by
    calc
      _ = ZMod.stdAddChar (-(h ^ 2)) * ∑ s, ZMod.stdAddChar ((2 * h - v) * s) := by
        rw [ZMod.dft_apply, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [smul_eq_mul, hder, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by simp only [orth, sub_eq_zero]
  refine ⟨f, fun x => (AddChar.norm_apply _ _).le, ?_, fun q hq => ?_⟩
  · norm_num [hdft, norm_mul, AddChar.norm_apply, ZMod.card]
  · have hterm (h : ZMod 3) :
        ‖∑ s, multiplicativeCube {()} (fun _ => h) (fun x => f x * ZMod.stdAddChar (-q.eval x)) s‖ ^ 2 =
          if h = 0 then 9 else 0 := by
      simp_rw [cube_twist, mixedDifference_eq_coeff {()} (fun _ => h) q (by simpa using hq)]
      rw [← sum_mul, norm_mul, AddChar.norm_apply, mul_one, ← ZMod.dft_apply_zero, hdft,
        norm_mul, AddChar.norm_apply, one_mul]
      by_cases hh : h = 0 <;> norm_num [hh, mul_eq_zero, show (2 : ZMod 3) ≠ 0 by decide]
    simp_rw [hterm]
    simp

variable {κ : Type*}

/-- Each squarefree monomial contributes its normalized power exactly at
the vertices contained in its support. -/
noncomputable def vertexPolynomial (J : Finset κ) (A : κ → Finset ι) (b : κ → ZMod P)
    (T : Finset ι) : (ZMod P)[X] := by
  classical
  exact ∑ j ∈ J, if T ⊆ A j then
    monomial (A j).card (b j / ((A j).card.factorial : ZMod P)) else 0

theorem vertexPolynomial_degree (D : Finset ι) (J : Finset κ)
    (A : κ → Finset ι) (b : κ → ZMod P) (hA : ∀ j ∈ J, A j ⊆ D) (T : Finset ι) :
    (vertexPolynomial J A b T).natDegree ≤ D.card := by
  classical
  unfold vertexPolynomial
  apply natDegree_sum_le_of_forall_le
  intro j hj
  split_ifs
  · exact (natDegree_monomial_le _).trans (card_le_card (hA j hj))
  · simp

private theorem filter_subsets [DecidableEq ι] {A D : Finset ι} (ha : A ⊆ D) :
    D.powerset.filter (· ⊆ A) = A.powerset := by
  ext T
  simp only [mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun ht => ht.trans ha

theorem vertexPolynomial_identity (D : Finset ι) (J : Finset κ) (A : κ → Finset ι)
    (b : κ → ZMod P) (hA : ∀ j ∈ J, A j ⊆ D) (hP : D.card < P)
    (h : ι → ZMod P) (s : ZMod P) :
    (∑ j ∈ J, b j * ∏ i ∈ A j, h i) =
      ∑ T ∈ D.powerset, (-1 : ZMod P) ^ T.card *
        (vertexPolynomial J A b T).eval (s - ∑ i ∈ T, h i) := by
  classical
  symm
  simp only [vertexPolynomial, eval_finsetSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  let q := monomial (A j).card (b j / ((A j).card.factorial : ZMod P))
  calc
    _ = ∑ T ∈ D.powerset.filter (· ⊆ A j),
        (-1 : ZMod P) ^ T.card * q.eval (s - ∑ i ∈ T, h i) := by
      rw [sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases ht : T ⊆ A j <;> simp [ht, q]
    _ = _ := by
      rw [filter_subsets (hA j hj)]
      exact integrate_monomial (A j) h (b j) s ((card_le_card (hA j hj)).trans_lt hP)

/-- Lemma 17.1, including an independent coefficient for every subset and the
empty monomial. The vertex polynomials are fixed before the base point or steps. -/
theorem gowers17_1 (D : Finset ι) (hP : D.card < P) (c : Finset ι → ZMod P) :
    ∃ φ : Finset ι → (ZMod P)[X], (∀ T, (φ T).natDegree ≤ D.card) ∧
      ∀ (h : ι → ZMod P) (s : ZMod P), (∑ A ∈ D.powerset, c A * ∏ i ∈ A, h i) =
        ∑ T ∈ D.powerset, (-1 : ZMod P) ^ T.card * (φ T).eval (s - ∑ i ∈ T, h i) := by
  have hA : ∀ A ∈ D.powerset, id A ⊆ D := fun _ ha => mem_powerset.mp ha
  exact ⟨vertexPolynomial D.powerset id c, vertexPolynomial_degree D D.powerset id c hA,
    vertexPolynomial_identity D D.powerset id c hA hP⟩

private theorem translated_coefficients (S : Finset ι) (c : Finset ι → R) (r : ι → R) :
    ∃ b : Finset ι → R, ∀ h : ι → R,
      (∑ A ∈ S.powerset, c A * ∏ i ∈ A, (h i + r i)) =
      ∑ B ∈ S.powerset, b B * ∏ i ∈ B, h i := by
  classical
  let b (B : Finset ι) := ∑ A ∈ S.powerset, if B ⊆ A then c A * ∏ i ∈ A \ B, r i else 0
  refine ⟨b, fun h => ?_⟩
  simp only [b, sum_mul]
  rw [sum_comm (s := S.powerset) (t := S.powerset) (f := fun B A =>
    (if B ⊆ A then c A * ∏ i ∈ A \ B, r i else 0) * ∏ i ∈ B, h i)]
  refine sum_congr rfl fun A hA => ?_
  rw [Finset.prod_add, mul_sum]
  rw [← filter_subsets (mem_powerset.mp hA), sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases hb : B ⊆ A <;> simp [hb, mul_left_comm, mul_comm]

/-- The algebraic use of Lemma 17.1 on p. 582 of Proposition 17.7.
The fresh direction `i` multiplies the translated multi-affine frequency. -/
theorem gowers17_7_phase [DecidableEq ι] (S : Finset ι) (i : ι) (hi : i ∉ S)
    (hP : S.card + 1 < P) (c : Finset ι → ZMod P) (r : ι → ZMod P) :
    ∃ φ : Finset ι → (ZMod P)[X], (∀ T, (φ T).natDegree ≤ S.card + 1) ∧
      ∀ (a : ι → ZMod P) (s : ZMod P),
        a i * (∑ A ∈ S.powerset, c A * ∏ j ∈ A, (a j + r j)) =
          ∑ T ∈ (insert i S).powerset, (-1 : ZMod P) ^ T.card *
            (φ T).eval (s - ∑ j ∈ T, a j) := by
  obtain ⟨b, hb⟩ := translated_coefficients S c r
  have hA : ∀ A ∈ S.powerset, insert i A ⊆ insert i S :=
    fun _ h => insert_subset_insert _ (mem_powerset.mp h)
  have hc := card_insert_of_notMem hi
  refine ⟨vertexPolynomial S.powerset (insert i) b, ?_, ?_⟩
  · intro T
    exact (vertexPolynomial_degree _ _ _ b hA T).trans hc.le
  · intro a s
    rw [hb, mul_sum, ← vertexPolynomial_identity _ _ _ b hA (hc ▸ hP)]
    refine sum_congr rfl fun A hA' => ?_
    rw [prod_insert (notMem_mono (mem_powerset.mp hA') hi)]
    ring

/-- The actual negative phase factor on p. 582 as a product of twisted vertices. -/
theorem gowers17_7_character [DecidableEq ι] (S : Finset ι) (i : ι) (hi : i ∉ S)
    (hP : S.card + 1 < P) (c : Finset ι → ZMod P) (r : ι → ZMod P)
    (χ : AddChar (ZMod P) ℂ) :
    ∃ φ : Finset ι → (ZMod P)[X], (∀ T, (φ T).natDegree ≤ S.card + 1) ∧
      ∀ (a : ι → ZMod P) (s : ZMod P),
        χ (-(a i * ∑ A ∈ S.powerset, c A * ∏ j ∈ A, (a j + r j))) =
          ∏ T ∈ (insert i S).powerset,
            let z := χ (-(φ T).eval (s - ∑ j ∈ T, a j))
            if Even T.card then z else star z := by
  obtain ⟨φ, hdeg, he⟩ := gowers17_7_phase S i hi hP c r
  refine ⟨φ, hdeg, fun a s => ?_⟩
  rw [he a s]
  exact character_of_signed_sum _ χ _

/-- Algebraic reduction in the general multi-affine case of Proposition 17.2.
Setting the extra direction equal to the base point gives an offset depending
only on the directions and one degree-`≤ k+1` polynomial at each old vertex. -/
theorem gowers17_2_vertex_slope [DecidableEq ι] (S : Finset ι) (i : ι) (hi : i ∉ S)
    (hP : S.card + 1 < P) (c : Finset ι → ZMod P) (r : ι → ZMod P) :
    ∃ φ : Finset ι → (ZMod P)[X], (∀ T, (φ T).natDegree ≤ S.card + 1) ∧
      ∀ a : ι → ZMod P, ∃ u : ZMod P, ∀ s,
        s * (∑ A ∈ S.powerset, c A * ∏ j ∈ A, (a j + r j)) =
          (∑ T ∈ S.powerset, (-1 : ZMod P) ^ T.card *
            (φ T).eval (s - ∑ j ∈ T, a j)) + u := by
  obtain ⟨φ, hd, he⟩ := gowers17_7_phase S i hi hP c r
  refine ⟨φ, hd, fun a => ⟨-(∑ T ∈ S.powerset, (-1 : ZMod P) ^ T.card *
    (φ (insert i T)).eval (-∑ j ∈ T, a j)), fun s => ?_⟩⟩
  let b := Function.update a i s
  have hbi : b i = s := Function.update_self ..
  have hag {T : Finset ι} (hT : T ∈ S.powerset) {j : ι} (hj : j ∈ T) : b j = a j :=
    Function.update_of_ne (ne_of_mem_of_not_mem ((mem_powerset.mp hT) hj) hi) ..
  have hsum {T : Finset ι} (hT : T ∈ S.powerset) : (∑ j ∈ T, b j) = ∑ j ∈ T, a j :=
    sum_congr rfl fun _ hj => hag hT hj
  have hfreq : (∑ A ∈ S.powerset, c A * ∏ j ∈ A, (b j + r j)) =
      ∑ A ∈ S.powerset, c A * ∏ j ∈ A, (a j + r j) := by
    refine sum_congr rfl fun A hA => congrArg (c A * ·) (prod_congr rfl fun j hj => ?_)
    rw [hag hA hj]
  rw [← hfreq, ← hbi, he b (b i), hbi, sum_powerset_insert hi, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun T ht => by rw [hsum ht]
  · refine sum_congr rfl fun T ht => ?_
    have hiT := notMem_mono (mem_powerset.mp ht) hi
    rw [card_insert_of_notMem hiT, sum_insert hiT, hbi, hsum ht, pow_succ]
    simp

/-- For a general translated multi-affine frequency the original DFT magnitude
is exactly a mixed cube sum with polynomial twists fixed at its vertices.
This is the equality before the Gowers–Cauchy–Schwarz selection. -/
theorem gowers17_2_vertex_fourier [DecidableEq ι] (S : Finset ι) (i : ι) (hi : i ∉ S)
    (hP : S.card + 1 < P) (c : Finset ι → ZMod P) (r : ι → ZMod P) (f : ZMod P → ℂ) :
    ∃ φ : Finset ι → (ZMod P)[X], (∀ T, (φ T).natDegree ≤ S.card + 1) ∧
      ∀ a : ι → ZMod P, ‖ZMod.dft (multiplicativeCube S a f)
        (∑ A ∈ S.powerset, c A * ∏ j ∈ A, (a j + r j))‖ =
        ‖∑ s, ∏ T ∈ S.powerset,
          let z := s - ∑ j ∈ T, a j
          let w := f z * ZMod.stdAddChar (-(φ T).eval z)
          if Even T.card then w else star w‖ := by
  obtain ⟨φ, hd, he⟩ := gowers17_2_vertex_slope S i hi hP c r
  refine ⟨φ, hd, fun a => ?_⟩
  obtain ⟨u, hu⟩ := he a
  rw [ZMod.dft_apply]
  conv_rhs => rw [← one_mul ‖_‖, ← AddChar.norm_apply ZMod.stdAddChar (-u), ← norm_mul]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul, hu, neg_add, AddChar.map_add_eq_mul, character_of_signed_sum,
    mul_comm _ (ZMod.stdAddChar (-u)), mul_assoc, mul_comm _ (multiplicativeCube S a f s)]
  apply congrArg (ZMod.stdAddChar (-u) * ·)
  unfold multiplicativeCube
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun T _ => ?_
  by_cases ht : Even T.card <;> simp [ht]

end PrimeField


end E138.PolynomialDifference
