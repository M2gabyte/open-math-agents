import Mathlib

/-! Alternating complex cube products and their real and Fourier normalizations. -/

open Finset
open scoped BigOperators Classical ComplexConjugate

namespace Erdos138Cube

noncomputable def alternate (m : ℕ) (z : ℂ) : ℂ := if Even m then z else conj z

private theorem alternate_succ (m : ℕ) (z : ℂ) : alternate (m+1) z = conj (alternate m z) := by
  by_cases h : Even m <;> simp [alternate,Nat.even_add_one,h]

private theorem alternate_mul (m : ℕ) (z w : ℂ) :
    alternate m (z*w) = alternate m z * alternate m w := by
  by_cases h : Even m <;> simp [alternate,h]

private theorem alternate_conj (m : ℕ) (z : ℂ) : alternate m (conj z) = conj (alternate m z) := by
  by_cases h : Even m <;> simp [alternate,h]

private theorem alternate_ofReal (m : ℕ) (a : ℝ) : alternate m (a:ℂ) = (a:ℂ) := by
  by_cases h : Even m <;> simp [alternate,h]

/-- Mixed multiplicative derivative, with Gowers's backward differences. -/
noncomputable def face {G ι : Type*} [AddCommGroup G] (S : Finset ι)
    (f : G → ℂ) (h : ι → G) (x : G) : ℂ :=
  ∏ w ∈ S.powerset, alternate w.card (f (x-∑ j ∈ w, h j))

theorem face_empty {G ι : Type*} [AddCommGroup G] (f : G → ℂ) (h : ι → G) (x : G) :
    face ∅ f h x = f x := by simp [face,alternate]

theorem face_insert {G ι : Type*} [AddCommGroup G] [DecidableEq ι] (S : Finset ι) {i : ι}
    (hi : i ∉ S) (f : G → ℂ) (h : ι → G) (x : G) :
    face (insert i S) f h x = face S f h x * conj (face S f h (x-h i)) := by
  rw [face,prod_powerset_insert hi]
  congr 1
  rw [face, map_prod]
  apply prod_congr rfl
  intro w hw
  have hn : i ∉ w := fun h => hi (mem_powerset.mp hw h)
  rw [card_insert_of_notMem hn, sum_insert hn, alternate_succ,
    show x-(h i+∑ j ∈ w, h j) = (x-h i)-∑ j ∈ w,h j by abel]

theorem face_mul {G ι : Type*} [AddCommGroup G] (S : Finset ι)
    (f g : G → ℂ) (h : ι → G) (x : G) :
    face S (fun y => f y*g y) h x = face S f h x * face S g h x := by
  simp only [face,alternate_mul,prod_mul_distrib]

theorem face_conj {G ι : Type*} [AddCommGroup G] (S : Finset ι)
    (f : G → ℂ) (h : ι → G) (x : G) :
    face S (fun y => conj (f y)) h x = conj (face S f h x) := by
  simp only [face,alternate_conj,map_prod]

theorem face_translate {G ι : Type*} [AddCommGroup G] (S : Finset ι)
    (f : G → ℂ) (h : ι → G) (x t : G) :
    face S (fun y => f (y-t)) h x = face S f h (x-t) := by
  unfold face
  apply prod_congr rfl
  intro w _
  rw [sub_right_comm]

theorem face_derivative {G ι : Type*} [AddCommGroup G] [DecidableEq ι] (S : Finset ι)
    {i : ι} (hi : i ∉ S) (f : G → ℂ) (h : ι → G) (x : G) :
    face (insert i S) f h x = face S (fun y => f y * conj (f (y-h i))) h x := by
  rw [face_insert S hi, face_mul, face_conj, face_translate]

theorem face_unit_bound {G ι : Type*} [AddCommGroup G] (S : Finset ι)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖≤1) (h : ι → G) (x : G) : ‖face S f h x‖ ≤ 1 := by
  rw [face,norm_prod]
  apply prod_le_one
  · exact fun _ _ => norm_nonneg _
  · intro w _
    by_cases he : Even w.card <;> simpa only [alternate, he, if_true, if_false, Complex.norm_conj]
      using hf (x-∑ j ∈ w, h j)

theorem face_reindex {G ι κ : Type*} [AddCommGroup G] (S : Finset ι) (e : ι ↪ κ)
    (f : G → ℂ) (h : κ → G) (x : G) :
    face (S.map e) f h x = face S f (h ∘ e) x := by
  classical
  rw [face, map_eq_image, powerset_image, prod_image (image_injOn_powerset_of_injOn e.injective.injOn)]
  apply prod_congr rfl
  intro w _
  rw [card_image_of_injective _ e.injective, sum_image (fun _ _ _ _ he => e.injective he)]
  rfl

noncomputable def boolSubsets (ι : Type*) [Fintype ι] : (ι → Bool) ≃ Finset ι where
  toFun w := univ.filter fun j => w j
  invFun s j := decide (j ∈ s)
  left_inv w := by funext j; cases h : w j <;> simp [h]
  right_inv s := by ext; simp

theorem face_real (G : Type*) [AddCommGroup G] {s : ℕ} (f : G → ℝ)
    (h : Fin s → G) (x : G) :
    (face univ (fun y => (f y:ℂ)) h x).re =
      ∏ w : Fin s → Bool, f (x-∑ j, if w j then h j else 0) := by
  rw [face,powerset_univ]
  simp only [alternate_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]
  exact (Fintype.prod_equiv (boolSubsets (Fin s)) _ _ (fun w => by
    simp only [boolSubsets,Equiv.coe_fn_mk,sum_filter])).symm

noncomputable def cube {G : Type*} [Fintype G] [AddCommGroup G] (n : ℕ) (f : G → ℂ) : ℝ :=
  𝔼 x : G, 𝔼 h : Fin n → G, (face univ f h x).re

theorem cube_real {G : Type*} [Fintype G] [AddCommGroup G] (n : ℕ) (f : G → ℝ) :
    cube n (fun x => (f x:ℂ)) =
      𝔼 x : G, 𝔼 h : Fin n → G, ∏ w : Fin n → Bool, f (x+∑ j, if w j then h j else 0) := by
  unfold cube
  apply expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (Equiv.neg (Fin n → G))
  intro h
  rw [face_real]
  apply prod_congr rfl
  intro w _
  have he (j : Fin n) : (if w j then -h j else 0) = -(if w j then h j else 0) := by
    cases w j <;> simp
  simp only [Equiv.neg_apply, Pi.neg_apply, he, sum_neg_distrib, sub_eq_add_neg]

theorem face_cons {G : Type*} [AddCommGroup G] {n : ℕ} (f : G → ℂ)
    (v : G) (h : Fin n → G) (x : G) :
    face univ f (Fin.cons v h) x = face univ f h x * conj (face univ f h (x-v)) := by
  let e := Fin.succEmb n
  have hn : 0 ∉ (univ.map e) := by simp [e]
  have hu : (univ : Finset (Fin (n+1))) = insert 0 (univ.map e) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
  rw [hu, face_insert _ hn, face_reindex, face_reindex]
  simp [e, Function.comp_def]

end Erdos138Cube


/-
# The finite real U² inverse theorem

We use uniform expectations on `ZMod P` and Mathlib's negative-sign discrete Fourier
transform divided by `P`. With this normalization Parseval takes a sum over frequencies
and an average over the original group.
-/

namespace E138

open scoped BigOperators ComplexConjugate

variable {P : ℕ} [NeZero P]

/-- The normalized Fourier coefficient at frequency `ξ`. -/
noncomputable def fourierCoeff (f : ZMod P → ℂ) (ξ : ZMod P) : ℂ :=
  ZMod.dft f ξ / (P : ℂ)

theorem fourierCoeff_eq_expect (f : ZMod P → ℂ) (ξ : ZMod P) :
    fourierCoeff f ξ = 𝔼 x, ZMod.stdAddChar (-(x * ξ)) * f x := by
  simp only [fourierCoeff, ZMod.dft_apply, smul_eq_mul, Fintype.expect_eq_sum_div_card,
    ZMod.card]

/-- Fourier inversion at zero with the normalized coefficients. -/
theorem sum_fourierCoeff (f : ZMod P → ℂ) : ∑ ξ, fourierCoeff f ξ = f 0 := by
  simp only [fourierCoeff, ← Finset.sum_div, ← ZMod.dft_apply_zero, ZMod.dft_dft,
    neg_zero, smul_eq_mul]
  exact mul_div_cancel_left₀ _ (NeZero.ne (P : ℂ))

/-- The autocorrelation at displacement `h`. -/
noncomputable def autocorrelation (f : ZMod P → ℂ) (h : ZMod P) : ℂ :=
  𝔼 x, conj (f x) * f (x + h)

/-- The Fourier transform of the autocorrelation is the squared magnitude of the transform. -/
theorem fourierCoeff_autocorrelation (f : ZMod P → ℂ) (ξ : ZMod P) :
    fourierCoeff (autocorrelation f) ξ = ((‖fourierCoeff f ξ‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = 𝔼 x, 𝔼 h, ZMod.stdAddChar (-(h * ξ)) * (conj (f x) * f (x + h)) := by
      simp_rw [fourierCoeff_eq_expect, autocorrelation, Finset.mul_expect]
      exact Finset.expect_comm _ _ _
    _ = 𝔼 x, 𝔼 y, conj (ZMod.stdAddChar (-(x * ξ)) * f x) *
          (ZMod.stdAddChar (-(y * ξ)) * f y) := by
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h ↦ ?_
      simp only [Equiv.coe_addLeft, map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
      rw [show -(h * ξ) = x * ξ + -((x + h) * ξ) by ring, AddChar.map_add_eq_mul]
      ac_rfl
    _ = conj (fourierCoeff f ξ) * fourierCoeff f ξ := by
      rw [← Fintype.expect_mul_expect, fourierCoeff_eq_expect, map_expect]
    _ = _ := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

/-- Parseval's identity for the normalized Fourier transform. -/
theorem sum_norm_fourierCoeff_sq (f : ZMod P → ℂ) :
    ∑ ξ, ‖fourierCoeff f ξ‖ ^ 2 = 𝔼 x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∑ ξ, fourierCoeff (autocorrelation f) ξ := by
      simp only [Complex.ofReal_sum, fourierCoeff_autocorrelation]
    _ = autocorrelation f 0 := sum_fourierCoeff _
    _ = _ := by
      simp only [autocorrelation, add_zero, Complex.ofReal_expect, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]

end E138

open Finset
open scoped BigOperators Classical ComplexConjugate

namespace Erdos138Cube

private theorem expect_cons {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n+1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 v : G, 𝔼 t : Fin n → G, F (Fin.cons v t) := by
  calc
    _ = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by simpa only [univ_product_univ] using
        (expect_product' (univ : Finset G) (univ : Finset (Fin n → G)) (fun v h => F (Fin.cons v h)))

noncomputable def boxTwo {G : Type*} [AddCommGroup G] (g : G → ℂ) (x u v : G) : ℝ :=
  ((g x * conj (g (x-v))) * conj (g (x-u)*conj (g (x-u-v)))).re

theorem cube_two_split {G : Type*} [Fintype G] [AddCommGroup G] (n : ℕ) (f : G → ℂ) :
    cube (n+2) f = 𝔼 t : Fin n → G, 𝔼 x : G, 𝔼 u : G, 𝔼 v : G,
      boxTwo (face univ f t) x u v := by
  let B (t : Fin n → G) (x u v : G) := boxTwo (face univ f t) x u v
  calc
    _ = 𝔼 x : G, 𝔼 u : G, 𝔼 v : G, 𝔼 t : Fin n → G, B t x u v := by
      unfold cube
      congr 1; funext x
      rw [expect_cons]
      congr 1; funext u
      rw [expect_cons]
      congr 1; funext v
      congr 1; funext t
      rw [face_cons, face_cons, face_cons]
      rfl
    _ = 𝔼 x : G, 𝔼 u : G, 𝔼 t : Fin n → G, 𝔼 v : G, B t x u v := by
      congr 1; funext x; congr 1; funext u; apply expect_comm
    _ = 𝔼 x : G, 𝔼 t : Fin n → G, 𝔼 u : G, 𝔼 v : G, B t x u v := by
      congr 1; funext x; apply expect_comm
    _ = _ := expect_comm _ _ _

private theorem average_pair {G : Type*} [Fintype G] [AddCommGroup G] (f : G → ℂ) :
    (𝔼 x : G, 𝔼 u : G, (f x * conj (f (x-u))).re) = ‖𝔼 x, f x‖^2 := by
  have h : (𝔼 x : G, 𝔼 u : G, f x * conj (f (x-u))) =
      (𝔼 x, f x) * conj (𝔼 x, f x) := by
    rw [map_expect, Fintype.expect_mul_expect]
    apply expect_congr rfl
    intro x _
    exact Fintype.expect_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)
  have hr := congrArg Complex.re h
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hr
  simpa only [Complex.re_expect] using hr

theorem boxTwo_fourier {P : ℕ} [NeZero P] (f : ZMod P → ℂ) :
    (𝔼 x, 𝔼 u, 𝔼 v, boxTwo f x u v) = ∑ ξ, ‖E138.fourierCoeff f ξ‖^4 := by
  calc
    _ = 𝔼 x : ZMod P, 𝔼 v : ZMod P, 𝔼 u : ZMod P, boxTwo f x u v := by
      apply expect_congr rfl
      intro x _
      apply expect_comm
    _ = 𝔼 v : ZMod P, 𝔼 x : ZMod P, 𝔼 u : ZMod P, boxTwo f x u v := expect_comm _ _ _
    _ = 𝔼 v : ZMod P, ‖E138.autocorrelation f v‖^2 := by
      apply expect_congr rfl
      intro v _
      rw [show (𝔼 x : ZMod P, 𝔼 u : ZMod P, boxTwo f x u v) =
          ‖𝔼 x : ZMod P, f x*conj (f (x-v))‖^2 from average_pair (fun x => f x*conj (f (x-v)))]
      congr 2
      symm
      apply Fintype.expect_equiv (Equiv.addRight v)
      intro x
      simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_comm]
    _ = ∑ ξ, ‖E138.fourierCoeff (E138.autocorrelation f) ξ‖^2 :=
      (E138.sum_norm_fourierCoeff_sq _).symm
    _ = _ := by
      apply sum_congr rfl
      intro ξ _
      rw [E138.fourierCoeff_autocorrelation, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring

theorem cube_fourier_slices {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ) :
    cube (n+2) f = 𝔼 h : Fin n → ZMod P, ∑ ξ : ZMod P,
      ‖ZMod.dft (face univ f h) ξ / (P:ℂ)‖^4 := by
  rw [cube_two_split]
  exact expect_congr rfl fun h _ => boxTwo_fourier (face univ f h)

private theorem exists_fourier_peak {P : ℕ} [NeZero P] (g : ZMod P → ℂ) (hg : ∀ x, ‖g x‖≤1) :
    ∃ ξ : ZMod P, (∑ j, ‖ZMod.dft g j/(P:ℂ)‖^4) ≤ ‖ZMod.dft g ξ/(P:ℂ)‖ ∧
      ‖ZMod.dft g ξ/(P:ℂ)‖≤1 := by
  let c (j : ZMod P) := ‖E138.fourierCoeff g j‖
  have hc (j) : 0 ≤ c j := norm_nonneg _
  have henergy : (∑ j, c j^2) ≤ 1 := by
    change (∑ j, ‖E138.fourierCoeff g j‖^2) ≤ 1
    rw [E138.sum_norm_fourierCoeff_sq]
    exact expect_le univ_nonempty fun x _ => by
      rw [sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hg x)).trans (hg x)
  obtain ⟨ξ,_,hξ⟩ := exists_max_image univ c univ_nonempty
  have hξtwo : c ξ^2 ≤ 1 :=
    (single_le_sum (f := fun j => c j^2) (fun j _ => sq_nonneg _) (mem_univ ξ)).trans henergy
  have hξone : c ξ≤1 := by nlinarith only [hξtwo, sq_nonneg (c ξ-1)]
  refine ⟨ξ,?_,hξone⟩
  calc
    (∑ j, c j^4) ≤ ∑ j, c ξ^2*c j^2 := by
      apply sum_le_sum
      intro j _
      rw [show c j^4=c j^2*c j^2 by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc j) (hξ j (mem_univ j)) 2) (sq_nonneg _)
    _ ≤ c ξ^2 := by rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) henergy
    _ ≤ c ξ := by rw [sq]; exact mul_le_of_le_one_right (hc ξ) hξone

/-- The spectral selection used at the start of Gowers Corollary 16.11.
A complex cube of mass α yields a single frequency selector on a set of at
least α/2 of all derivative directions. Every selected coefficient has
normalized modulus at least α/2. -/
theorem select_derivative_frequencies {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℂ)
    (hf : ∀ x, ‖f x‖≤1) {α : ℝ} (hα : 0 ≤ α) (hbig : α ≤ cube (n+2) f) :
    ∃ (B : Finset (Fin n → ZMod P)) (φ : (Fin n → ZMod P) → ZMod P),
      (α/2) * (Fintype.card (Fin n → ZMod P):ℝ) ≤ (B.card:ℝ) ∧
      ∀ h ∈ B, α/2 ≤ ‖ZMod.dft (face univ f h) (φ h)/(P:ℂ)‖ := by
  let V (h : Fin n → ZMod P) := ∑ j : ZMod P, ‖ZMod.dft (face univ f h) j/(P:ℂ)‖^4
  choose φ hle hone using fun h : Fin n → ZMod P =>
    exists_fourier_peak (face univ f h) (face_unit_bound univ f hf h)
  let B := univ.filter (fun h : Fin n → ZMod P => α/2 ≤ ‖ZMod.dft (face univ f h) (φ h)/(P:ℂ)‖)
  refine ⟨B,φ,?_,fun _ hh => (mem_filter.mp hh).2⟩
  have hsum : (𝔼 h, V h) ≤ 𝔼 h, ((if h ∈ B then (1:ℝ) else 0)+α/2) := by
    apply expect_le_expect
    intro h _
    by_cases hm : h ∈ B
    · rw [if_pos hm]
      exact (hle h).trans ((hone h).trans (le_add_of_nonneg_right (by positivity)))
    · rw [if_neg hm,zero_add]
      exact (hle h).trans (le_of_not_ge (fun hgood => hm (mem_filter.mpr ⟨mem_univ _, hgood⟩)))
  have havg : α ≤ 𝔼 h, V h := by rwa [cube_fourier_slices] at hbig
  rw [expect_add_distrib,Fintype.expect_const,
    Fintype.expect_eq_sum_div_card (fun h => if h ∈ B then (1:ℝ) else 0), sum_boole] at hsum
  have hfb : (univ.filter fun h => h ∈ B) = B := by ext; simp
  rw [hfb] at hsum
  apply (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Fin n → ZMod P)))).mp
  linarith only [havg,hsum]

end Erdos138Cube
