import Mathlib
import Erdos138.ComplexCube

namespace E138

open Finset
open scoped BigOperators Classical

/-- Largest odd common side below the Corollary 16.11 width. It also obeys
the square-root restriction of Proposition 17.7. -/
theorem setInverse_odd_box_side {N : ℕ} (hN : 0 < N) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2) :
    ∃ m : ℕ, Odd m ∧ 0 < m ∧ (m:ℝ) ≤ (N:ℝ)^w ∧ (N:ℝ)^w < (m:ℝ)+2 ∧ m*m ≤ N := by
  let x := (N:ℝ)^w
  have hNR : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hx : 1 ≤ x := Real.one_le_rpow hNR hw
  let l := ⌊(x-1)/2⌋₊
  have hfloor : (l:ℝ) ≤ (x-1)/2 := Nat.floor_le (by linarith)
  have hceil : (x-1)/2 < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : ((2*l+1:ℕ):ℝ) ≤ x := by push_cast; linarith
  refine ⟨2*l+1, ⟨l,rfl⟩,by omega,hm,by push_cast; linarith,?_⟩
  have hroot : x ≤ Real.sqrt (N:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hNR hw'
  have hs := pow_le_pow_left₀ (by positivity) (hm.trans hroot) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _), sq] at hs
  exact_mod_cast hs

/-- Crop a rectangular spectral box to any prescribed common side m, including
the odd side needed by Proposition 17.7. The bound includes mass at the ends
of every coordinate. Overlap costs at most a factor of two per direction. -/
theorem setInverse_equal_side_energy {r m : ℕ} (hm : 0 < m) (L : Fin r → ℕ)
    (hL : ∀ i, m ≤ L i) (v : ((i : Fin r) → Fin (L i)) → ℂ)
    {w σ : ℝ} (hw : 0 ≤ w) (hσ : 0 ≤ σ)
    (hgood : w * (∏ i, (L i : ℝ)) ≤
      ((univ.filter fun x => σ ≤ ‖v x‖).card : ℝ)) :
    ∃ (b : Fin r → ℕ) (hb : ∀ i, b i + m ≤ L i),
      (w*σ^2/(2:ℝ)^r)*(m:ℝ)^r ≤ ∑ j : Fin r → Fin m,
        ‖v (fun i => ⟨b i+(j i).val, by have := (j i).isLt; have := hb i; omega⟩)‖^2 := by
  let c (i : Fin r) := (L i-1)/m+1
  let B := (i : Fin r) → Fin (c i)
  let J := Fin r → Fin m
  let A := (i : Fin r) → Fin (L i)
  let b (u : B) (i : Fin r) := min ((u i).val*m) (L i-m)
  have hb (u : B) (i : Fin r) : b u i+m ≤ L i := by
    have hh : b u i ≤ L i-m := min_le_right ..; have := hL i; omega
  let shift (p : B × J) : A := fun i =>
    ⟨b p.1 i+(p.2 i).val, by have := (p.2 i).isLt; have := hb p.1 i; omega⟩
  have hsurj : Function.Surjective shift := by
    intro x
    let u : B := fun i => ⟨(x i).val/m,
      Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (x i).isLt; omega))⟩
    have hleft (i) : b u i ≤ (x i).val := (min_le_left ..).trans (Nat.div_mul_le_self ..)
    have hright (i) : (x i).val < b u i+m := by
      have := Nat.lt_div_mul_add (a := (x i).val) hm
      have := (x i).isLt; have := hL i
      dsimp only [b,u]; omega
    refine ⟨(u,fun i => ⟨(x i).val-b u i, by have := hright i; omega⟩),?_⟩
    funext i
    exact Fin.ext (Nat.add_sub_of_le (hleft i))
  have hcover : univ.image shift = univ := by
    ext x
    obtain ⟨p,rfl⟩ := hsurj x
    simp only [mem_univ, iff_true]; exact mem_image_of_mem _ (mem_univ _)
  let E (x : A) := ‖v x‖^2
  have hsum : w*σ^2*(∏ i, (L i : ℝ)) ≤ ∑ u : B, ∑ j : J, E (shift (u,j)) := calc
    _ = (w*(∏ i, (L i : ℝ)))*σ^2 := by ring
    _ ≤ ((univ.filter fun x => σ ≤ ‖v x‖).card:ℝ)*σ^2 :=
      mul_le_mul_of_nonneg_right hgood (sq_nonneg _)
    _ = ∑ _ ∈ univ.filter (fun x => σ ≤ ‖v x‖), σ^2 := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x => σ ≤ ‖v x‖), E x := sum_le_sum fun x hx =>
      pow_le_pow_left₀ hσ (mem_filter.mp hx).2 2
    _ ≤ ∑ x : A, E x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sq_nonneg _)
    _ ≤ ∑ p : B × J, E (shift p) := by
      conv_lhs => rw [← hcover]
      exact sum_image_le_of_nonneg (fun x _ => sq_nonneg (‖v x‖))
    _ = _ := Fintype.sum_prod_type _
  have hci (i) : c i*m ≤ 2*L i := by
    dsimp only [c]; rw [Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (L i-1) m; have := hL i; omega
  have hcnt : Fintype.card B*m^r ≤ 2^r*(∏ i, L i) := calc
    _ = ∏ i, c i*m := by simp [B,prod_mul_distrib,Fintype.card_pi]
    _ ≤ ∏ i, 2*L i := prod_le_prod' (fun i _ => hci i)
    _ = _ := by simp [prod_mul_distrib]
  have ha : (Fintype.card B : ℝ)*(m:ℝ)^r ≤ (2:ℝ)^r*(∏ i, (L i:ℝ)) := by exact_mod_cast hcnt
  have : Nonempty B := ⟨fun _ => ⟨0,Nat.zero_lt_succ _⟩⟩
  have havg : (∑ _ : B, (w*σ^2/(2:ℝ)^r)*(m:ℝ)^r) ≤ ∑ u : B, ∑ j : J, E (shift (u,j)) := by
    apply le_trans _ hsum
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc
      _ = (w*σ^2/(2:ℝ)^r)*((Fintype.card B:ℝ)*m^r) := by ring
      _ ≤ (w*σ^2/(2:ℝ)^r)*((2:ℝ)^r*(∏ i, (L i:ℝ))) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by field_simp
  obtain ⟨u,_,h⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨b u,hb u,h⟩

/-- Coordinate form of the box passage on p. 583. In degree r+1 the Fourier
coefficient is that of an r-direction derivative; restriction keeps the same
frequency model and the same common difference on the chosen odd subbox. -/
theorem setInverse_cor16_box_to_prop17 {N r : ℕ} [NeZero N] {α : ℝ}
    (hα : 0 < α) (hhalf : α ≤ 1/2) (L : Fin r → ℕ) (a : Fin r → ZMod N)
    (d : ZMod N) (f : ZMod N → ℂ) (μ : (Fin r → ZMod N) → ZMod N) :
    let w := (α/2)^(2^(2^(r+9)) : ℕ)
    let dirs (x : (i : Fin r) → Fin (L i)) (i : Fin r) := a i+((x i).val : ZMod N)*d
    let v (x : (i : Fin r) → Fin (L i)) := ZMod.dft
      (Erdos138Cube.face univ f (dirs x)) (μ (dirs x))
    (∀ i, (N:ℝ)^w ≤ L i) →
    w*(∏ i, (L i:ℝ)) ≤ ((univ.filter fun x => α/2*N ≤ ‖v x‖).card : ℝ) →
    ∃ (m : ℕ) (b : Fin r → ℕ) (hb : ∀ i, b i+m ≤ L i),
      Odd m ∧ 0 < m ∧ (m:ℝ) ≤ (N:ℝ)^w ∧ (N:ℝ)^w < (m:ℝ)+2 ∧ m*m ≤ N ∧
      ((α^2/4*w)/(2:ℝ)^r)*(N:ℝ)^2*(m:ℝ)^r ≤ ∑ j : Fin r → Fin m,
        ‖v (fun i => ⟨b i+(j i).val, by have := (j i).isLt; have := hb i; omega⟩)‖^2 := by
  intro w dirs v hwidth hgood
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hw' : w ≤ 1/2 := (pow_le_of_le_one (by positivity : 0 ≤ α/2)
    (by linarith only [hhalf]) (by positivity : (2^(2^(r+9)) : ℕ) ≠ 0)).trans (by linarith)
  obtain ⟨m,hodd,hm,hmw,hceil,hshort⟩ := setInverse_odd_box_side (NeZero.pos N) hw hw'
  have hL (i) : m ≤ L i := by exact_mod_cast hmw.trans (hwidth i)
  obtain ⟨b,hb,he⟩ := setInverse_equal_side_energy hm L hL v hw (by positivity) hgood
  refine ⟨m,b,hb,hodd,hm,hmw,hceil,hshort,le_trans ?_ he⟩
  exact le_of_eq (by ring)

/-- With r=k-1, the elementary cropping loss from Corollary 16.11 still
leaves more than the localized threshold used by the degree step. -/
theorem setInverse_box_loss_budget (r : ℕ) {α w : ℝ} (hw : 0 ≤ w) :
    (α^2/8*w)/(2:ℝ)^(2*((r+1)+3)^3+1) ≤
      ((α^2/4*w)/(2:ℝ)^r)/(2:ℝ)^(2*(r+1)^3) := by
  rw [div_div, ← pow_add]
  calc
    _ ≤ (α^2/4*w)/(2:ℝ)^(2*((r+1)+3)^3+1) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg α]) hw
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by nlinarith : r+2*(r+1)^3 ≤ 2*((r+1)+3)^3+1))

end E138
