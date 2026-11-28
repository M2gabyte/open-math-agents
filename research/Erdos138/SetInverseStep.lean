import Mathlib
import Erdos138.SetInverseLocalCells
import Erdos138.ModularEmbedding
import Erdos138.SetInverseExponents
import Erdos138.SetInversePhase

namespace E138

open Finset Erdos138Cube
open scoped BigOperators Classical ComplexConjugate

local notation "OrdAP" => (fun S : Finset ℕ =>
  ∃ a d l : ℕ, 0 < d ∧ S = image (fun j => a + j*d) (range l))

private theorem setInverse_normalized_copy {p : ℕ} [NeZero p] (k : ℕ) (f : ZMod p → ℂ) :
    cube k f = (∑ x, ∑ h : Fin k → ZMod p, (face univ f h x).re) / (p:ℝ)^(k+1) := by
  simp only [cube, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, div_eq_mul_inv, ← sum_mul, pow_succ, mul_inv_rev]
  ring

set_option maxHeartbeats 1000000 in
/-- The large-ambient degree-k induction step of §18, starting with the
localized cube sum for the twisted function. The three mathematical inputs are
the localized partition and energy (§§16–17), the lower-degree inverse on
disk-valued functions at primes, and the one-AP diameter partition (§5.6).
The prime, its copies, the final ordinary partition and both exponents are constructed. -/
theorem setInverse_degree_step {N k M m ℓ : ℕ} [NeZero N] (hN : N.Prime)
    (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ) (hmℓ : m ≤ 3*k*ℓ)
    {α : ℝ} (hα : 0 < α) (hhalf : α ≤ 1/2)
    (a d : Fin M → ZMod N) (L : Fin M → ℕ)
    (hlen : ∀ i, ℓ ≤ L i ∧ L i ≤ ℓ+1 ∧ L i*L i ≤ N)
    (hinj : ∀ i, Function.Injective (fun j : Fin (L i) => a i + (j.val : ZMod N)*d i))
    (f : ZMod N → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (ψ : ZMod N → ZMod N) :
    let F : ℕ := 2^(2^(k+8))
    let w := (α/2)^F
    let β := α^2/8*w
    let ρ := β/(2:ℝ)^(2*(k+4)^3)
    let τ := ρ/(2*(k:ℝ))
    let s := τ^(2^(2^(k+9)) : ℕ)
    let u := α^(2^(2^(k+10)) : ℕ)
    let K : ℕ := k.factorial^2 * 2^((k+1)^2)
    let Q (i : Fin M) := (range (L i)).image (fun j : ℕ => a i + (j : ZMod N)*d i)
    let g (x : ZMod N) := f x * ZMod.stdAddChar (ψ x)
    let G (i : Fin M) (x : ZMod N) := if x ∈ Q i then g x else 0
    (N:ℝ)^w < (m:ℝ)+2 → 2 < (N:ℝ)^u →
    (Set.univ : Set (Fin M)).PairwiseDisjoint Q → univ.biUnion Q = univ →
    β/(2:ℝ)^(2*(k+3)^3+1) * M * (ℓ:ℝ)^(k+1) ≤
      ∑ i, ∑ x, ∑ h : Fin k → ZMod N, (face univ (G i) h x).re →
    (∀ (p : ℕ) [NeZero p], p.Prime → 2 < (p:ℝ)^s →
      ∀ h : ZMod p → ℂ, (∀ x, ‖h x‖ ≤ 1) → τ < cube k h →
      ∃ R : Finpartition (range p), (∀ U ∈ R.parts, OrdAP U) ∧
        (R.parts.card : ℝ) ≤ (p:ℝ)^(1-s) ∧ s*p ≤ ∑ U ∈ R.parts, ‖∑ x ∈ U, h (x : ZMod p)‖) →
    (∀ U : Finset ℕ, U ⊆ range N → OrdAP U → (2:ℝ)^(2^(40*k^2) : ℕ) < U.card →
      ∀ n : ℕ, n ≤ U.card → (U.card:ℝ)^(1-1/(K:ℝ)) ≤ n →
      ∃ R : Finpartition U, R.parts.card ≤ n ∧ (∀ V ∈ R.parts, OrdAP V) ∧
        ∀ V ∈ R.parts, ∃ b : ZMod N, ∀ x ∈ V, ∃ t : ℤ,
          ψ (x : ZMod N) = b+(t : ZMod N) ∧ |(t:ℝ)| ≤ N/(U.card:ℝ)^(1/(K:ℝ))) →
    ∃ H : Finpartition (range N), (∀ V ∈ H.parts, OrdAP V) ∧
      (H.parts.card : ℝ) ≤ (N:ℝ)^(1-u) ∧
      u*N ≤ ∑ V ∈ H.parts, ‖∑ x ∈ V, f (x : ZMod N)‖ := by
  intro F w β ρ τ s u K Q g G hwidth hlarge hdis hcover henergy ih h56
  let e := α^(8*F^3)
  obtain ⟨_,_,he,h64,hτ,hτ1,_,hew,hes,hγ,hu,h12,hK,hT⟩ :=
    setInverse_induction_exponents (show 1 ≤ k by omega) hα hhalf
  change 0 < e at he
  change e ≤ 1/64 at h64
  change e ≤ w at hew
  change e ≤ s at hes
  change e ≤ ρ*s/2 at hγ
  change u ≤ e^8 at hu
  have hK1 : 1 ≤ (K:ℝ) := by
    exact_mod_cast (show 0 < K by dsimp [K]; positivity)
  obtain ⟨p,hp,hprime⟩ := exists_prime_modular_copy hN hk hℓ
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hlo,hhistrict,hcopy⟩ := hprime
  have hhi := hhistrict.le
  have hkℓ : 2*ℓ ≤ k*ℓ := Nat.mul_le_mul_right ℓ hk
  have hpL (i : Fin M) : L i < p := by have := (hlen i).2.1; omega
  have hpR (i : Fin M) : (p:ℝ) ≤ (2*k:ℝ)*L i := by
    exact_mod_cast hhi.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hlen i).1)
  have hpwidth : (N:ℝ)^w ≤ 12*(k:ℝ)*p := by
    have hm : m+2 ≤ 12*k*p := by
      have hkp : 1 ≤ k*p := Nat.mul_pos (by omega) hp.pos
      have hlp : ℓ ≤ p := by omega
      nlinarith only [hmℓ,hkp,Nat.mul_le_mul_left k hlp]
    exact hwidth.le.trans (by exact_mod_cast hm)
  have hNR : 1 ≤ (N:ℝ) := by exact_mod_cast hN.pos
  have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr hN.pos
  let X := (N:ℝ)^(e^4)
  let Z := (N:ℝ)^(3*u)
  obtain ⟨hbig,hTX,hZX,hπ,hcount⟩ := setInverse_length_budget hNR
    (by exact_mod_cast hp.pos : 1 ≤ (p:ℝ)) (Nat.cast_pos.mpr (by omega : 0 < k)) hK1
    he h64 hu hew hes h12 hK hT hpwidth hlarge
  have hg (x) : ‖g x‖ ≤ 1 := by simpa [g, norm_mul] using hf x
  have hi (i : Fin M) : Set.InjOn (fun j : ℕ => a i+(j : ZMod N)*d i) (range (L i)) := by
    intro x hx y hy heq
    exact congrArg Fin.val (hinj i (show (fun j : Fin (L i) => a i + (j.val : ZMod N)*d i)
      ⟨x,mem_range.mp hx⟩ = _ from heq) (a₂ := ⟨y,mem_range.mp hy⟩))
  have hcard (i) : (Q i).card = L i := (card_image_of_injOn (hi i)).trans (card_range _)
  have hsize (i) : ℓ ≤ (Q i).card ∧ (Q i).card ≤ ℓ+1 := hcard i ▸ ⟨(hlen i).1,(hlen i).2.1⟩
  let S (i : Fin M) := ∑ x, ∑ h : Fin k → ZMod N, (face univ (G i) h x).re
  let I := univ.filter fun i => (2*(k:ℝ))^k*ρ < S i/(ℓ:ℝ)^(k+1)
  have hlocal := setInverse_many_local_cubes (show 1 ≤ k by omega) hℓ Q hsize g hg
    (show 0 ≤ β by dsimp only [β,w]; positivity)
  have hsel : 2*ρ*M ≤ (I.card:ℝ) ∧ ρ*(∑ i, ((Q i).card:ℝ)) ≤ ∑ i ∈ I, ((Q i).card:ℝ) ∧
      ∀ i ∈ I, ∀ p' : ℝ, 0 < p' → p' ≤ 2*(k:ℝ)*ℓ → τ < S i/p'^(k+1) := by
    simpa only [I,S,face,powerset_univ,alternate,starRingEnd_apply,G] using
      hlocal (by simpa only [face,powerset_univ,alternate,starRingEnd_apply,G] using henergy)
  have htot : (∑ i, ((Q i).card : ℝ)) = N := by
    exact_mod_cast (show (∑ i, (Q i).card) = N by
      rw [← card_biUnion (by simpa using hdis), hcover, card_univ, ZMod.card])
  have hweight := hsel.2.1
  rw [htot] at hweight
  simp_rw [hcard] at hweight
  let h (i : Fin M) (z : ZMod p) := if z.val < L i then g (a i+(z.val : ZMod N)*d i) else 0
  have hcopied (i : Fin M) (hI : i ∈ I) : τ < cube k (h i) := by
    have hraw := hcopy (L i) (hlen i).2.1 (modular_copy_short_of_sq_le hN.pos (hlen i).2.2)
      (a i) (d i) (hinj i) k g
    have heq : S i = ∑ x, ∑ v : Fin k → ZMod p, (face univ (h i) v x).re := by
      simpa only [S,face,powerset_univ,alternate,G,Q,h] using hraw
    rw [setInverse_normalized_copy, ← heq]
    exact hsel.2.2 i hI p (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hhi.trans_eq (Nat.mul_assoc ..).symm)
  let φ (i : Fin M) (j : ℕ) := (a i+(j : ZMod N)*d i).val
  have hrep (i : Fin M) : (range (L i)).image (φ i) = (Q i).image ZMod.val := by
    simp only [Q,φ,image_image,Function.comp_def]
  have hsep : (Set.univ : Set (Fin M)).PairwiseDisjoint (fun i => (range (L i)).image (φ i)) := by
    intro i _ j _ hij
    change Disjoint ((range (L i)).image (φ i)) ((range (L j)).image (φ j))
    rw [hrep, hrep, disjoint_image (ZMod.val_injective N)]
    exact hdis (Set.mem_univ _) (Set.mem_univ _) hij
  have hall : univ.biUnion (fun i => (range (L i)).image (φ i)) = range N := by
    simp_rw [hrep]; rw [← biUnion_image, hcover]
    ext j
    constructor
    · rintro hj
      obtain ⟨x,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr x.val_lt
    · exact fun hj => mem_image.mpr ⟨(j:ZMod N),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
  obtain ⟨P,hP,hc,hmass⟩ := setInverse_induct_and_clip hp a d L (fun x => g (x:ZMod N))
    (fun x => hg _) I (ρ := ρ) (τ := τ) hτ.le (by linarith only [hτ1]) hpL hpR
    (fun i _ hx _ hy heq => hi i hx hy (ZMod.val_injective N heq)) hsep hall hweight
    (fun i hI => by simpa only [mem_range, ZMod.natCast_zmod_val, h] using hcopied i hI)
    (fun hp' => ih p hp' hbig)
  have hX : 1 ≤ X := Real.one_le_rpow hNR (pow_nonneg he.le _)
  have hZeq : Z = ((N:ℝ)^u)^3 := by
    dsimp only [Z]; rw [mul_comm]; exact Real.rpow_mul_natCast hN0.le u 3
  have hZ : 1 ≤ Z := hZeq ▸ one_le_pow₀ (by linarith only [hlarge])
  obtain ⟨H,hH,hcH,hD⟩ := setInverse_flatten_phase P hP (fun x => f (x:ZMod N)) (fun _ => hf _)
    (fun x => ψ (x:ZMod N)) hK1 hX hZ he.le hTX hZX hπ h56
  refine ⟨H,hH,?_,?_⟩
  · have hpc : (P.parts.card:ℝ)*X ≤ N/Z :=
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hX)).trans hcount
    calc
      _ ≤ N/Z+2*N/Z := hcH.trans (add_le_add hpc le_rfl)
      _ = 3*N/Z := by ring
      _ ≤ (N:ℝ)^(1-u) := setInverse_partition_count hN0 hlarge
  · have hue : u ≤ e := hu.trans (pow_le_of_le_one he.le (by linarith only [h64]) (by decide))
    change (ρ*s)*N ≤ ∑ U ∈ P.parts, ‖∑ x ∈ U, f (x:ZMod N)*ZMod.stdAddChar (ψ (x:ZMod N))‖ at hmass
    linarith only [hmass,hD,mul_le_mul_of_nonneg_right hγ hN0.le,
      mul_le_mul_of_nonneg_right hue hN0.le]

end E138
