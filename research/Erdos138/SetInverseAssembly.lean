import Mathlib
import Erdos138.ComplexCube
import Erdos138.Restrict
import Erdos138.ModularRefinement

namespace E138

open Finset
open scoped BigOperators Classical

local notation "OrdAP" => (fun S : Finset ℕ =>
  ∃ a d l : ℕ, 0 < d ∧ S = image (fun j => a + j*d) (range l))
local notation "ModAP" => (fun (N : ℕ) (S : Finset ℕ) =>
  ∃ (a d : ZMod N) (l : ℕ),
    Set.InjOn (fun j : ℕ => a + (j : ZMod N)*d) (range l : Finset ℕ) ∧
    S = image (fun j : ℕ => ZMod.val (a + (j : ZMod N)*d)) (range l))

private theorem setInverse_image_eq {A B S : Finset ℕ} {φ : ℕ → ℕ}
    (hi : Set.InjOn φ S) (hA : A ⊆ S) (hB : B ⊆ S)
    (h : A.image φ = B.image φ) : A = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, he⟩ := mem_image.mp (h ▸ mem_image_of_mem φ hx : φ x ∈ B.image φ)
    exact hi (hB hy) (hA hx) he ▸ hy
  · intro hx
    obtain ⟨y, hy, he⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem φ hx : φ x ∈ A.image φ)
    exact hi (hA hy) (hB hx) he ▸ hy

private theorem setInverse_image_partition {S : Finset ℕ} (R : Finpartition S)
    (φ : ℕ → ℕ) (hi : Set.InjOn φ S) :
    ∃ T : Finpartition (S.image φ), T.parts = R.parts.image (fun U => U.image φ) := by
  let parts := R.parts.image (fun U => U.image φ)
  refine ⟨Finpartition.ofExistsUnique parts ?_ ?_ ?_, rfl⟩
  · intro B hB
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hB
    exact image_subset_image (R.subset hU)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨U,hU,huniq⟩ := R.existsUnique_mem hx
    refine ⟨U.image φ, ⟨mem_image_of_mem _ hU.1, mem_image_of_mem _ hU.2⟩, ?_⟩
    rintro B ⟨hB,hy⟩
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    obtain ⟨z,hz,he⟩ := mem_image.mp hy
    have := hi (R.subset hV hz) hx he
    exact congrArg (fun U : Finset ℕ => U.image φ) (huniq V ⟨hV,this ▸ hz⟩)
  · intro he
    obtain ⟨U,hU,hu⟩ := mem_image.mp he
    exact ((R.nonempty_of_mem_parts hU).image φ).ne_empty hu

/-- Apply an interval diameter partition to a proper ordinary AP. Composition
with its affine coordinate preserves the polynomial degree bound, the piece
count, and the signed modular displacements on the resulting pieces. -/
theorem setInverse_affine_phase_partition {P k : ℕ} {T K : ℝ}
    (carve : ∀ q : Polynomial (ZMod P), q.natDegree ≤ k →
      ∀ l : ℕ, l ≤ P → T < (l:ℝ) → ∀ n : ℕ, n ≤ l → (l:ℝ)^(1-1/K) ≤ n →
      ∃ R : Finpartition (range l), R.parts.card ≤ n ∧ (∀ U ∈ R.parts, OrdAP U) ∧
        ∀ U ∈ R.parts, ∃ b : ZMod P, ∀ x ∈ U, ∃ t : ℤ,
          q.eval (x:ZMod P) = b+(t:ZMod P) ∧ |(t:ℝ)| ≤ P/(l:ℝ)^(1/K)) :
    ∀ q : Polynomial (ZMod P), q.natDegree ≤ k →
      ∀ U : Finset ℕ, U ⊆ range P → OrdAP U → T < (U.card:ℝ) →
      ∀ n : ℕ, n ≤ U.card → (U.card:ℝ)^(1-1/K) ≤ n →
      ∃ H : Finpartition U, H.parts.card ≤ n ∧ (∀ V ∈ H.parts, OrdAP V) ∧
        ∀ V ∈ H.parts, ∃ b : ZMod P, ∀ x ∈ V, ∃ t : ℤ,
          q.eval (x:ZMod P) = b+(t:ZMod P) ∧ |(t:ℝ)| ≤ P/(U.card:ℝ)^(1/K) := by
  intro q hq U hU hAP hT n hn hpow
  obtain ⟨a,d,l,hd,rfl⟩ := hAP
  let φ (j : ℕ) := a+j*d
  have hφ : Function.Injective φ := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hc : ((range l).image φ).card = l := (card_image_of_injective _ hφ).trans (card_range _)
  have hl : l ≤ P := hc ▸ (card_le_card hU).trans_eq (card_range P)
  let lin : Polynomial (ZMod P) := Polynomial.C (a:ZMod P)+Polynomial.X*Polynomial.C (d:ZMod P)
  have hlin : lin.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_mul_C_le ..).trans Polynomial.natDegree_X_le))
  have hdeg : (q.comp lin).natDegree ≤ k := Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left q.natDegree hlin).trans (by simpa using hq)
  have heval (x : ℕ) : (q.comp lin).eval (x:ZMod P) = q.eval ((φ x:ℕ):ZMod P) := by
    simp only [Polynomial.eval_comp,lin,φ,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,Nat.cast_add,Nat.cast_mul]
  obtain ⟨R,hnum,hord,hdiam⟩ := carve (q.comp lin) hdeg l hl (hc ▸ hT) n (hc ▸ hn) (hc ▸ hpow)
  obtain ⟨H,hH⟩ := setInverse_image_partition R φ hφ.injOn
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [hH]; exact card_image_le.trans hnum
  · intro V hV
    obtain ⟨W,hW,rfl⟩ := mem_image.mp (hH ▸ hV)
    obtain ⟨b,e,m,he,rfl⟩ := hord W hW
    refine ⟨a+b*d,e*d,m,Nat.mul_pos he hd,?_⟩
    rw [image_image]
    exact image_congr fun j _ => by dsimp [φ]; ring
  · intro V hV
    obtain ⟨W,hW,rfl⟩ := mem_image.mp (hH ▸ hV)
    obtain ⟨b,hb⟩ := hdiam W hW
    refine ⟨b,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,ht'⟩ := hb j hj
    exact ⟨t,(heval j).symm.trans ht,by rwa [hc]⟩

private theorem setInverse_clip_range (b d l L : ℕ) (hd : 0 < d) :
    ∃ c m : ℕ, ((range l).image (fun j => b+j*d)) ∩ range L =
      (range m).image (fun j => c+j*d) := by
  obtain ⟨c,m,h⟩ := Erdos138Restriction.clip_interval (b+1) d l L hd
  have hc (j : ℕ) (hj : j ∈ range m) : 0 < c := by
    have hz : 0 ∈ range m := mem_range.mpr (by have := mem_range.mp hj; omega)
    have hm := mem_image_of_mem (fun t => c+t*d) hz
    rw [← h] at hm
    have hh : 1 ≤ c := by simpa using (mem_Icc.mp (mem_inter.mp hm).2).1
    omega
  refine ⟨c-1,m,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨⟨j,hj,rfl⟩,hx⟩ := (show (∃ j ∈ range l, b+j*d = x) ∧ x ∈ range L by
      simpa only [mem_inter, mem_image] using hx)
    have hm : b+1+j*d ∈ ((range l).image (fun t => b+1+t*d)) ∩ Icc 1 L :=
      mem_inter.mpr ⟨mem_image_of_mem _ hj,mem_Icc.mpr (by have := mem_range.mp hx; omega)⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp (h ▸ hm)
    exact mem_image.mpr ⟨v,hv,by have := hc v hv; omega⟩
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hm := mem_image_of_mem (fun v => c+v*d) hj
    rw [← h] at hm
    obtain ⟨⟨v,hv,he⟩,hh⟩ := (show (∃ v ∈ range l, b+1+v*d = c+j*d) ∧
        c+j*d ∈ Icc 1 L by simpa only [mem_inter, mem_image] using hm)
    have := hc j hj
    exact mem_inter.mpr ⟨mem_image.mpr ⟨v,hv,by omega⟩,
      mem_range.mpr (by have := (mem_Icc.mp hh).2; omega)⟩

/-- Clip ordinary cells of the embedded prime to the copy interval and carry
them back along the affine coordinate. Empty pieces disappear, the count can
only decrease, and each complex cell sum keeps its full contribution. -/
theorem setInverse_clip_copy {N p L : ℕ} [NeZero N] [NeZero p] (hLp : L < p)
    (a d : ZMod N) (g : ℕ → ℂ) (R : Finpartition (range p))
    (hR : ∀ U ∈ R.parts, OrdAP U) :
    let J := range L
    let φ (j : ℕ) := (a + (j : ZMod N)*d).val
    let h (z : ZMod p) := if z.val ∈ J then g (φ z.val) else 0
    Set.InjOn φ J →
    ∃ T : Finpartition (J.image φ),
      (∀ V ∈ T.parts, ModAP N V) ∧ T.parts.card ≤ R.parts.card ∧
      (∑ V ∈ T.parts, ‖∑ x ∈ V, g x‖) = ∑ U ∈ R.parts, ‖∑ x ∈ U, h (x : ZMod p)‖ := by
  intro J φ h hi
  have hJ : J ⊆ range p := range_mono hLp.le
  let C := R.restrict hJ
  obtain ⟨T,hT⟩ := setInverse_image_partition C φ hi
  have hinj : Set.InjOn (fun U : Finset ℕ => U.image φ) C.parts := by
    intro U hU V hV he
    exact setInverse_image_eq hi (C.subset hU) (C.subset hV) he
  refine ⟨T, ?_, ?_, ?_⟩
  · intro V hV
    rw [hT] at hV
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hV
    have hsub := C.subset hU
    have hm := mem_of_mem_erase hU
    obtain ⟨W,hW,he⟩ := mem_image.mp hm
    obtain ⟨b,e,l,hepos,hr⟩ := hR W hW
    obtain ⟨c,m,hcut⟩ := setInverse_clip_range b e l L hepos
    have hUeq : U = (range m).image (fun j => c+j*e) := by
      change W ∩ J = U at he
      rw [← he, hr]
      exact hcut
    let a' := a + (c : ZMod N)*d
    let d' := (e : ZMod N)*d
    have hf (j : ℕ) : a' + (j : ZMod N)*d' = a + ((c+j*e : ℕ) : ZMod N)*d := by
      dsimp only [a', d']; push_cast; ring
    refine ⟨a',d',m,?_,?_⟩
    · intro i hmi j hmj heq
      have hmem (v : ℕ) (hv : v ∈ range m) : c+v*e ∈ J :=
        hsub (hUeq ▸ mem_image_of_mem (fun j => c+j*e) hv)
      change a' + (i : ZMod N)*d' = a' + (j : ZMod N)*d' at heq
      rw [hf, hf] at heq
      have huv := hi (hmem i hmi) (hmem j hmj) (congrArg ZMod.val heq)
      exact Nat.eq_of_mul_eq_mul_right hepos (Nat.add_left_cancel huv)
    · rw [hUeq, image_image]
      exact image_congr fun j _ => (congrArg ZMod.val (hf j)).symm
  · rw [hT, card_image_of_injOn hinj]
    exact (card_le_card (erase_subset _ _)).trans card_image_le
  · rw [hT, sum_image hinj]
    calc
      _ = ∑ U ∈ C.parts, ‖∑ j ∈ U, g (φ j)‖ := by
        apply sum_congr rfl
        intro U hU
        rw [sum_image (hi.mono (C.subset hU))]
      _ = ∑ W ∈ R.parts, ‖∑ j ∈ W ⊓ J, g (φ j)‖ :=
        R.sum_restrict hJ (fun U => ‖∑ j ∈ U, g (φ j)‖) (by simp)
      _ = _ := by
        apply sum_congr rfl
        intro W hW
        congr 1
        rw [show W ⊓ J = W.filter (· ∈ J) by ext x; simp, sum_filter]
        apply sum_congr rfl
        intro j hj
        simp only [h, ZMod.val_natCast_of_lt (mem_range.mp (R.subset hW hj))]

theorem setInverse_sum_bind {S : Finset ℕ} (P : Finpartition S)
    (R : ∀ U ∈ P.parts, Finpartition U) (v : Finset ℕ → ℝ) :
    ∑ V ∈ (P.bind R).parts, v V =
      ∑ U ∈ P.parts.attach, ∑ V ∈ (R U.val U.property).parts, v V :=
  Finpartition.sum_combine (fun U : P.parts => R U.val U.property) P.supIndep.attach v

theorem setInverse_norm_refine {S : Finset ℕ} (R : Finpartition S) (g : ℕ → ℂ) :
    ‖∑ x ∈ S, g x‖ ≤ ∑ U ∈ R.parts, ‖∑ x ∈ U, g x‖ := by
  conv_lhs => rw [← R.biUnion_parts, sum_biUnion R.disjoint]
  exact norm_sum_le _ _

/-- Lemma 5.13 with constant three from the checked single-progression
refinement. The same refinement increases the sum of the complex discrepancies. -/
theorem setInverse_modular_to_ordinary {N : ℕ} [NeZero N] (P : Finpartition (range N))
    (hP : ∀ U ∈ P.parts, ModAP N U) (g : ℕ → ℂ) :
    ∃ T : Finpartition (range N), (∀ V ∈ T.parts, OrdAP V) ∧
      (T.parts.card : ℝ) ≤ 3*Real.sqrt ((P.parts.card : ℝ)*N) ∧
      (∑ U ∈ P.parts, ‖∑ x ∈ U, g x‖) ≤ ∑ V ∈ T.parts, ‖∑ x ∈ V, g x‖ := by
  have single (U : Finset ℕ) (hU : U ∈ P.parts) :
      ∃ R : Finpartition U, (R.parts.card : ℝ) ≤ 3*Real.sqrt (U.card : ℝ) ∧
        ∀ V ∈ R.parts, OrdAP V := by
    obtain ⟨a,d,l,hi,rfl⟩ := hP U hU
    obtain ⟨R, hc,e,he,_,hR⟩ := modular_progression_refinement a d hi
    have hinj : Set.InjOn (fun j : ℕ => (a + (j : ZMod N)*d).val) (range l) :=
      fun _ hx _ hy h => hi hx hy (ZMod.val_injective N h)
    refine ⟨R, ?_, ?_⟩
    · rw [card_image_of_injOn hinj, card_range]
      have hr : (l.sqrt : ℝ) ≤ Real.sqrt (l : ℝ) :=
        (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.sqrt_le' l)
      exact (by exact_mod_cast hc : (R.parts.card : ℝ) ≤ 3*(l.sqrt : ℝ)).trans (by linarith)
    · intro V hV
      obtain ⟨b,m,_,hm⟩ := hR V hV
      exact ⟨b,e,m,he,hm⟩
  choose R hc hR using single
  refine ⟨P.bind R, fun V hV => ?_, ?_, ?_⟩
  · obtain ⟨U,hU,hm⟩ := Finpartition.mem_bind.mp hV
    exact hR U hU V hm
  · rw [P.card_bind, Nat.cast_sum]
    calc
      _ ≤ ∑ U ∈ P.parts.attach, 3*Real.sqrt (U.val.card : ℝ) :=
        sum_le_sum fun U _ => hc U.val U.property
      _ = 3*∑ U ∈ P.parts, Real.sqrt (U.card : ℝ) := by
        rw [← mul_sum, sum_attach P.parts (fun U => Real.sqrt (U.card : ℝ))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
        apply (Real.le_sqrt (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mpr
        have htotal : (∑ U ∈ P.parts, (U.card : ℝ)) = N := by
          exact_mod_cast P.sum_card_parts.trans (card_range N)
        simpa only [one_mul, one_pow, sum_const, nsmul_one, Real.sq_sqrt (Nat.cast_nonneg _),
          htotal] using sum_mul_sq_le_sq_mul_sq P.parts (fun _ => (1 : ℝ))
            (fun U => Real.sqrt (U.card : ℝ))
  · rw [setInverse_sum_bind, ← sum_attach P.parts (fun U => ‖∑ x ∈ U, g x‖)]
    exact sum_le_sum fun U _ => setInverse_norm_refine (R U.val U.property) g

/-- Apply the complex degree-(k-1) induction hypothesis at the embedded prime.
The copy uses coordinates 0 through Lᵢ−1. The conclusion is an
actual partition of the original representatives into proper ordinary APs. -/
theorem setInverse_induct_and_clip {N p k M : ℕ} [NeZero N] [NeZero p]
    (hp : p.Prime) (a d : Fin M → ZMod N) (L : Fin M → ℕ)
    (g : ℕ → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (I : Finset (Fin M)) {ρ τ : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hLp : ∀ i, L i < p) (hpL : ∀ i, (p : ℝ) ≤ (2*k : ℝ)*L i) :
    let s := τ^(2^(2^(k+9)) : ℕ)
    let φ (i : Fin M) (j : ℕ) := (a i + (j : ZMod N)*d i).val
    let Q (i : Fin M) := (range (L i)).image (φ i)
    let h (i : Fin M) (z : ZMod p) := if z.val ∈ range (L i) then g (φ i z.val) else 0
    (∀ i, Set.InjOn (φ i) (range (L i) : Finset ℕ)) →
    (Set.univ : Set (Fin M)).PairwiseDisjoint Q → univ.biUnion Q = range N →
    ρ*(N:ℝ) ≤ ∑ i ∈ I, (L i : ℝ) →
    (∀ i ∈ I, τ < Erdos138Cube.cube k (h i)) →
    (p.Prime → ∀ f : ZMod p → ℂ, (∀ z, ‖f z‖ ≤ 1) → τ < Erdos138Cube.cube k f →
      ∃ R : Finpartition (range p), (∀ U ∈ R.parts, OrdAP U) ∧
        (R.parts.card : ℝ) ≤ (p : ℝ)^(1-s) ∧ s*p ≤ ∑ U ∈ R.parts, ‖∑ x ∈ U, f (x : ZMod p)‖) →
    ∃ T : Finpartition (range N), (∀ U ∈ T.parts, OrdAP U) ∧
      (T.parts.card : ℝ) ≤ 3*Real.sqrt (((2*k : ℝ)*N/(p:ℝ)^s)*N) ∧
      (ρ*s)*(N:ℝ) ≤ ∑ U ∈ T.parts, ‖∑ x ∈ U, g x‖ := by
  intro s φ Q h hinj hdis hcover hweight hcube ih
  have hs0 : 0 ≤ s := pow_nonneg hτ _
  have hs1 : s ≤ 1 := pow_le_one₀ hτ hτ1
  have hp0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hcost : 1 ≤ (p : ℝ)^(1-s) := Real.one_le_rpow (by exact_mod_cast hp.pos) (by linarith)
  have each (i : Fin M) : ∃ T : Finpartition (Q i), (∀ V ∈ T.parts, ModAP N V) ∧
      (T.parts.card : ℝ) ≤ (p : ℝ)^(1-s) ∧
      (i ∈ I → s*(L i : ℝ) ≤ ∑ V ∈ T.parts, ‖∑ x ∈ V, g x‖) := by
    have hr : ∃ R : Finpartition (range p), (∀ U ∈ R.parts, OrdAP U) ∧
        (R.parts.card : ℝ) ≤ (p : ℝ)^(1-s) ∧
        (i ∈ I → s*p ≤ ∑ U ∈ R.parts, ‖∑ x ∈ U, h i (x : ZMod p)‖) := by
      by_cases hi : i ∈ I
      · have hdisk (z : ZMod p) : ‖h i z‖ ≤ 1 := by
          dsimp only [h]; split
          · exact hg _
          · simp
        obtain ⟨R,hR,hc,hm⟩ := ih hp (h i) hdisk (hcube i hi)
        exact ⟨R,hR,hc,fun _ => hm⟩
      · have hn : range p ≠ (⊥ : Finset ℕ) := by simpa using hp.ne_zero
        refine ⟨Finpartition.indiscrete hn, ?_, ?_, fun hmem => (hi hmem).elim⟩
        · intro U hU
          have : U = range p := mem_singleton.mp hU
          exact ⟨0,1,p,by decide,by simpa using this⟩
        · simpa [Finpartition.indiscrete] using hcost
    obtain ⟨R,hR,hc,hm⟩ := hr
    obtain ⟨T,hT,hcount,heq⟩ := setInverse_clip_copy (hLp i) (a i) (d i) g R hR (hinj i)
    refine ⟨T,hT,(Nat.cast_le.mpr hcount).trans hc,fun hi => ?_⟩
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (hLp i).le) hs0).trans (hm hi)
  choose R hR hc hm using each
  have hdis' : univ.SupIndep Q := supIndep_iff_pairwiseDisjoint.mpr (by simpa using hdis)
  have hunion : univ.sup Q = range N := (sup_eq_biUnion ..).trans hcover
  let P := (Finpartition.combine R hdis').copy hunion
  have hP : ∀ U ∈ P.parts, ModAP N U := by
    intro U hU
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hU
    exact hR i U hi
  have hlen : (∑ i, (L i : ℝ)) = N := by
    have hcard (i : Fin M) : (Q i).card = L i := by
      rw [show Q i = (range (L i)).image (φ i) from rfl, card_image_of_injOn (hinj i), card_range]
    exact_mod_cast (show (∑ i, L i) = N by
      simp_rw [← hcard]; rw [← card_biUnion hdis'.pairwiseDisjoint, hcover, card_range])
  have hpc : (P.parts.card : ℝ) ≤ (2*k : ℝ)*N/(p:ℝ)^s := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hp0 _)).mpr
    have hcount : (P.parts.card : ℝ) = ∑ i, ((R i).parts.card : ℝ) := by
      simpa [P, nsmul_one] using Finpartition.sum_combine R hdis' (fun _ => (1 : ℝ))
    rw [hcount, sum_mul, ← hlen, mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ ≤ (p:ℝ)^(1-s) * (p:ℝ)^s := mul_le_mul_of_nonneg_right (hc i) (Real.rpow_nonneg hp0.le _)
      _ = (p:ℝ) := by rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
      _ ≤ _ := hpL i
  obtain ⟨T,hT,hcount,htwist⟩ := setInverse_modular_to_ordinary P hP g
  refine ⟨T,hT,hcount.trans (by gcongr), le_trans ?_ htwist⟩
  change _ ≤ ∑ U ∈ (Finpartition.combine R hdis').parts, ‖∑ x ∈ U, g x‖
  rw [Finpartition.sum_combine]
  calc
    _ = s*(ρ*N) := by ring
    _ ≤ ∑ i ∈ I, s*(L i : ℝ) := by rw [← mul_sum]; gcongr
    _ ≤ ∑ i ∈ I, ∑ U ∈ (R i).parts, ‖∑ x ∈ U, g x‖ := sum_le_sum fun i hi => hm i hi
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

end E138
