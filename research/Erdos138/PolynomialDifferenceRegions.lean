import Mathlib

open Finset Filter
open scoped BigOperators Topology FinsetFamily

namespace E138.PolynomialDifference

variable {m k : ℕ}

/-- Positive-side patterns of an arrangement, with points restricted to `U`.
Taking all points also counts the half-open patterns needed for floor functions. -/
noncomputable def sidePatterns (L : Fin m → Module.Dual ℝ (Fin k → ℝ)) (b : Fin m → ℝ)
    (U : Set (Fin k → ℝ)) : Finset (Finset (Fin m)) := by
  classical
  exact univ.filter fun T => ∃ x ∈ U, ∀ i, i ∈ T ↔ b i < L i x

private theorem realizes_signs {L : Fin m → Module.Dual ℝ (Fin k → ℝ)} {b : Fin m → ℝ}
    {U : Set (Fin k → ℝ)} {S : Finset (Fin m)} (hs : (sidePatterns L b U).Shatters S)
    (p : S → Prop) :
    ∃ x, ∀ i : S, b i < L i x ↔ p i := by
  classical
  let T := S.filter fun i => ∃ I : S, I.val = i ∧ p I
  obtain ⟨v, hv, he⟩ := hs (filter_subset _ _ : T ⊆ S)
  obtain ⟨x, _, hx⟩ := (mem_filter.mp hv).2
  refine ⟨x, fun i => ?_⟩
  have hm := Finset.ext_iff.mp he i.val
  simpa [T, i.property, hx] using hm

private theorem independent_of_shattered {L : Fin m → Module.Dual ℝ (Fin k → ℝ)}
    {b : Fin m → ℝ} {U : Set (Fin k → ℝ)} {S : Finset (Fin m)}
    (hs : (sidePatterns L b U).Shatters S) : LinearIndependent ℝ (fun i : S => L i) := by
  classical
  by_contra hn
  obtain ⟨w, hw, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨x, hx⟩ := realizes_signs hs fun i => 0 < w i
  obtain ⟨y, hy⟩ := realizes_signs hs fun i => w i < 0
  have hpos (i : S) (hi : w i ≠ 0) : 0 < w i * (L i x - L i y) := by
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact mul_pos_of_neg_of_neg hn (sub_neg.mpr
        ((not_lt.mp (mt (hx i).mp hn.not_gt)).trans_lt ((hy i).mpr hn)))
    · exact mul_pos hp (sub_pos.mpr
        ((not_lt.mp (mt (hy i).mp hp.not_gt)).trans_lt ((hx i).mpr hp)))
  have hsum : 0 < ∑ i, w i * (L i x - L i y) := by
    refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ _, hpos j hj⟩
    by_cases hi : w i = 0
    · simp [hi]
    · exact (hpos i hi).le
  have hz := LinearMap.congr_fun hw (x - y)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sub,
    LinearMap.zero_apply] at hz
  exact hsum.ne' (by simpa only [mul_sub, sum_sub_distrib, sub_zero] using hz)

/-- Lemma 17.4, upper bound. For open regions take `U` to be the complement
of the hyperplanes. The strict comparison also gives a fixed convention for
points on the hyperplanes when `U` includes such points. -/
theorem gowers17_4_upper (L : Fin m → Module.Dual ℝ (Fin k → ℝ)) (b : Fin m → ℝ)
    (U : Set (Fin k → ℝ)) :
    (sidePatterns L b U).card ≤ ∑ j ∈ range (k + 1), m.choose j := by
  classical
  let F := sidePatterns L b U
  have hv : F.vcDim ≤ k := by
    apply Finset.sup_le
    intro S hS
    have hn := (independent_of_shattered (mem_shatterer.mp hS)).fintype_card_le_finrank
    simpa [Subspace.dual_finrank_eq, Module.finrank_fin_fun] using hn
  refine F.card_le_card_shatterer.trans (F.card_shatterer_le_sum_vcDim.trans ?_)
  simp only [Fintype.card_fin]
  exact sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_range.mpr (Nat.lt_succ_of_le ((mem_Iic.mp hj).trans hv)))
    (fun _ _ _ => Nat.zero_le _)

/-- The complement of the union of the affine hyperplanes. -/
def offHyperplanes (L : Fin m → Module.Dual ℝ (Fin k → ℝ)) (b : Fin m → ℝ) :
    Set (Fin k → ℝ) := {x | ∀ i, L i x ≠ b i}

/-- The intersection of the open half-spaces prescribed by a sign pattern. -/
def signChamber (L : Fin m → Module.Dual ℝ (Fin k → ℝ)) (b : Fin m → ℝ)
    (T : Finset (Fin m)) : Set (Fin k → ℝ) :=
  {x | ∀ i, if i ∈ T then b i < L i x else L i x < b i}

/-- Nonempty strict sign chambers are exactly the topological regions of the arrangement. -/
theorem component_eq_signChamber (L : Fin m → Module.Dual ℝ (Fin k → ℝ)) (b : Fin m → ℝ)
    {x : Fin k → ℝ} (hx : x ∈ offHyperplanes L b) :
    connectedComponentIn (offHyperplanes L b) x =
      signChamber L b (univ.filter fun i => b i < L i x) := by
  classical
  let D := offHyperplanes L b
  let T := univ.filter fun i => b i < L i x
  let C := connectedComponentIn D x
  have hTx (i) : i ∈ T ↔ b i < L i x := by simp [T]
  have hC (y z : Fin k → ℝ) (hy : y ∈ C) (hz : z ∈ C) (i : Fin m)
      (h₁ : L i y ≤ b i) (h₂ : b i ≤ L i z) : False := by
    obtain ⟨v, hv, he⟩ := isPreconnected_connectedComponentIn.intermediate_value₂ hy hz
      (L i).continuous_of_finiteDimensional.continuousOn continuousOn_const h₁ h₂
    exact (connectedComponentIn_subset D x hv i) he
  have hxC : x ∈ C := mem_connectedComponentIn hx
  apply Set.Subset.antisymm
  · intro y hy i
    by_cases hi : i ∈ T
    · exact (if_pos hi).mpr (lt_of_not_ge fun hn => hC y x hy hxC i hn ((hTx i).mp hi).le)
    · exact (if_neg hi).mpr (lt_of_not_ge fun hn => hC x y hxC hy i
        (not_lt.mp (mt (hTx i).mpr hi)) hn)
  · have cv : Convex ℝ (signChamber L b T) := by
      intro y hy z hz a d ha hd had i
      by_cases hi : i ∈ T
      · simp only [if_pos hi] at *
        exact convex_halfSpace_gt (L i).isLinear (b i) (by simpa [hi] using hy i)
          (by simpa [hi] using hz i) ha hd had
      · simp only [if_neg hi] at *
        exact convex_halfSpace_lt (L i).isLinear (b i) (by simpa [hi] using hy i)
          (by simpa [hi] using hz i) ha hd had
    apply cv.isPreconnected.subset_connectedComponentIn
    · intro i
      by_cases hi : i ∈ T
      · simpa only [if_pos hi] using (hTx i).mp hi
      · simpa only [if_neg hi] using lt_of_le_of_ne (not_lt.mp (mt (hTx i).mpr hi)) (hx i)
    · intro y hy i
      by_cases hi : i ∈ T
      · exact (show b i < L i y by simpa only [if_pos hi] using hy i).ne'
      · exact (show L i y < b i by simpa only [if_neg hi] using hy i).ne

/-- Transverse intersection of every `≤ k` chosen hyperplanes, with a point
of the intersection lying on precisely the chosen hyperplanes. -/
def inGeneralPosition (L : Fin m → Module.Dual ℝ (Fin k → ℝ)) (b : Fin m → ℝ) : Prop :=
  ∀ S : Finset (Fin m), S.card ≤ k →
    Function.Surjective (fun x : Fin k → ℝ => fun i : S => L i x) ∧
    ∃ x, ∀ i, L i x = b i ↔ i ∈ S

private theorem perturb_intersection {L : Fin m → Module.Dual ℝ (Fin k → ℝ)}
    {b : Fin m → ℝ} {S : Finset (Fin m)} {x : Fin k → ℝ}
    (hx : ∀ i, L i x = b i ↔ i ∈ S)
    (hL : Function.Surjective (fun z : Fin k → ℝ => fun i : S => L i z))
    (T : Finset (Fin m)) :
    ∃ y ∈ offHyperplanes L b, ∀ i,
      b i < L i y ↔ if i ∈ S then i ∈ T else b i < L i x := by
  classical
  obtain ⟨w, hw⟩ := hL (fun i => if i.val ∈ T then (1 : ℝ) else -1)
  have hw' (i : Fin m) (hi : i ∈ S) : L i w = if i ∈ T then 1 else -1 :=
    congrFun hw ⟨i, hi⟩
  have stable : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i ∈ Sᶜ,
      (b i < L i x + t * L i w ↔ b i < L i x) ∧ L i x + t * L i w ≠ b i := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hn := mt (hx i).mp (mem_compl.mp hi)
    have hlim : Tendsto (fun t : ℝ => L i x + t * L i w) (𝓝 0) (𝓝 (L i x)) := by
      have hcont : Continuous (fun t : ℝ => L i x + t * L i w) := by fun_prop
      simpa only [zero_mul, add_zero] using hcont.tendsto 0
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · filter_upwards [hlim.eventually_lt_const hlt] with t ht
      exact ⟨iff_of_false ht.not_gt hlt.not_gt, ht.ne⟩
    · filter_upwards [hlim.eventually_const_lt hgt] with t ht
      exact ⟨iff_of_true ht hgt, ht.ne'⟩
  obtain ⟨t, ht, htpos⟩ := ((stable.filter_mono (nhdsWithin_le_nhds :
    𝓝[>] (0 : ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  have hpos : 0 < t := htpos
  have hl (i : Fin m) : L i (x + t • w) = L i x + t * L i w := by simp
  refine ⟨x + t • w, ?_, ?_⟩
  · intro i
    rw [hl]
    by_cases hi : i ∈ S
    · rw [(hx i).mpr hi, hw' i hi]
      split_ifs <;> linarith
    · exact (ht i (mem_compl.mpr hi)).2
  · intro i
    rw [hl]
    by_cases hi : i ∈ S
    · rw [if_pos hi, (hx i).mpr hi, hw' i hi]
      by_cases hit : i ∈ T <;> simp [hit, hpos, hpos.not_gt]
    · rw [if_neg hi]
      exact (ht i (mem_compl.mpr hi)).1

private theorem small_subsets_card (m k : ℕ) :
    (univ.filter fun S : Finset (Fin m) => S.card ≤ k).card =
      ∑ j ∈ range (k + 1), m.choose j := by
  classical
  have he : (univ.filter fun S : Finset (Fin m) => S.card ≤ k) =
      (range (k + 1)).biUnion (fun j => (univ : Finset (Fin m)).powersetCard j) := by
    ext S
    simp [mem_powersetCard]
  rw [he, card_biUnion (univ.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp [card_powersetCard]

/-- Equality in Lemma 17.4 for the nonempty open sign regions in general position. -/
theorem gowers17_4_general_position (L : Fin m → Module.Dual ℝ (Fin k → ℝ))
    (b : Fin m → ℝ) (hg : inGeneralPosition L b) :
    (sidePatterns L b (offHyperplanes L b)).card = ∑ j ∈ range (k + 1), m.choose j := by
  classical
  let F := sidePatterns L b (offHyperplanes L b)
  let small := univ.filter fun S : Finset (Fin m) => S.card ≤ k
  have hc : smallᶜˢ ⊆ (Fᶜ.shatterer)ᶜ := by
    intro A hA
    have hcard := (mem_filter.mp (mem_compls.mp hA)).2
    obtain ⟨hsur, x, hx⟩ := hg Aᶜ hcard
    apply mem_compl.mpr
    intro hs
    let W := A.filter fun i => b i < L i x
    obtain ⟨T, hT, he⟩ := (mem_shatterer.mp hs) (filter_subset _ _ : W ⊆ A)
    obtain ⟨y, hy, hsign⟩ := perturb_intersection hx hsur T
    apply (mem_compl.mp hT)
    refine mem_filter.mpr ⟨mem_univ _, y, hy, fun i => ?_⟩
    rw [hsign i]
    by_cases hi : i ∈ A
    · have hh := Finset.ext_iff.mp he i
      simpa [W, hi] using hh
    · simp [hi]
  apply (gowers17_4_upper L b _).antisymm
  rw [← small_subsets_card]
  change small.card ≤ F.card
  have h₁ := card_le_card hc
  have h₂ := Fᶜ.card_le_card_shatterer
  have h₃ := F.card_add_card_compl
  have h₄ := (Fᶜ.shatterer).card_add_card_compl
  rw [card_compls] at h₁
  omega

/-- The integer part at the Boolean vertex with support `T`. -/
noncomputable def floorPattern (a : Fin k → ℝ) (T : Finset (Fin k)) : ℤ :=
  ⌊∑ i ∈ T, a i⌋

private theorem floor_eq_of_thresholds {H : ℕ} {x y : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H)
    (he : ∀ j : Fin (2 * H), x < (j.val : ℝ) - H + 1 ↔ y < (j.val : ℝ) - H + 1) :
    ⌊x⌋ = ⌊y⌋ := by
  have nlt (u v : ℝ) (hu : |u| ≤ H) (hv : |v| ≤ H)
      (hs : ∀ j : Fin (2 * H), u < (j.val : ℝ) - H + 1 → v < (j.val : ℝ) - H + 1) :
      ¬ ⌊u⌋ < ⌊v⌋ := by
    intro hlt
    have hlow : -(H : ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by simpa using (abs_le.mp hu).1)
    have hhigh : ⌊v⌋ ≤ (H : ℤ) := by
      exact_mod_cast (Int.floor_le v).trans (abs_le.mp hv).2
    let j : Fin (2 * H) := ⟨(⌊u⌋ + H).toNat, by omega⟩
    have hj : (j.val : ℤ) = ⌊u⌋ + H := Int.toNat_of_nonneg (by omega)
    have hr : (j.val : ℝ) = (⌊u⌋ : ℝ) + H := by exact_mod_cast hj
    have hu' := hs j
    rw [hr, add_sub_cancel_right] at hu'
    have hv' : (⌊u⌋ : ℝ) + 1 ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hlt
    exact (hv'.trans (Int.floor_le v)).not_gt (hu' (Int.lt_floor_add_one u))
  exact le_antisymm (not_lt.mp (nlt y x hy hx fun j => (he j).mpr))
    (not_lt.mp (nlt x y hx hy fun j => (he j).mp))

private theorem sum_subset_abs_le {r : ℕ} {a : Fin k → ℝ} (ha : ∀ i, |a i| ≤ r)
    (T : Finset (Fin k)) : |∑ i ∈ T, a i| ≤ (r * k : ℕ) := by
  calc
    _ ≤ ∑ i ∈ T, |a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, (r : ℝ) := sum_le_sum fun i _ => ha i
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_mul]
      rw [mul_comm (r : ℝ)]
      gcongr
      exact_mod_cast (show T.card ≤ k by simpa using T.card_le_univ)

private theorem choose_sum_le_pow (m k : ℕ) :
    (∑ j ∈ range (k + 1), m.choose j) ≤ (m + 1) ^ k := by
  apply le_trans _ (Nat.choose_add_le_add_one_pow m k)
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le _ _))

/-- Corollary 17.5. The family is exactly the realizable integer floor patterns;
the convention at integer hyperplanes is built into the strict threshold tests. -/
theorem gowers17_5 (k r : ℕ) :
    ∃ F : Finset (Finset (Fin k) → ℤ), F.card ≤ 2 ^ (2 * r * k ^ 3) ∧
      ∀ f, f ∈ F ↔ ∃ a : Fin k → ℝ, (∀ i, |a i| < r) ∧ floorPattern a = f := by
  classical
  let H := r * k
  let D := (univ : Finset (Finset (Fin k))).erase ∅
  let I := Fin (2 * H) × D
  let e := (Fintype.equivFin I).symm
  let L (j : Fin (Fintype.card I)) : Module.Dual ℝ (Fin k → ℝ) :=
    -∑ i ∈ (e j).2.val, LinearMap.proj i
  let b (j : Fin (Fintype.card I)) : ℝ := -(((e j).1.val : ℝ) - H + 1)
  let U : Set (Fin k → ℝ) := {a | ∀ i, |a i| < r}
  let G := sidePatterns L b U
  have hex (T : G) : ∃ a ∈ U, ∀ i, i ∈ T.val ↔ b i < L i a := (mem_filter.mp T.prop).2
  choose rep hrep signs using hex
  let F := univ.image (fun T : G => floorPattern (rep T))
  refine ⟨F, ?_, fun f => ⟨?_, ?_⟩⟩
  · have hD : D.card = 2 ^ k - 1 := by simp [D, card_erase_of_mem]
    have hI : Fintype.card I = (2 * H) * D.card := by simp [I]
    have hd : D.card + 1 = 2 ^ k := by
      have hp : 0 < 2 ^ k := pow_pos (by decide) _
      omega
    have hB : Fintype.card I + 1 ≤ (2 ^ k) ^ (2 * H) := by
      rw [hI, mul_comm, ← hd]
      exact_mod_cast Real.mul_add_one_le_add_one_pow (Nat.cast_nonneg D.card) (2 * H)
    calc
      F.card ≤ (univ : Finset G).card := card_image_le
      _ = G.card := by simp
      _ ≤ _ := gowers17_4_upper L b U
      _ ≤ _ := choose_sum_le_pow _ _
      _ ≤ ((2 ^ k) ^ (2 * H)) ^ k := Nat.pow_le_pow_left hB k
      _ = 2 ^ (2 * r * k ^ 3) := by rw [← pow_mul, ← pow_mul]; congr 1; dsimp [H]; ring
  · rintro hf
    obtain ⟨T, _, rfl⟩ := mem_image.mp hf
    exact ⟨rep T, hrep T, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    let T := univ.filter fun j => b j < L j a
    have hT (j) : j ∈ T ↔ b j < L j a := by simp [T]
    let C : G := ⟨T, mem_filter.mpr ⟨mem_univ _, a, ha, hT⟩⟩
    refine mem_image.mpr ⟨C, mem_univ _, funext fun A => ?_⟩
    by_cases hA : A = ∅
    · simp [floorPattern, hA]
    have hm : A ∈ D := mem_erase.mpr ⟨hA, mem_univ _⟩
    apply floor_eq_of_thresholds (sum_subset_abs_le (fun i => (hrep C i).le) A)
      (sum_subset_abs_le (fun i => (ha i).le) A)
    intro t
    let j := e.symm (t, ⟨A, hm⟩)
    have hh := ((signs C j).symm.trans (hT j))
    simpa only [j, L, b, Equiv.apply_symm_apply, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, neg_lt_neg_iff] using hh

/-- Adding a constant intercept and reducing the floor at each vertex modulo `M`. -/
noncomputable def affineFloorPattern (M : ℕ) (t : ℝ) (a : Fin k → ℝ)
    (T : Finset (Fin k)) : ZMod M := (⌊t + ∑ i ∈ T, a i⌋ : ℤ)

private def withIntercept (T : Finset (Fin k)) : Finset (Fin (k + 1)) :=
  insert 0 (T.map (Fin.succEmb k))

private theorem floor_with_intercept (t : ℝ) (a : Fin k → ℝ) (T : Finset (Fin k)) :
    ⌊t + ∑ i ∈ T, a i⌋ =
      ⌊t⌋ + floorPattern (Fin.cons (Int.fract t) a) (withIntercept T) := by
  have h0 : (0 : Fin (k + 1)) ∉ T.map (Fin.succEmb k) := by simp
  rw [floorPattern, withIntercept, sum_insert h0, sum_map]
  simp only [Fin.cons_zero, Fin.coe_succEmb, Fin.cons_succ]
  rw [← Int.floor_intCast_add, ← add_assoc, add_comm (⌊t⌋ : ℝ), Int.fract_add_floor]

/-- Corollary 17.6 modulo constant translations. The bounded family contains
the patterns with the integer part of the intercept removed. -/
theorem gowers17_6_translations (k r M : ℕ) :
    ∃ G : Finset (Finset (Fin k) → ZMod M), G.card ≤ 2 ^ (2 * r * (k + 1) ^ 3) ∧
      (∀ g ∈ G, g ∅ = 0) ∧ ∀ (t : ℝ) (a : Fin k → ℝ), (∀ i, |a i| < r) →
        ∃ g ∈ G, ∀ T, affineFloorPattern M t a T = (⌊t⌋ : ZMod M) + g T := by
  classical
  by_cases hr0 : r = 0
  · subst r
    refine ⟨{0}, by simp, by simp, fun t a ha => ⟨0, mem_singleton_self _, fun T => ?_⟩⟩
    have hz : ∑ j ∈ T, a j = 0 := sum_eq_zero fun j _ =>
      ((abs_nonneg (a j)).not_gt (by simpa using ha j)).elim
    simp [affineFloorPattern, hz]
  have hr : 0 < r := Nat.pos_of_ne_zero hr0
  obtain ⟨F, hsize, hF⟩ := gowers17_5 (k + 1) r
  let restrict (f : Finset (Fin (k + 1)) → ℤ) (T : Finset (Fin k)) : ZMod M :=
    f (withIntercept T)
  let G := (F.image restrict).filter fun g => g ∅ = 0
  refine ⟨G, (card_le_card (filter_subset _ _)).trans (card_image_le.trans hsize),
    fun _ hg => (mem_filter.mp hg).2, fun t a ha => ?_⟩
  let v : Fin (k + 1) → ℝ := Fin.cons (Int.fract t) a
  have hv : ∀ i, |v i| < r := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change |Int.fract t| < (r : ℝ)
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).trans_le (by exact_mod_cast hr : (1 : ℝ) ≤ r)
    · exact ha j
  have hm := (hF (floorPattern v)).mpr ⟨v, hv, rfl⟩
  refine ⟨restrict (floorPattern v), mem_filter.mpr ⟨mem_image_of_mem _ hm, ?_⟩, fun T => ?_⟩
  · simp [restrict, floorPattern, withIntercept, v, Int.floor_fract]
  · rw [affineFloorPattern, floor_with_intercept, Int.cast_add]

/-- Corollary 17.6 for positive modulus, with the exact family of
realizable functions and the factor `M` for the free integer translation. -/
theorem gowers17_6 (k r M : ℕ) [NeZero M] :
    ∃ F : Finset (Finset (Fin k) → ZMod M), F.card ≤ M * 2 ^ (2 * r * (k + 1) ^ 3) ∧
      ∀ f, f ∈ F ↔ ∃ (t : ℝ) (a : Fin k → ℝ), (∀ i, |a i| < r) ∧
        affineFloorPattern M t a = f := by
  classical
  obtain ⟨G, hG, _, covers⟩ := gowers17_6_translations k r M
  let H := ((univ : Finset (ZMod M)).product G).image
    (fun p : ZMod M × (Finset (Fin k) → ZMod M) => fun T => p.1 + p.2 T)
  let actual (f : Finset (Fin k) → ZMod M) := ∃ (t : ℝ) (a : Fin k → ℝ),
    (∀ i, |a i| < r) ∧ affineFloorPattern M t a = f
  refine ⟨H.filter actual, ?_, fun f => ⟨fun h => (mem_filter.mp h).2, fun hf => ?_⟩⟩
  · apply (card_le_card (filter_subset _ _)).trans
    apply card_image_le.trans
    rw [product_eq_sprod, card_product, card_univ, ZMod.card]
    exact Nat.mul_le_mul_left _ hG
  · refine mem_filter.mpr ⟨?_, hf⟩
    obtain ⟨t, a, ha, rfl⟩ := hf
    obtain ⟨g, hg, he⟩ := covers t a ha
    exact mem_image.mpr ⟨((⌊t⌋ : ZMod M), g), mem_product.mpr ⟨mem_univ _, hg⟩,
      funext fun T => (he T).symm⟩


end E138.PolynomialDifference
