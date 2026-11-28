import Mathlib

/-! # A quantitative Balog–Szemerédi–Gowers theorem in an abelian group

The popular-sum and four-edge path argument generalizes the integer proof in
`proofs/Green2.green_2_lower_bound_sanders.lean` to any additive commutative group.
The public bounds use the unnormalized Mathlib additive energy.
-/

open Finset
open scoped Pointwise Combinatorics.Additive

namespace E138.BSG

variable {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]

private lemma bsg_paths_diff_bound {A Spop NL0 : Finset Γ} {δ γ : ℝ}
    (hA : A.Nonempty) (hδ : 0 < δ) (hγ : 0 < γ)
    (hNL0_ge : (δ / 2) * (A.card : ℝ) ≤ (NL0.card : ℝ))
    (hY0_le : ∑ a ∈ NL0,
      ((NL0.filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2) :
    ∃ A' ⊆ NL0, A'.Nonempty ∧
      (δ / 4) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (A.card : ℝ) ^ 3) ≤ (Spop.card : ℝ) ^ 4 := by
  classical
  let n : ℕ := A.card
  let NR : Γ → Finset Γ := fun a => A.filter (fun b => a + b ∈ Spop)
  let bad : Γ → Γ → Prop := fun a1 a2 => ((NR a1 ∩ NR a2).card : ℝ) < γ * (n : ℝ)
  have hbad_symm : ∀ a1 a2, bad a1 a2 ↔ bad a2 a1 := fun a1 a2 => by simp only [bad, Finset.inter_comm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hNL0_pos : (0 : ℝ) < (NL0.card : ℝ) := by nlinarith
  let A' : Finset Γ := NL0.filter (fun a => ((NL0.filter (fun a' => bad a a')).card : ℝ) ≤
    (1 / 4) * (NL0.card : ℝ))
  have hA'_sub_NL : A' ⊆ NL0 := Finset.filter_subset _ _
  have hA'_card : (1 / 2) * (NL0.card : ℝ) ≤ (A'.card : ℝ) := by
    let badV : Finset Γ := NL0 \ A'
    have hbadV_sum : (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ)) ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := by
      calc (badV.card : ℝ) * ((1 / 4) * (NL0.card : ℝ))
          = ∑ _a ∈ badV, ((1 / 4) * (NL0.card : ℝ)) := by simp
        _ ≤ ∑ a ∈ badV, ((NL0.filter (fun a' => bad a a')).card : ℝ) := by
            refine Finset.sum_le_sum fun a ha => ?_
            obtain ⟨haNL, haNot⟩ := Finset.mem_sdiff.mp ha
            by_contra hlt; push Not at hlt
            exact haNot (Finset.mem_filter.mpr ⟨haNL, hlt.le⟩)
        _ ≤ ∑ a ∈ NL0, ((NL0.filter (fun a' => bad a a')).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        _ ≤ (1 / 8) * (NL0.card : ℝ) ^ 2 := hY0_le
    have hbadV_le : (badV.card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by nlinarith
    have hpart : (A'.card : ℝ) + (badV.card : ℝ) = (NL0.card : ℝ) := by
      have hcard : badV.card + A'.card = NL0.card := Finset.card_sdiff_add_card_eq_card hA'_sub_NL
      exact_mod_cast (show A'.card + badV.card = NL0.card by omega)
    linarith
  have hA'_ge_n : (δ / 4) * (n : ℝ) ≤ (A'.card : ℝ) := by linarith
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (A'.card : ℝ) := by nlinarith
    exact_mod_cast this)
  let Q4 : Finset ((Γ × Γ) × (Γ × Γ)) := (Spop ×ˢ Spop) ×ˢ (Spop ×ˢ Spop)
  let fib : Γ → Finset ((Γ × Γ) × (Γ × Γ)) :=
    fun d => Q4.filter (fun q => q.1.1 - q.1.2 + q.2.1 - q.2.2 = d)
  have hfib_lb : ∀ d ∈ A' - A', (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ ((fib d).card : ℝ) := by
    intro d hd
    obtain ⟨a1, ha1, a2, ha2, hda⟩ := Finset.mem_sub.mp hd
    let good3 : Finset Γ := NL0.filter (fun a3 => ¬ bad a1 a3 ∧ ¬ bad a3 a2)
    have hgood3_card : (1 / 2) * (NL0.card : ℝ) ≤ (good3.card : ℝ) := by
      let B1 : Finset Γ := NL0.filter (fun a3 => bad a1 a3)
      let B2 : Finset Γ := NL0.filter (fun a3 => bad a2 a3)
      have hB1 : (B1.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha1).2
      have hB2 : (B2.card : ℝ) ≤ (1 / 4) * (NL0.card : ℝ) := (Finset.mem_filter.mp ha2).2
      have hsub : NL0 \ good3 ⊆ B1 ∪ B2 := by
        intro a3 ha3
        obtain ⟨ha3NL, ha3not⟩ := Finset.mem_sdiff.mp ha3
        simp only [good3, Finset.mem_filter, not_and, not_not] at ha3not
        by_cases h1 : bad a1 a3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha3NL, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha3NL, (hbad_symm a3 a2).mp (ha3not ha3NL h1)⟩)
      have hdiff_le : ((NL0 \ good3).card : ℝ) ≤ (1 / 2) * (NL0.card : ℝ) := by
        have hnat : (NL0 \ good3).card ≤ B1.card + B2.card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
        have hR : ((NL0 \ good3).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) := by exact_mod_cast hnat
        linarith
      have hpart : (good3.card : ℝ) + ((NL0 \ good3).card : ℝ) = (NL0.card : ℝ) := by
        have hcard : (NL0 \ good3).card + good3.card = NL0.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ NL0)
        exact_mod_cast (show good3.card + (NL0 \ good3).card = NL0.card by omega)
      linarith
    let paths : Finset (Σ _ : Γ, Γ × Γ) :=
      Finset.sigma good3 (fun a3 => (NR a1 ∩ NR a3) ×ˢ (NR a3 ∩ NR a2))
    have hpaths_card : (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3 ≤ (paths.card : ℝ) := by
      have hpeq : (paths.card : ℝ) =
          ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
        rw [Finset.card_sigma]; push_cast
        refine Finset.sum_congr rfl fun a3 _ => ?_
        rw [Finset.card_product]; push_cast; rfl
      rw [hpeq]
      calc (δ / 4) * γ ^ 2 * (n : ℝ) ^ 3
          ≤ (good3.card : ℝ) * (γ * (n : ℝ) * (γ * (n : ℝ))) := by
            have hg : (δ / 4) * (n : ℝ) ≤ (good3.card : ℝ) := by linarith
            have h1 : (δ / 4) * (n : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) ≤ (good3.card : ℝ) * (γ ^ 2 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg γ) (sq_nonneg _))
            linarith
        _ = ∑ _a3 ∈ good3, ((γ * (n : ℝ)) * (γ * (n : ℝ))) := by simp
        _ ≤ ∑ a3 ∈ good3, (((NR a1 ∩ NR a3).card : ℝ) * ((NR a3 ∩ NR a2).card : ℝ)) := by
            refine Finset.sum_le_sum fun a3 ha3 => ?_
            obtain ⟨_, hnb1, hnb2⟩ := Finset.mem_filter.mp ha3
            have h1 : γ * (n : ℝ) ≤ ((NR a1 ∩ NR a3).card : ℝ) := not_lt.mp hnb1
            have h2 : γ * (n : ℝ) ≤ ((NR a3 ∩ NR a2).card : ℝ) := not_lt.mp hnb2
            exact mul_le_mul h1 h2 (mul_nonneg hγ.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hinj : paths.card ≤ (fib d).card := by
      refine Finset.card_le_card_of_injOn
        (fun t => ((a1 + t.2.1, t.1 + t.2.1), (t.1 + t.2.2, a2 + t.2.2))) ?_ ?_
      · intro t ht
        rw [Finset.mem_coe] at ht ⊢
        obtain ⟨_, hp⟩ := Finset.mem_sigma.mp ht
        obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hp
        obtain ⟨h11, h13⟩ := Finset.mem_inter.mp hb1
        obtain ⟨h32, h22⟩ := Finset.mem_inter.mp hb2
        have hs1 : a1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h11).2
        have hs2 : t.1 + t.2.1 ∈ Spop := (Finset.mem_filter.mp h13).2
        have hs3 : t.1 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h32).2
        have hs4 : a2 + t.2.2 ∈ Spop := (Finset.mem_filter.mp h22).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hs1, hs2⟩, Finset.mem_product.mpr ⟨hs3, hs4⟩⟩, ?_⟩
        dsimp only
        rw [← hda]
        abel
      · intro t1 _ t2 _ h
        dsimp only at h
        have e1 : a1 + t1.2.1 = a1 + t2.2.1 := congrArg (fun q => q.1.1) h
        have e2 : t1.1 + t1.2.1 = t2.1 + t2.2.1 := congrArg (fun q => q.1.2) h
        have e4 : a2 + t1.2.2 = a2 + t2.2.2 := congrArg (fun q => q.2.2) h
        have hb1 : t1.2.1 = t2.2.1 := add_left_cancel e1
        have ha3 : t1.1 = t2.1 := add_right_cancel (hb1 ▸ e2)
        have hb2 : t1.2.2 = t2.2.2 := add_left_cancel e4
        cases t1; cases t2
        dsimp only at ha3 hb1 hb2
        subst ha3
        congr 1
        exact Prod.ext hb1 hb2
    exact hpaths_card.trans (by exact_mod_cast hinj)
  have hsum_fib : ∑ d ∈ A' - A', ((fib d).card : ℝ) ≤ (Spop.card : ℝ) ^ 4 := by
    have hdisj : ((A' - A' : Finset Γ) : Set Γ).PairwiseDisjoint fib := by
      intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact hne ((Finset.mem_filter.mp hq1).2.symm.trans (Finset.mem_filter.mp hq2).2)
    have hsub : (A' - A').biUnion fib ⊆ Q4 := by
      intro q hq
      obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
      exact (Finset.mem_filter.mp hqf).1
    have hnat : ∑ d ∈ A' - A', (fib d).card ≤ Q4.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hQ4 : Q4.card = Spop.card ^ 4 := by
      simp only [Q4, Finset.card_product]; ring
    rw [hQ4] at hnat
    exact_mod_cast hnat
  refine ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, ?_⟩
  calc ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3)
      = ∑ _d ∈ A' - A', ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) := by simp
    _ ≤ ∑ d ∈ A' - A', ((fib d).card : ℝ) := Finset.sum_le_sum hfib_lb
    _ ≤ (Spop.card : ℝ) ^ 4 := hsum_fib

/-- A set with normalized energy at least c has a subset of relative size c/8
whose difference set has at most 2^19 |A| / c^9 elements. -/
theorem small_difference_of_energy {A : Finset Γ} {c : ℝ}
    (hA : A.Nonempty) (hc0 : 0 < c) (hE : c * (A.card : ℝ) ^ 3 ≤ (E[A] : ℝ)) :
    ∃ A' ⊆ A, A'.Nonempty ∧
      (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' - A').card : ℝ) ≤ (2 ^ 19 / c ^ 9) * (A.card : ℝ) := by
  classical
  let n : ℕ := A.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let rep : Γ → Finset (Γ × Γ) := fun s => (A ×ˢ A).filter (fun p => p.1 + p.2 = s)
  have hrep_le : ∀ s, (rep s).card ≤ n := by
    intro s
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p1 hp1 p2 hp2 h => ?_)
    · exact Finset.mem_coe.mpr (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
    · have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
      exact Prod.ext h (add_left_cancel (h ▸ e1.trans e2.symm))
  have hsum_rep : ∑ s ∈ A + A, (rep s).card = n ^ 2 := by
    have h1 : (A ×ˢ A).card = ∑ s ∈ A + A, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, rep, Finset.mem_filter]
        constructor
        · intro hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          exact ⟨p.1 + p.2, Finset.add_mem_add ha hb, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [← h1, Finset.card_product, sq]
  let δ : ℝ := c / 2
  have hδ_pos : 0 < δ := by positivity
  let Spop : Finset Γ := (A + A).filter (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ))
  have hE_eq : (E[A] : ℝ) = ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 := by
    exact_mod_cast Finset.addEnergy_eq_sum_sq' A A
  have hnonpop : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 ≤ δ * (n : ℝ) ^ 3 := by
    calc ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2
        ≤ ∑ s ∈ (A + A) \ Spop, (δ * (n : ℝ)) * ((rep s).card : ℝ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          obtain ⟨hsA, hsnot⟩ := Finset.mem_sdiff.mp hs
          have hlt : ((rep s).card : ℝ) < δ * (n : ℝ) := by
            by_contra hge
            push Not at hge
            exact hsnot (Finset.mem_filter.mpr ⟨hsA, hge⟩)
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
      _ = δ * (n : ℝ) * ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ δ * (n : ℝ) * ∑ s ∈ A + A, ((rep s).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
      _ = δ * (n : ℝ) ^ 3 := by
          have : ∑ s ∈ A + A, ((rep s).card : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
          rw [this]; ring
  have hpop_sq : δ * (n : ℝ) ^ 3 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 := by
    have hsplit : ∑ s ∈ (A + A) \ Spop, ((rep s).card : ℝ) ^ 2 + ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 =
        ∑ s ∈ A + A, ((rep s).card : ℝ) ^ 2 :=
      Finset.sum_sdiff (Finset.filter_subset (fun s => δ * (n : ℝ) ≤ ((rep s).card : ℝ)) (A + A))
    dsimp only [δ] at hnonpop ⊢
    linarith
  have hpop_sum : δ * (n : ℝ) ^ 2 ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
    have h1 : ∑ s ∈ Spop, ((rep s).card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrep_le s) (Nat.cast_nonneg _)
    nlinarith
  have hSpop_card : (Spop.card : ℝ) * δ ≤ (n : ℝ) := by
    have h1 : (Spop.card : ℝ) * (δ * (n : ℝ)) ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) := by
      calc (Spop.card : ℝ) * (δ * (n : ℝ)) = ∑ _s ∈ Spop, (δ * (n : ℝ)) := by simp
        _ ≤ ∑ s ∈ Spop, ((rep s).card : ℝ) :=
            Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
    have h2 : ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      calc ∑ s ∈ Spop, ((rep s).card : ℝ) ≤ ∑ s ∈ A + A, ((rep s).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 := by exact_mod_cast hsum_rep
    nlinarith
  let G : Finset (Γ × Γ) := (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ Spop)
  have hG_card : δ * (n : ℝ) ^ 2 ≤ (G.card : ℝ) := by
    have hG_eq : G.card = ∑ s ∈ Spop, (rep s).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [G, rep, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hs⟩; exact ⟨p.1 + p.2, hs, hp, rfl⟩
        · rintro ⟨s, hs, hp, hpeq⟩; exact ⟨hp, hpeq ▸ hs⟩
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have hG_eqR : (G.card : ℝ) = ∑ s ∈ Spop, ((rep s).card : ℝ) := by exact_mod_cast hG_eq
    linarith
  let NL : Γ → Finset Γ := fun b => A.filter (fun a => (a, b) ∈ G)
  let NR : Γ → Finset Γ := fun a => A.filter (fun b => (a, b) ∈ G)
  have hsum_NL : ∑ b ∈ A, ((NL b).card : ℝ) = (G.card : ℝ) := by
    have hnat : G.card = ∑ b ∈ A, (NL b).card := by
      simp only [G, NL, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun a ha => ?_
      simp [Finset.mem_filter, Finset.mem_product, ha, hb]
    exact_mod_cast hnat.symm
  have hsum_NL_sq : δ ^ 2 * (n : ℝ) ^ 3 ≤ ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
    have hcs : (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      have hnn : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ A, ∑ b ∈ A, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
          2 * (n : ℝ) * ∑ a ∈ A, ((NL a).card : ℝ) ^ 2 - 2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
        have hsq : ∀ a b : Γ, (((NL a).card : ℝ) - ((NL b).card : ℝ)) ^ 2 =
            ((NL a).card : ℝ) ^ 2 - 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) + ((NL b).card : ℝ) ^ 2 :=
          fun _ _ => by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcross : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
            2 * (∑ a ∈ A, ((NL a).card : ℝ)) ^ 2 := by
          have : ∑ a ∈ A, ∑ b ∈ A, 2 * ((NL a).card : ℝ) * ((NL b).card : ℝ) =
              2 * ∑ a ∈ A, ((NL a).card : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [this, ← Finset.sum_mul, sq]
        rw [hcross, ← Finset.mul_sum]
        dsimp only [n]
        ring
      linarith
    have h1 : (δ * (n : ℝ) ^ 2) ^ 2 ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := by
      calc (δ * (n : ℝ) ^ 2) ^ 2 ≤ (G.card : ℝ) ^ 2 := by gcongr
        _ = (∑ b ∈ A, ((NL b).card : ℝ)) ^ 2 := by rw [hsum_NL]
        _ ≤ (n : ℝ) * ∑ b ∈ A, ((NL b).card : ℝ) ^ 2 := hcs
    nlinarith
  let γ : ℝ := δ ^ 2 / 16
  have hγ_pos : 0 < γ := by positivity
  let bad : Γ → Γ → Prop := fun a a' => (((NR a ∩ NR a').card : ℝ)) < γ * (n : ℝ)
  have hbad_symm : ∀ a a', bad a a' ↔ bad a' a := fun a a' => by
    simp only [bad, Finset.inter_comm]
  let Y : Γ → ℕ := fun b => ((NL b ×ˢ NL b).filter (fun p => bad p.1 p.2)).card
  have hsum_Y : ∑ b ∈ A, (Y b : ℝ) ≤ γ * (n : ℝ) ^ 3 := by
    have hswap : ∑ b ∈ A, Y b = ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (NR p.1 ∩ NR p.2).card := by
      have h1 : ∀ b ∈ A, Y b = ∑ p ∈ A ×ˢ A, if bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G then 1 else 0 := by
        intro b _
        have heq : (NL b ×ˢ NL b).filter (fun p => bad p.1 p.2) =
            (A ×ˢ A).filter (fun p => bad p.1 p.2 ∧ (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext ⟨a1, a2⟩
          simp only [NL, Finset.mem_filter, Finset.mem_product]
          tauto
        dsimp only [Y]
        rw [heq, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hb : bad p.1 p.2
      · simp only [hb, true_and, ↓reduceIte]
        have heq2 : NR p.1 ∩ NR p.2 = A.filter (fun b => (p.1, b) ∈ G ∧ (p.2, b) ∈ G) := by
          ext b
          simp only [NR, Finset.mem_inter, Finset.mem_filter]
          tauto
        rw [heq2, Finset.card_filter]
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hswapR : ∑ b ∈ A, (Y b : ℝ) =
        ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    calc ∑ p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), ((NR p.1 ∩ NR p.2).card : ℝ)
        ≤ ∑ _p ∈ (A ×ˢ A).filter (fun p => bad p.1 p.2), (γ * (n : ℝ)) :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
      _ = (((A ×ˢ A).filter (fun p => bad p.1 p.2)).card : ℝ) * (γ * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A ×ˢ A).card : ℝ) * (γ * (n : ℝ)) := by
          have hγn : 0 ≤ γ * (n : ℝ) := mul_nonneg (by dsimp only [γ]; positivity) (Nat.cast_nonneg n)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hγn
      _ = γ * (n : ℝ) ^ 3 := by
          rw [Finset.card_product]; push_cast; ring
  have hex_b0 : ∃ b0 ∈ A, (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 - (Y b0 : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ b ∈ A, ((1 / 8) * ((NL b).card : ℝ) ^ 2 - (Y b : ℝ)) <
        ∑ _b ∈ A, ((1 / 16) * δ ^ 2 * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hA hall
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
    dsimp only [γ] at hsum_Y
    linarith
  obtain ⟨b0, hb0A, hb0⟩ := hex_b0
  have hNL0_sq : (1 / 2) * δ ^ 2 * (n : ℝ) ^ 2 ≤ ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (Y b0 : ℝ) := Nat.cast_nonneg _
    linarith
  have hNL0_ge : (δ / 2) * (n : ℝ) ≤ ((NL b0).card : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (NL b0).card]
  have hNL0_pos : (0 : ℝ) < ((NL b0).card : ℝ) := by nlinarith
  have hY0_le : (Y b0 : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (1 / 16) * δ ^ 2 * (n : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg δ)) (sq_nonneg _)
    linarith
  have hY_sum : ∑ a ∈ NL b0,
      (((NL b0).filter (fun a' =>
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ))).card : ℝ) ≤ (1 / 8) * ((NL b0).card : ℝ) ^ 2 := by
    have hY_eq : Y b0 = ∑ a ∈ NL b0, ((NL b0).filter (fun a' => bad a a')).card := by
      simp only [Y, Finset.card_filter, Finset.sum_product]
    have hY_eqR : (Y b0 : ℝ) = ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) := by
      exact_mod_cast hY_eq
    have hNR_eq : ∀ a ∈ NL b0, NR a = A.filter (fun b => a + b ∈ Spop) := fun a ha => by
      have haA : a ∈ A := (Finset.mem_filter.mp ha).1
      ext b; simp [NR, G, haA, Finset.mem_filter, Finset.mem_product]
    have hbad_eq : ∀ a ∈ NL b0, ∀ a' ∈ NL b0, bad a a' ↔
        (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
          γ * (A.card : ℝ) := fun a ha a' ha' => by simp only [bad, hNR_eq a ha, hNR_eq a' ha', n]
    have hcongr : ∑ a ∈ NL b0, (((NL b0).filter (fun a' => bad a a')).card : ℝ) =
        ∑ a ∈ NL b0, (((NL b0).filter (fun a' =>
          (((A.filter (fun b => a + b ∈ Spop)) ∩ (A.filter (fun b => a' + b ∈ Spop))).card : ℝ) <
            γ * (A.card : ℝ))).card : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      congr 2; ext a'; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hbad_eq a ha a' h1).mpr h2⟩⟩
    linarith
  obtain ⟨A', hA'_sub_NL, hA'_ne, hA'_ge_n, hdiff_bound⟩ :=
    bsg_paths_diff_bound hA hδ_pos hγ_pos hNL0_ge hY_sum
  have hA'_sub_A : A' ⊆ A := hA'_sub_NL.trans (Finset.filter_subset _ _)
  have hSpop4 : (Spop.card : ℝ) ^ 4 * δ ^ 4 ≤ (n : ℝ) ^ 4 := by
    calc (Spop.card : ℝ) ^ 4 * δ ^ 4 = ((Spop.card : ℝ) * δ) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) hSpop_card 4
  have hfinal_diff : ((A' - A').card : ℝ) ≤ (2 ^ 19 / c ^ 9) * (A.card : ℝ) := by
    have h1 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right hdiff_bound (pow_nonneg hδ_pos.le 4)
      have hlhs : ((A' - A').card : ℝ) * ((δ / 4) * γ ^ 2 * (n : ℝ) ^ 3) * δ ^ 4 =
          ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 := by
        dsimp only [γ]; ring
      linarith
    have h2 : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) ≤ (n : ℝ) := by
      have hpos3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
      have : ((A' - A').card : ℝ) * (δ ^ 9 / 1024) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 := by
        linarith
      exact le_of_mul_le_mul_right this hpos3
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc0 9)]
    dsimp only [δ] at h2
    linarith
  refine ⟨A', hA'_sub_A, hA'_ne, ?_, hfinal_diff⟩
  dsimp only [δ] at hA'_ge_n
  linarith

/-- An ordered additive quadruple is determined by three of its entries. -/
theorem addEnergy_self_le_cube (A : Finset Γ) : A.addEnergy A ≤ A.card ^ 3 := by
  classical
  rw [addEnergy_eq_card_filter]
  calc
    _ ≤ ((A ×ˢ A) ×ˢ A).card := by
      apply card_le_card_of_injOn (fun q : (Γ × Γ) × (Γ × Γ) => (q.1, q.2.1))
      · intro q hq
        obtain ⟨hab, hcd⟩ := mem_product.mp (mem_filter.mp hq).1
        exact mem_product.mpr ⟨hab, (mem_product.mp hcd).1⟩
      · rintro ⟨ab, c, d⟩ hp ⟨ab', c', d'⟩ hq h
        change (ab, c) = (ab', c') at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        have he : c + d = c + d' := (mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2
        exact congrArg (fun z => (ab, c, z)) (add_left_cancel he)
    _ = A.card ^ 3 := by simp [pow_succ]

/-- Proposition 7.3 with Gowers's published constants, including the empty-set case. -/
theorem gowers_7_3 (A : Finset Γ) {c : ℝ} (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤ (A.addEnergy A : ℝ)) :
    ∃ S ⊆ A, c ^ 12 / 2 ^ 20 * (A.card : ℝ) ≤ S.card ∧
      ((S - S).card : ℝ) ≤ 2 ^ 38 / c ^ 24 * A.card := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨S, hS, _, hsize, hdiff⟩ := small_difference_of_energy hA hc hE
  have hpos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcube : (A.addEnergy A : ℝ) ≤ (A.card : ℝ) ^ 3 := by exact_mod_cast addEnergy_self_le_cube A
  have hc1 : c ≤ 1 := le_of_mul_le_mul_right (by simpa using hE.trans hcube) (pow_pos hpos 3)
  have h12 : c ^ 12 ≤ c := by
    simpa using pow_le_pow_of_le_one hc.le hc1 (by decide : 1 ≤ 12)
  have h24 : c ^ 24 ≤ c ^ 9 := pow_le_pow_of_le_one hc.le hc1 (by decide : 9 ≤ 24)
  have hdiffConst : (2 : ℝ) ^ 19 / c ^ 9 ≤ 2 ^ 38 / c ^ 24 :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hc 24) h24).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  refine ⟨S, hS, ?_, hdiff.trans (mul_le_mul_of_nonneg_right hdiffConst hpos.le)⟩
  apply le_trans _ hsize
  exact mul_le_mul_of_nonneg_right (by linarith : c ^ 12 / 2 ^ 20 ≤ c / 8) hpos.le

/-- Ambient-scale form for a frequency graph with at most N points.
Both output bounds use the same N as the energy lower bound. -/
theorem small_difference_of_ambient_energy {A : Finset Γ} {N : ℕ} (hN : 0 < N)
    (hAN : A.card ≤ N) {c : ℝ} (hc : 0 < c)
    (hE : c * (N : ℝ) ^ 3 ≤ (A.addEnergy A : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧ (c / 8) * (N : ℝ) ≤ S.card ∧
      ((S - S).card : ℝ) ≤ 2 ^ 19 / c ^ 9 * N := by
  let a : ℝ := A.card
  let m : ℝ := N
  have hm : 0 < m := Nat.cast_pos.mpr hN
  have hA : A.Nonempty := by
    by_contra! he
    subst A
    have hpos : 0 < c * (N : ℝ) ^ 3 := mul_pos hc (pow_pos hm 3)
    simpa using hpos.trans_le hE
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have ham : a ≤ m := by
    change (A.card : ℝ) ≤ N
    exact_mod_cast hAN
  let η := c * m ^ 3 / a ^ 3
  have hηc : c ≤ η := (le_div_iff₀ (pow_pos ha 3)).mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ham 3) hc.le)
  have hη : η * a ^ 3 = c * m ^ 3 := div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')
  obtain ⟨S, hS, hSne, hsize, hdiff⟩ := small_difference_of_energy hA (hc.trans_le hηc)
    (hη.le.trans hE)
  have hscale : c * m ≤ η * a := by
    apply le_of_mul_le_mul_right _ (pow_pos ha 3)
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ham 2)
      (mul_nonneg (mul_nonneg hc.le hm.le) ha.le)
    calc
      c * m * a ^ 3 ≤ c * m ^ 3 * a := by linarith only [hsq]
      _ = (η * a) * a ^ 3 := by rw [← hη]; ring
  refine ⟨S, hS, hSne, ?_, hdiff.trans ?_⟩
  · change c / 8 * m ≤ (S.card : ℝ)
    change η / 8 * a ≤ (S.card : ℝ) at hsize
    linarith
  · exact mul_le_mul
      (div_le_div_of_nonneg_left (by positivity) (pow_pos hc 9) (pow_le_pow_left₀ hc.le hηc 9))
      ham ha.le (by positivity)

end E138.BSG
