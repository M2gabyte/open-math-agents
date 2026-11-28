import Erdos138.GraphProduct

/-!
# Respected coordinate configurations and congruent cube pairs

W. T. Gowers, *A new proof of Szemerédi's theorem* (2001), Lemma 14.4 and
Corollary 14.5, pp. 556–558.
-/

namespace E138.GraphArrangements

open Finset
open scoped BigOperators Classical

variable {P k : ℕ}
local notation "G" => ZMod P

open E138.GraphProduct

/-- One coordinate of `[r;g;h]`, with a distinguished base point and two ordered steps. -/
structure Axis (V : Type*) where
  base : V
  shift : V
  side : V
  deriving DecidableEq, Fintype, Inhabited

abbrev Configuration (k : ℕ) (V : Type*) := Fin k → Axis V
abbrev Corner := Bool × Bool
abbrev Labels (k : ℕ) := Fin k → Corner

variable {V : Type*} [AddCommGroup V]

def Axis.vertex (l : Axis V) (u : Corner) : V :=
  l.base + (if u.1 then l.shift else 0) + (if u.2 then l.side else 0)

/-- The coordinates in `S` may be chosen at any corner.
Every other coordinate stays at its base. -/
def pointOn (c : Configuration k V) (S : Finset (Fin k)) (u : Labels k) : Fin k → V :=
  fun i ↦ if i ∈ S then (c i).vertex (u i) else (c i).base

def vertex (c : Configuration k V) (u : Labels k) : Fin k → V :=
  fun i ↦ (c i).vertex (u i)

private lemma pointOn_univ (c : Configuration k V) (u : Labels k) :
    pointOn c univ u = vertex c u := by funext i; simp [pointOn, vertex]

/-- Additivity on the ordered four corners of one coordinate line. -/
def LineAdditive (F : (Fin k → V) → V) (x : Fin k → V) (j : Fin k) (l : Axis V) : Prop :=
  F (Function.update x j (l.vertex (false, false))) + F (Function.update x j (l.vertex (true, true))) =
    F (Function.update x j (l.vertex (true, false))) + F (Function.update x j (l.vertex (false, true)))

def GoodOn (B : Finset (Fin k → V)) (F : (Fin k → V) → V)
    (S : Finset (Fin k)) (c : Configuration k V) : Prop :=
  (∀ u, pointOn c S u ∈ B) ∧ ∀ j ∈ S, ∀ u, LineAdditive F (pointOn c S u) j (c j)

/-- A configuration is respected if every vertex belongs to `B` and all its
coordinate lines preserve the additive quadruple relation. -/
def RespectsConfiguration (B : Finset (Fin k → V)) (F : (Fin k → V) → V)
    (c : Configuration k V) : Prop :=
  (∀ u, vertex c u ∈ B) ∧ ∀ j u, LineAdditive F (vertex c u) j (c j)

private lemma goodOn_univ (B : Finset (Fin k → V)) (F : (Fin k → V) → V) (c : Configuration k V) :
    GoodOn B F univ c ↔ RespectsConfiguration B F c := by simp [GoodOn, RespectsConfiguration, pointOn_univ]

noncomputable def valueOn (B : Finset (Fin k → V)) (φ : B → V) (x : Fin k → V) : V :=
  if hx : x ∈ B then φ ⟨x, hx⟩ else 0

noncomputable def respectedConfigurations [Fintype V] (B : Finset (Fin k → V)) (φ : B → V) :
    Finset (Configuration k V) :=
  univ.filter (RespectsConfiguration B (valueOn B φ))

/-- An axis-parallel cube with ordered coordinate directions. -/
structure Cube (k : ℕ) (V : Type*) where
  base : Fin k → V
  side : Fin k → V
  deriving DecidableEq, Fintype

/-- Two ordered cubes with the same side vector. -/
structure CubePair (k : ℕ) (V : Type*) where
  firstBase : Fin k → V
  secondBase : Fin k → V
  side : Fin k → V
  deriving DecidableEq, Fintype

def CubePair.first (p : CubePair k V) : Cube k V := ⟨p.firstBase, p.side⟩
def CubePair.second (p : CubePair k V) : Cube k V := ⟨p.secondBase, p.side⟩

def Cube.vertex (q : Cube k V) (T : Finset (Fin k)) : Fin k → V :=
  fun i ↦ q.base i + (if i ∈ T then q.side i else 0)

/-- Gowers's alternating sum, indexed by the support of the Boolean cube vertex. -/
def Cube.value (q : Cube k G) (F : (Fin k → G) → G) : G :=
  ∑ T ∈ (univ : Finset (Fin k)).powerset, (-1 : G) ^ T.card * F (q.vertex T)

def RespectsCubePair (B : Finset (Fin k → G)) (F : (Fin k → G) → G) (p : CubePair k G) : Prop :=
  (∀ T, p.first.vertex T ∈ B) ∧ (∀ T, p.second.vertex T ∈ B) ∧ p.first.value F = p.second.value F

noncomputable def respectedCubePairs [NeZero P] (B : Finset (Fin k → G)) (φ : B → G) :
    Finset (CubePair k G) := univ.filter (RespectsCubePair B (valueOn B φ))

/-- The bijection `[r;g;h] ↦ ([r;h],[r+g;h])` retains the ordering even on degenerate cubes. -/
def configurationEquivCubePair : Configuration k V ≃ CubePair k V where
  toFun c := ⟨fun i ↦ (c i).base, fun i ↦ (c i).base + (c i).shift, fun i ↦ (c i).side⟩
  invFun p i := ⟨p.firstBase i, p.secondBase i - p.firstBase i, p.side i⟩
  left_inv c := by funext i; cases h : c i; simp [h]
  right_inv p := by cases p; simp

private def sliceCube (c : Configuration k V) (S : Finset (Fin k)) : Cube k V :=
  ⟨fun i ↦ (c i).base + (if i ∈ S then (c i).shift else 0), fun i ↦ (c i).side⟩

private def flags (S T : Finset (Fin k)) : Labels k :=
  fun i ↦ (decide (i ∈ S), decide (i ∈ T))

private lemma slice_vertex (c : Configuration k V) (S T : Finset (Fin k)) :
    (sliceCube c S).vertex T = vertex c (flags S T) := by
  funext i
  simp [sliceCube, Cube.vertex, vertex, flags, Axis.vertex]

private lemma slice_update (c : Configuration k V) {S T : Finset (Fin k)} {j : Fin k}
    (hS : j ∉ S) (hT : j ∉ T) (b d : Bool) :
    Function.update ((sliceCube c S).vertex T) j ((c j).vertex (b,d)) =
      (sliceCube c (if b then insert j S else S)).vertex (if d then insert j T else T) := by
  funext i
  by_cases hi : i = j
  · subst i
    cases b <;> cases d <;> simp [Cube.vertex, sliceCube, Axis.vertex, hS, hT]
  · cases b <;> cases d <;> simp [Cube.vertex, sliceCube, hi]

private lemma slice_value_insert (c : Configuration k G) (B : Finset (Fin k → G))
    (F : (Fin k → G) → G) (hc : RespectsConfiguration B F c)
    (S : Finset (Fin k)) (j : Fin k) (hS : j ∉ S) :
    (sliceCube c S).value F = (sliceCube c (insert j S)).value F := by
  let U := (univ : Finset (Fin k)).erase j
  have hjU : j ∉ U := notMem_erase _ _
  have hu : insert j U = univ := insert_erase (mem_univ _)
  unfold Cube.value
  rw [← hu, sum_powerset_insert hjU, sum_powerset_insert hjU, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun T hT ↦ ?_
  have hjT := notMem_mono (mem_powerset.mp hT) hjU
  have e := hc.2 j (flags S T)
  rw [← slice_vertex] at e
  unfold LineAdditive at e
  simp only [slice_update c hS hjT, Bool.false_eq_true, if_false, if_true] at e
  rw [card_insert_of_notMem hjT, pow_succ]
  linear_combination (-1 : G) ^ T.card * e

/-- Telescoping through the intermediate translated cubes proves equality of
the two alternating sums attached to a respected configuration. -/
theorem respectsCubePair_of_configuration (B : Finset (Fin k → G)) (F : (Fin k → G) → G)
    (c : Configuration k G) (hc : RespectsConfiguration B F c) :
    RespectsCubePair B F (configurationEquivCubePair c) := by
  have first : (configurationEquivCubePair c).first = sliceCube c ∅ := by
    simp [configurationEquivCubePair, CubePair.first, sliceCube]
  have last : (configurationEquivCubePair c).second = sliceCube c univ := by
    simp [configurationEquivCubePair, CubePair.second, sliceCube]
  have same (S : Finset (Fin k)) : (sliceCube c ∅).value F = (sliceCube c S).value F := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert j S hj ih => exact ih.trans (slice_value_insert c B F hc S j hj)
  unfold RespectsCubePair
  rw [first, last]
  exact ⟨fun T ↦ slice_vertex c ∅ T ▸ hc.1 (flags ∅ T),
    fun T ↦ slice_vertex c univ T ▸ hc.1 (flags univ T), same univ⟩

theorem card_respectedConfigurations_le_cubePairs [NeZero P] (B : Finset (Fin k → G)) (φ : B → G) :
    (respectedConfigurations B φ).card ≤ (respectedCubePairs B φ).card := by
  apply card_le_card_of_injOn (configurationEquivCubePair (k := k) (V := G))
  · intro c hc
    apply mem_filter.mpr
    exact ⟨mem_univ _, respectsCubePair_of_configuration B (valueOn B φ) c (mem_filter.mp hc).2⟩
  · exact configurationEquivCubePair.injective.injOn

private def Axis.through (a c d : V) : Axis V := ⟨a, c - a, d - a⟩

private lemma through00 (a c d : V) : (Axis.through a c d).vertex (false,false) = a := by
  simp [Axis.through, Axis.vertex]
private lemma through10 (a c d : V) : (Axis.through a c d).vertex (true,false) = c := by
  simp [Axis.through, Axis.vertex]
private lemma through01 (a c d : V) : (Axis.through a c d).vertex (false,true) = d := by
  simp [Axis.through, Axis.vertex]
private lemma through11 {a b c d : V} (e : a + b = c + d) : (Axis.through a c d).vertex (true,true) = b := by
  simp only [Axis.through, Axis.vertex, if_true]
  calc
    _ = c + d - a := by abel
    _ = _ := by rw [← e]; abel

private lemma unit_energy_card {H A : Type*} [Fintype H] [Add A] [DecidableEq A] (g : H → A) :
    weightedEnergy g (fun _ ↦ 1) =
      ((univ.filter (fun q : (H × H) × (H × H) ↦ g q.1.1 + g q.1.2 = g q.2.1 + g q.2.2)).card : ℝ) := by
  rw [← sum_boole]
  simp only [weightedEnergy, one_mul, Fintype.sum_prod_type]

private lemma unit_energy_le_lines [Fintype V] {I : Type*} [Fintype I]
    [DecidableEq (V × (I → V))]
    (E : Finset V) (σ : E → I → V) (Q : Axis V → Prop)
    (hQ : ∀ a b c d : E, (a : V) + b = (c : V) + d → σ a + σ b = σ c + σ d →
      Q (Axis.through (a : V) c d)) :
    weightedEnergy (fun a : E ↦ ((a : V), σ a)) (fun _ ↦ 1) ≤ ((univ.filter Q).card : ℝ) := by
  rw [unit_energy_card]
  apply Nat.cast_le.mpr
  let pack (q : (E × E) × (E × E)) := Axis.through (q.1.1 : V) q.2.1 q.2.2
  apply card_le_card_of_injOn pack
  · intro q hq
    have e := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨mem_univ _, hQ _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h ⟨⟨a',b'⟩,c',d'⟩ h' eq
    have e : (a : V) + b = (c : V) + d := congrArg Prod.fst (mem_filter.mp h).2
    have e' : (a' : V) + b' = (c' : V) + d' := congrArg Prod.fst (mem_filter.mp h').2
    have ha : a = a' := Subtype.ext (congrArg Axis.base eq)
    subst a'
    have hc : c = c' := Subtype.ext (sub_left_inj.mp (congrArg Axis.shift eq))
    have hd : d = d' := Subtype.ext (sub_left_inj.mp (congrArg Axis.side eq))
    subst c'; subst d'
    have hb : b = b' := Subtype.ext (add_left_cancel (e.trans e'.symm))
    subst b'; rfl

private lemma point_old (c : Configuration k V) (S : Finset (Fin k)) {j : Fin k}
    (hj : j ∉ S) (l : Axis V) (u : Labels k) :
    pointOn (Function.update c j l) S u = Function.update (pointOn c S u) j l.base := by
  funext i
  by_cases hi : i = j
  · subst i; simp [pointOn, hj]
  · simp [pointOn, hi]

private lemma point_new (c : Configuration k V) (S : Finset (Fin k)) (j : Fin k)
    (l : Axis V) (u : Labels k) :
    pointOn (Function.update c j l) (insert j S) u = Function.update (pointOn c S u) j (l.vertex (u j)) := by
  funext i
  by_cases hi : i = j
  · subst i; simp [pointOn]
  · simp [pointOn, hi]

private def SliceGood (B : Finset (Fin k → V)) (F : (Fin k → V) → V) (S : Finset (Fin k))
    (j : Fin k) (c : Configuration k V) (a : V) : Prop :=
  (∀ u, Function.update (pointOn c S u) j a ∈ B) ∧
    ∀ i ∈ S, ∀ u, LineAdditive F (Function.update (pointOn c S u) j a) i (c i)

private lemma good_old (B : Finset (Fin k → V)) (F : (Fin k → V) → V) (S : Finset (Fin k))
    {j : Fin k} (hj : j ∉ S) (c : Configuration k V) (l : Axis V) :
    GoodOn B F S (Function.update c j l) ↔ SliceGood B F S j c l.base := by
  simp only [GoodOn, SliceGood, point_old c S hj]
  constructor <;> rintro ⟨hm,ha⟩ <;> refine ⟨hm, fun i hi u ↦ ?_⟩ <;>
    simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)] using ha i hi u

private def extendLabels (S : Finset (Fin k)) (v : S → Corner) : Labels k :=
  fun i ↦ if hi : i ∈ S then v ⟨i,hi⟩ else (false,false)

private lemma enumerate_vertices (c : Configuration k V) (S : Finset (Fin k)) :
    ∃ u : Fin (4 ^ S.card) → Labels k, ∀ v : Labels k, ∃ i, pointOn c S (u i) = pointOn c S v := by
  have hcard : Fintype.card (S → Corner) = 4 ^ S.card := by simp [Corner]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ extendLabels S (e i), fun v ↦ ⟨e.symm (fun i ↦ v i), ?_⟩⟩
  change pointOn c S (extendLabels S (e (e.symm (fun i : S ↦ v i)))) = pointOn c S v
  rw [e.apply_symm_apply]
  funext i
  by_cases hi : i ∈ S <;> simp [pointOn, extendLabels, hi]

/-- Fixing all other axes, the product property supplies the next coordinate.
There is one simultaneous restriction for each of the `4 ^ S.card` ordered vertices. -/
private theorem extend_count [NeZero P] (B : Finset (Fin k → G)) (φ : B → G)
    {γ : ℝ} (hp : ProductProperty B φ γ) (S : Finset (Fin k)) (j : Fin k)
    (c : Configuration k G) :
    let E := univ.filter (SliceGood B (valueOn B φ) S j c)
    γ ^ (8 * 4 ^ S.card) * (E.card : ℝ) ^ 4 / (P : ℝ) ≤
      ((univ.filter (fun l ↦ GoodOn B (valueOn B φ) (insert j S) (Function.update c j l))).card : ℝ) := by
  let F := valueOn B φ
  let E := univ.filter (SliceGood B F S j c)
  obtain ⟨u, cover⟩ := enumerate_vertices c S
  let Y (i : Fin (4 ^ S.card)) := pointOn c S (u i)
  have old (r : G) (hr : r ∈ E) : SliceGood B F S j c r := (mem_filter.mp hr).2
  have hE (a : E) (i) : Function.update (Y i) j (a : G) ∈ B := (old _ a.2).1 (u i)
  let σ (a : E) (i : Fin (4 ^ S.card)) := φ ⟨Function.update (Y i) j (a : G), hE a i⟩
  have hp' := hp j (4 ^ S.card) Y E hE (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  change γ ^ (8 * 4 ^ S.card) * (E.card : ℝ) ^ 4 / P ≤ _
  have lower : γ ^ (8 * 4 ^ S.card) * (E.card : ℝ) ^ 4 / P ≤
      weightedEnergy (fun a : E ↦ ((a : G), σ a)) (fun _ ↦ 1) := by
    simpa only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] using hp'
  apply le_trans lower
  apply unit_energy_le_lines E σ (fun l ↦ GoodOn B F (insert j S) (Function.update c j l))
  intro a b d e hadd hfreq
  let l := Axis.through (a : G) d e
  have every (q : Corner) : l.vertex q ∈ E := by
    rcases q with ⟨t,v⟩
    cases t <;> cases v
    · simpa only [l, through00] using a.2
    · simpa only [l, through01] using e.2
    · simpa only [l, through10] using d.2
    · simpa only [l, through11 hadd] using b.2
  refine ⟨fun v ↦ ?_, fun i hi v ↦ ?_⟩
  · rw [point_new]
    exact (old _ (every (v j))).1 v
  · rw [point_new]
    by_cases hij : i = j
    · subst i
      rw [Function.update_self]
      obtain ⟨z,hz⟩ := cover v
      change Y z = _ at hz
      rw [← hz]
      unfold LineAdditive
      simp only [Function.update_idem, through00, through11 hadd, through10, through01]
      have hval (a : E) : F (Function.update (Y z) j (a : G)) = σ a z := by
        simp only [F, valueOn, hE, dif_pos, σ]
      simpa only [hval, Pi.add_apply] using congrFun hfreq z
    · rw [Function.update_of_ne hij]
      exact (old _ (every (v j))).2 i ((mem_insert.mp hi).resolve_left hij) v

private def axisEquiv (X : Type*) : Axis X ≃ X × (X × X) where
  toFun l := (l.base, l.shift, l.side)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma axis_card [NeZero P] : Fintype.card (Axis G) = P ^ 3 := by
  rw [Fintype.card_congr (axisEquiv G)]
  simp only [Fintype.card_prod, ZMod.card]
  ring

private def parametersEquiv (k : ℕ) (X : Type*) :
    Configuration k X ≃ (Fin k → X) × (Fin k → X) × (Fin k → X) where
  toFun c := (fun i ↦ (c i).base, fun i ↦ (c i).shift, fun i ↦ (c i).side)
  invFun t i := ⟨t.1 i, t.2.1 i, t.2.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma mean_pair {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 u, f u) = 𝔼 x, 𝔼 y, f (x,y) := by rw [← univ_product_univ, expect_product]

private lemma mean_base {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 l : Axis X, f l.base) = 𝔼 x, f x := by
  calc
    _ = 𝔼 u : X × (X × X), f u.1 := Fintype.expect_equiv (axisEquiv X) _ _ fun _ ↦ rfl
    _ = _ := by rw [mean_pair]; simp

private lemma mean_base_vector {X : Type*} [Fintype X] [Nonempty X] (f : (Fin k → X) → ℝ) :
    (𝔼 c : Configuration k X, f (fun i ↦ (c i).base)) = 𝔼 x, f x := by
  calc
    _ = 𝔼 u : (Fin k → X) × (Fin k → X) × (Fin k → X), f u.1 :=
      Fintype.expect_equiv (parametersEquiv k X) _ _ fun _ ↦ rfl
    _ = _ := by rw [mean_pair]; simp

private lemma mean_update {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    (j : I) (f : (I → X) → ℝ) :
    (𝔼 c, 𝔼 l, f (Function.update c j l)) = 𝔼 c, f c := by
  let e : ((I → X) × X) ≃ ((I → X) × X) :=
    Function.Involutive.toPerm (fun z ↦ (Function.update z.1 j z.2, z.1 j)) (by
      rintro ⟨c,l⟩
      simp [Function.update_idem])
  calc
    _ = 𝔼 z : (I → X) × X, f (Function.update z.1 j z.2) := (mean_pair _).symm
    _ = 𝔼 z : (I → X) × X, f z.1 := Fintype.expect_equiv e _ _ fun _ ↦ rfl
    _ = _ := by rw [mean_pair]; simp

private noncomputable def indicator (p : Prop) : ℝ := if p then 1 else 0

private lemma mean_indicator {X : Type*} [Fintype X] (Q : X → Prop) :
    (𝔼 x, indicator (Q x)) = ((univ.filter Q).card : ℝ) / Fintype.card X := by
  simp only [indicator, Fintype.expect_eq_sum_div_card, sum_boole]

private noncomputable def partialDensity [NeZero P] (B : Finset (Fin k → G))
    (F : (Fin k → G) → G) (S : Finset (Fin k)) : ℝ :=
  𝔼 c, indicator (GoodOn B F S c)

private lemma density_empty [NeZero P] (B : Finset (Fin k → G)) (F : (Fin k → G) → G) :
    partialDensity B F ∅ = (B.card : ℝ) / (P : ℝ) ^ k := by
  have h (c : Configuration k G) : GoodOn B F ∅ c ↔ (fun i ↦ (c i).base) ∈ B := by
    have e (u : Labels k) : pointOn c ∅ u = fun i ↦ (c i).base := by funext i; simp [pointOn]
    simp [GoodOn, e]
  simp only [partialDensity, h]
  rw [mean_base_vector (fun x ↦ indicator (x ∈ B)), mean_indicator]
  simp [ZMod.card]

private lemma density_univ [NeZero P] (B : Finset (Fin k → G)) (φ : B → G) :
    partialDensity B (valueOn B φ) univ = ((respectedConfigurations B φ).card : ℝ) / (P : ℝ) ^ (3*k) := by
  simp only [partialDensity, goodOn_univ, mean_indicator, respectedConfigurations,
    Configuration, Fintype.card_fun, Fintype.card_fin, axis_card, Nat.cast_pow, pow_mul]

private lemma mean_fourth {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (𝔼 x, f x) ^ 4 ≤ 𝔼 x, f x ^ 4 := by
  have cs (g : X → ℝ) : (𝔼 x, g x) ^ 2 ≤ 𝔼 x, g x ^ 2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : X ↦ (1 : ℝ)) g
  calc
    _ = ((𝔼 x, f x) ^ 2) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (cs f) 2
    _ ≤ 𝔼 x, (f x ^ 2) ^ 2 := cs _
    _ = _ := expect_congr rfl fun _ _ ↦ by ring

/-- Expanding coordinate `j` takes a fourth moment of the good slice densities. -/
private lemma density_insert [NeZero P] (B : Finset (Fin k → G)) (φ : B → G) {γ : ℝ}
    (hγ : 0 ≤ γ) (hp : ProductProperty B φ γ) (S : Finset (Fin k)) (j : Fin k) (hj : j ∉ S) :
    γ ^ (8 * 4 ^ S.card) * partialDensity B (valueOn B φ) S ^ 4 ≤
      partialDensity B (valueOn B φ) (insert j S) := by
  let F := valueOn B φ
  let E (c : Configuration k G) := univ.filter (SliceGood B F S j c)
  let d (c : Configuration k G) := ((E c).card : ℝ) / (P : ℝ)
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have avg (c : Configuration k G) :
      (𝔼 l : Axis G, indicator (GoodOn B F S (Function.update c j l))) = d c := by
    simp only [good_old B F S hj c]
    rw [mean_base (fun r ↦ indicator (SliceGood B F S j c r)), mean_indicator, ZMod.card]
  have hd : (𝔼 c, d c) = partialDensity B F S := by
    calc
      _ = 𝔼 c, 𝔼 l : Axis G, indicator (GoodOn B F S (Function.update c j l)) :=
        expect_congr rfl fun c _ ↦ (avg c).symm
      _ = _ := mean_update j (fun c ↦ indicator (GoodOn B F S c))
  have next (c : Configuration k G) : γ ^ (8 * 4 ^ S.card) * d c ^ 4 ≤
      𝔼 l : Axis G, indicator (GoodOn B F (insert j S) (Function.update c j l)) := by
    rw [mean_indicator, axis_card, Nat.cast_pow]
    apply (le_div_iff₀ (pow_pos hP 3)).2
    calc
      _ = γ ^ (8 * 4 ^ S.card) * ((E c).card : ℝ) ^ 4 / P := by
        dsimp only [d]
        field_simp
      _ ≤ _ := extend_count B φ hp S j c
  change γ ^ (8 * 4 ^ S.card) * partialDensity B F S ^ 4 ≤ _
  calc
    _ = γ ^ (8 * 4 ^ S.card) * (𝔼 c, d c) ^ 4 := by rw [hd]
    _ ≤ γ ^ (8 * 4 ^ S.card) * (𝔼 c, d c ^ 4) :=
      mul_le_mul_of_nonneg_left (mean_fourth d) (pow_nonneg hγ _)
    _ = 𝔼 c, γ ^ (8 * 4 ^ S.card) * d c ^ 4 := mul_expect ..
    _ ≤ _ := expect_le_expect fun c _ ↦ next c
    _ = _ := mean_update j (fun c ↦ indicator (GoodOn B F (insert j S) c))

private lemma iterate_density {I : Type*} [DecidableEq I] (D : Finset I → ℝ) {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h0 : β ≤ D ∅)
    (step : ∀ S j, j ∉ S → γ ^ (8 * 4 ^ S.card) * D S ^ 4 ≤ D (insert j S))
    (S : Finset I) : β ^ (4 ^ S.card) * γ ^ (2 * S.card * 4 ^ S.card) ≤ D S := by
  induction S using Finset.induction_on with
  | empty => simpa using h0
  | insert j S hj ih =>
    have he : 2 * (S.card + 1) * 4 ^ (S.card + 1) =
        8 * 4 ^ S.card + (2 * S.card * 4 ^ S.card) * 4 := by rw [pow_succ]; ring
    calc
      _ = γ ^ (8 * 4 ^ S.card) * (β ^ (4 ^ S.card) * γ ^ (2 * S.card * 4 ^ S.card)) ^ 4 := by
        rw [card_insert_of_notMem hj, he, pow_succ (4:ℕ) S.card, pow_add, mul_pow]
        simp only [← pow_mul]
        ring
      _ ≤ γ ^ (8 * 4 ^ S.card) * D S ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hβ _) (pow_nonneg hγ _)) ih 4)
          (pow_nonneg hγ _)
      _ ≤ _ := step S j hj

/-- Both counts using a lower bound on the density, as supplied by derivative
spectrum selection. -/
theorem respected_counts_of_density_lower_bound [NeZero P] (B : Finset (Fin k → G)) (φ : B → G)
    {β γ : ℝ} (hβ : 0 ≤ β) (hsize : β * (P : ℝ) ^ k ≤ (B.card : ℝ))
    (hγ : 0 ≤ γ) (hp : ProductProperty B φ γ) :
    let L := β ^ (4 ^ k) * γ ^ (2 * k * 4 ^ k) * (P : ℝ) ^ (3 * k)
    L ≤ ((respectedConfigurations B φ).card : ℝ) ∧ L ≤ ((respectedCubePairs B φ).card : ℝ) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have h0 : β ≤ partialDensity B (valueOn B φ) ∅ := by
    rw [density_empty]
    exact (le_div_iff₀ (pow_pos hP _)).2 hsize
  have h := iterate_density _ hβ hγ h0 (density_insert B φ hγ hp) univ
  simp only [card_univ, Fintype.card_fin, density_univ] at h
  have hc := (le_div_iff₀ (pow_pos hP _)).mp h
  exact ⟨hc, hc.trans (Nat.cast_le.mpr (card_respectedConfigurations_le_cubePairs B φ))⟩

/-- Gowers's Lemma 14.4. A set of density `β` with the `γ` product property
has at least `β^(4^k) γ^(2k·4^k) P^(3k)` respected ordered configurations. -/
theorem gowers_lemma_14_4 [NeZero P] (B : Finset (Fin k → G)) (φ : B → G) {β γ : ℝ}
    (hsize : (B.card : ℝ) = β * (P : ℝ) ^ k) (hγ : 0 ≤ γ) (hp : ProductProperty B φ γ) :
    β ^ (4 ^ k) * γ ^ (2 * k * 4 ^ k) * (P : ℝ) ^ (3 * k) ≤
      ((respectedConfigurations B φ).card : ℝ) := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hb : β = (B.card : ℝ) / (P : ℝ) ^ k := (eq_div_iff (pow_pos hP _).ne').2 hsize.symm
  have hβ : 0 ≤ β := hb ▸ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hP.le _)
  exact (respected_counts_of_density_lower_bound B φ hβ hsize.ge hγ hp).1

/-- Gowers's Corollary 14.5, with ordered congruent cubes and equality of
their alternating vertex sums. -/
theorem gowers_corollary_14_5 [NeZero P] (B : Finset (Fin k → G)) (φ : B → G) {β γ : ℝ}
    (hsize : (B.card : ℝ) = β * (P : ℝ) ^ k) (hγ : 0 ≤ γ) (hp : ProductProperty B φ γ) :
    β ^ (4 ^ k) * γ ^ (2 * k * 4 ^ k) * (P : ℝ) ^ (3 * k) ≤
      ((respectedCubePairs B φ).card : ℝ) :=
  (gowers_lemma_14_4 B φ hsize hγ hp).trans (Nat.cast_le.mpr (card_respectedConfigurations_le_cubePairs B φ))


end E138.GraphArrangements
