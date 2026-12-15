import Submission.Gap
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-!
# An anchor/twin additive Ramsey bound

This file formalizes the construction in Sections 2.1–2.2 of
`E812OffDiagNew.md`.  Red edges are graph adjacency, blue edges are adjacency
in the complement.  The result is additive and does not settle Erdős 812's
uniform ratio question.
-/

open Erdos812Gap

namespace Erdos812StrongAdditive

/- ## The finite design -/

/-- The hypotheses needed for the anchor/twin construction.  `budget` is the
finite-set form of the intersection/independence inequality (2): `O` consists
of selected old vertices and `T` of twins compatible with the anchors `J`.
The edge hypothesis is used in the induction producing larger designs.
This packages the `m = q = s-1` specialization used in Section 2.2;
it is not the arbitrary `m, q` version of the general lemma. -/
structure Design (K : Type) [Fintype K] [DecidableEq K] where
  blue : SimpleGraph K
  sets : K → Finset K
  triangleFree : blue.CliqueFree 3
  edge : ∃ i j, blue.Adj i j
  independent : ∀ a, blue.IsIndepSet (sets a)
  budget : ∀ J O T : Finset K, J.Nonempty →
    (∀ i ∈ O, ∀ a ∈ J, i ∈ sets a) →
    (∀ i ∈ T, ∀ a ∈ J, i ∉ sets a) →
    blue.IsIndepSet T →
    J.card + O.card + T.card ≤ Fintype.card K

/-- The blue path `0--1--2--3` in the base design. -/
def path4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i h; omega⟩

instance : DecidableRel path4.Adj := by
  unfold path4
  infer_instance

/-- The four sets in the base design, in the order given in the reference. -/
def baseSets : Fin 4 → Finset (Fin 4) := ![{2}, {0, 3}, {1}, {0}]

/-- The common intersection of the sets indexed by a set of anchors. -/
def commonBase (J : Finset (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => ∀ a ∈ J, i ∈ baseSets a)

lemma path4_triangleFree : path4.CliqueFree 3 := by
  unfold SimpleGraph.CliqueFree
  decide

lemma path4_has_edge : ∃ i j, path4.Adj i j := by
  exact ⟨0, 1, by decide⟩

lemma baseSets_independent : ∀ a, path4.IsIndepSet (baseSets a) := by
  decide

-- Check the sixteen choices of anchors and sixteen choices of the twin set.
-- The old set is bounded by its largest possible choice, the common intersection.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
lemma base_budget_checked : ∀ J T : Finset (Fin 4), J.Nonempty →
    (∀ i ∈ T, ∀ a ∈ J, i ∉ baseSets a) →
    path4.IsIndepSet T → J.card + (commonBase J).card + T.card ≤ 4 := by
  decide

/-- The explicit four-vertex design.  The finite verification uses `decide`,
not an external evaluator. -/
def baseDesign : Design (Fin 4) where
  blue := path4
  sets := baseSets
  triangleFree := path4_triangleFree
  edge := path4_has_edge
  independent := baseSets_independent
  budget := by
    intro J O T hJ hO hT hi
    have hsub : O ⊆ commonBase J := by
      intro i hiO
      simp only [commonBase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hO i hiO
    have hc := Finset.card_le_card hsub
    have h := base_budget_checked J T hJ hT hi
    simpa using (show J.card + O.card + T.card ≤ 4 by omega)

/-- Adjoin an isolated vertex to the blue graph. -/
def addIsolated {K : Type} (H : SimpleGraph K) : SimpleGraph (K ⊕ Unit) where
  Adj
    | .inl i, .inl j => H.Adj i j
    | _, _ => False
  symm := ⟨by rintro (i | u) (j | v) h <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by rintro (i | u) h <;> simp_all⟩

/-- Every old anchor sees the new isolated label; the new anchor sees no
labels.  This is precisely the inductive step of Section 2.2. -/
def addSets {K : Type} [Fintype K] [DecidableEq K] (A : K → Finset K) :
    K ⊕ Unit → Finset (K ⊕ Unit)
  | .inl a => (A a).disjSum {()}
  | .inr _ => ∅

@[simp] lemma addSets_inl_inl {K : Type} [Fintype K] [DecidableEq K]
    (A : K → Finset K) (a i : K) :
    Sum.inl i ∈ addSets A (Sum.inl a) ↔ i ∈ A a := by simp [addSets]

@[simp] lemma addSets_inr_inl {K : Type} [Fintype K] [DecidableEq K]
    (A : K → Finset K) (a : K) (u : Unit) :
    Sum.inr u ∈ addSets A (Sum.inl a) := by cases u; simp [addSets]

@[simp] lemma addSets_inr {K : Type} [Fintype K] [DecidableEq K]
    (A : K → Finset K) (u : Unit) : addSets A (Sum.inr u) = ∅ := rfl

lemma addIsolated_indep_left {K : Type} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} {T : Finset (K ⊕ Unit)}
    (hT : (addIsolated H).IsIndepSet T) : H.IsIndepSet T.toLeft := by
  intro i hi j hj hij
  have hi' : Sum.inl i ∈ T := by simpa using hi
  have hj' : Sum.inl j ∈ T := by simpa using hj
  have h := hT hi' hj' (by simpa using hij)
  exact h

lemma addIsolated_triangleFree {K : Type} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} (hH : H.CliqueFree 3) : (addIsolated H).CliqueFree 3 := by
  intro S hS
  by_cases hright : S.toRight.Nonempty
  · obtain ⟨u, hu⟩ := hright
    have hu' : Sum.inr u ∈ S := by simpa using hu
    have hs : S.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra hxy
      have hxU : x = Sum.inr u := by
        by_contra hxu
        have ha := hS.isClique hu' hx (Ne.symm hxu)
        cases x <;> simp [addIsolated] at ha
      have hyU : y = Sum.inr u := by
        by_contra hyu
        have ha := hS.isClique hu' hy (Ne.symm hyu)
        cases y <;> simp [addIsolated] at ha
      exact hxy (hxU.trans hyU.symm)
    have hcard := hS.card_eq
    omega
  · have hr : S.toRight.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hright)
    have hc : H.IsClique S.toLeft := by
      intro i hi j hj hij
      exact hS.isClique (by simpa using hi) (by simpa using hj) (by simpa using hij)
    have hs := Finset.card_toLeft_add_card_toRight (u := S)
    apply hH S.toLeft
    exact ⟨hc, by have hcard := hS.card_eq; omega⟩

lemma addSets_independent {K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (a : K ⊕ Unit) :
    (addIsolated D.blue).IsIndepSet (addSets D.sets a) := by
  cases a with
  | inr u => simp [addSets, SimpleGraph.isIndepSet_iff]
  | inl a =>
    intro i hi j hj hij
    cases i with
    | inr u => cases j <;> simp [addIsolated]
    | inl i =>
      cases j with
      | inr u => simp [addIsolated]
      | inl j =>
        have hi' : i ∈ D.sets a := by simpa using hi
        have hj' : j ∈ D.sets a := by simpa using hj
        exact D.independent a hi' hj' (by simpa using hij)

/-- An independent set omits a vertex whenever the graph has an edge. -/
lemma indep_card_lt_of_edge {K : Type} [Fintype K] [DecidableEq K]
    {H : SimpleGraph K} (he : ∃ i j, H.Adj i j) {T : Finset K}
    (hT : H.IsIndepSet T) : T.card < Fintype.card K := by
  obtain ⟨i, j, hij⟩ := he
  have hne : T ≠ Finset.univ := by
    intro heq
    have hi : i ∈ T := by rw [heq]; simp
    have hj : j ∈ T := by rw [heq]; simp
    exact hT hi hj hij.ne hij
  have hss : T ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
  simpa using Finset.card_lt_card hss

lemma unit_card_le_one (T : Finset Unit) : T.card ≤ 1 := by
  simpa using Finset.card_le_univ T

/-- The budget survives adding an isolated label and one new anchor. -/
lemma addSets_budget {K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (J O T : Finset (K ⊕ Unit)) (hJ : J.Nonempty)
    (hO : ∀ i ∈ O, ∀ a ∈ J, i ∈ addSets D.sets a)
    (hT : ∀ i ∈ T, ∀ a ∈ J, i ∉ addSets D.sets a)
    (hi : (addIsolated D.blue).IsIndepSet T) :
    J.card + O.card + T.card ≤ Fintype.card (K ⊕ Unit) := by
  have jcard := Finset.card_toLeft_add_card_toRight (u := J)
  have ocard := Finset.card_toLeft_add_card_toRight (u := O)
  have tcard := Finset.card_toLeft_add_card_toRight (u := T)
  have jR := unit_card_le_one J.toRight
  have oR := unit_card_le_one O.toRight
  have tR := unit_card_le_one T.toRight
  have hiL := addIsolated_indep_left hi
  have hOL : ∀ i ∈ O.toLeft, ∀ a ∈ J.toLeft, i ∈ D.sets a := by
    intro i hiO a haJ
    have hiO' : Sum.inl i ∈ O := by simpa using hiO
    have haJ' : Sum.inl a ∈ J := by simpa using haJ
    simpa using hO _ hiO' _ haJ'
  have hTL : ∀ i ∈ T.toLeft, ∀ a ∈ J.toLeft, i ∉ D.sets a := by
    intro i hiT a haJ
    have hiT' : Sum.inl i ∈ T := by simpa using hiT
    have haJ' : Sum.inl a ∈ J := by simpa using haJ
    simpa using hT _ hiT' _ haJ'
  have ho0_of_new : J.toRight.Nonempty → O.card = 0 := by
    rintro ⟨u, hu⟩
    have hu' : Sum.inr u ∈ J := by simpa using hu
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hiO
    have h := hO i hiO (Sum.inr u) hu'
    simp at h
  simp only [Fintype.card_sum, Fintype.card_unit]
  by_cases hJL : J.toLeft.Nonempty
  · obtain ⟨a, ha⟩ := hJL
    have ha' : Sum.inl a ∈ J := by simpa using ha
    have htR0 : T.toRight.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu' : Sum.inr u ∈ T := by simpa using hu
      have h := hT (Sum.inr u) hu' (Sum.inl a) ha'
      exact h (addSets_inr_inl D.sets a u)
    by_cases hJR : J.toRight.Nonempty
    · have ho0 := ho0_of_new hJR
      have hbase := D.budget J.toLeft ∅ T.toLeft ⟨a, ha⟩ (by simp) hTL hiL
      simp only [Finset.card_empty, Nat.add_zero] at hbase
      omega
    · have hjR0 : J.toRight.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJR)
      have hbase := D.budget J.toLeft O.toLeft T.toLeft ⟨a, ha⟩ hOL hTL hiL
      omega
  · have hjL0 : J.toLeft.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hJL)
    have hJR : J.toRight.Nonempty := by
      apply Finset.card_pos.mp
      have hjpos := Finset.card_pos.mpr hJ
      omega
    have ho0 := ho0_of_new hJR
    have htL := indep_card_lt_of_edge D.edge hiL
    omega

/-- The inductive design step. -/
def Design.next {K : Type} [Fintype K] [DecidableEq K] (D : Design K) : Design (K ⊕ Unit) where
  blue := addIsolated D.blue
  sets := addSets D.sets
  triangleFree := addIsolated_triangleFree D.triangleFree
  edge := by
    obtain ⟨i, j, hij⟩ := D.edge
    exact ⟨Sum.inl i, Sum.inl j, hij⟩
  independent := addSets_independent D
  budget := addSets_budget D

/-- The index type after adjoining `k` isolated labels to the base path. -/
def Index : ℕ → Type
  | 0 => Fin 4
  | k + 1 => Index k ⊕ Unit

instance indexFintype : (k : ℕ) → Fintype (Index k)
  | 0 => inferInstanceAs (Fintype (Fin 4))
  | k + 1 => by
    change Fintype (Index k ⊕ Unit)
    letI : Fintype (Index k) := indexFintype k
    infer_instance

instance indexDecidableEq : (k : ℕ) → DecidableEq (Index k)
  | 0 => inferInstanceAs (DecidableEq (Fin 4))
  | k + 1 => by
    change DecidableEq (Index k ⊕ Unit)
    letI : DecidableEq (Index k) := indexDecidableEq k
    infer_instance

lemma index_card (k : ℕ) : Fintype.card (Index k) = 4 + k := by
  induction k with
  | zero =>
    change Fintype.card (Fin 4) = 4
    exact Fintype.card_fin 4
  | succ k ih =>
    change Fintype.card (Index k ⊕ Unit) = 4 + (k + 1)
    simp only [Fintype.card_sum, Fintype.card_unit, ih]
    omega

/-- The family of designs for all `s ≥ 5`, with `4+k=s-1` labels. -/
def design : (k : ℕ) → Design (Index k)
  | 0 => baseDesign
  | k + 1 => (design k).next


/- ## The general anchor/twin construction -/

/-- An old outside part, selected old vertices, their twins, and anchors. -/
abbrev Vertices (X K : Type) := X ⊕ (K ⊕ (K ⊕ K))

/-- The red graph.  The old graph is on `X ⊕ K`, the selected clique being
its right part.  Twin `i` copies old vertex `i`, the blue twin graph is
`D.blue`, and the anchor incidences are those specified by `D.sets`. -/
def anchorTwin {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) : SimpleGraph (Vertices X K) where
  Adj
    | .inl x, .inl y => G.Adj (.inl x) (.inl y)
    | .inl x, .inr (.inl j) => G.Adj (.inl x) (.inr j)
    | .inl x, .inr (.inr (.inl j)) => G.Adj (.inl x) (.inr j)
    | .inl _, .inr (.inr (.inr _)) => False
    | .inr (.inl i), .inl y => G.Adj (.inr i) (.inl y)
    | .inr (.inl i), .inr (.inl j) => G.Adj (.inr i) (.inr j)
    | .inr (.inl i), .inr (.inr (.inl j)) => G.Adj (.inr i) (.inr j)
    | .inr (.inl i), .inr (.inr (.inr a)) => i ∈ D.sets a
    | .inr (.inr (.inl i)), .inl y => G.Adj (.inr i) (.inl y)
    | .inr (.inr (.inl i)), .inr (.inl j) => G.Adj (.inr i) (.inr j)
    | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => D.blueᶜ.Adj i j
    | .inr (.inr (.inl i)), .inr (.inr (.inr a)) => i ∉ D.sets a
    | .inr (.inr (.inr _)), .inl _ => False
    | .inr (.inr (.inr a)), .inr (.inl i) => i ∈ D.sets a
    | .inr (.inr (.inr a)), .inr (.inr (.inl i)) => i ∉ D.sets a
    | .inr (.inr (.inr a)), .inr (.inr (.inr b)) => a ≠ b
  symm := ⟨by
    rintro (x | (i | (i | a))) (y | (j | (j | b))) h <;>
      simp_all [SimpleGraph.adj_comm, eq_comm]⟩
  loopless := ⟨by
    rintro (x | (i | (i | a))) <;> simp⟩

abbrev outside {X K : Type} (S : Finset (Vertices X K)) := S.toLeft
abbrev selected {X K : Type} (S : Finset (Vertices X K)) := S.toRight.toLeft
abbrev twins {X K : Type} (S : Finset (Vertices X K)) := S.toRight.toRight.toLeft
abbrev anchors {X K : Type} (S : Finset (Vertices X K)) := S.toRight.toRight.toRight

lemma card_parts {X K : Type} (S : Finset (Vertices X K)) :
    (outside S).card + (selected S).card + (twins S).card + (anchors S).card = S.card := by
  have h1 := Finset.card_toLeft_add_card_toRight (u := S)
  have h2 := Finset.card_toLeft_add_card_toRight (u := S.toRight)
  have h3 := Finset.card_toLeft_add_card_toRight (u := S.toRight.toRight)
  dsimp only [outside, selected, twins, anchors]
  omega

/-- Forget which of an old selected vertex and its twin was chosen. -/
def project {X K : Type} : Vertices X K → X ⊕ K
  | .inl x => .inl x
  | .inr (.inl i) => .inr i
  | .inr (.inr (.inl i)) => .inr i
  | .inr (.inr (.inr i)) => .inr i

def IsCore {X K : Type} : Vertices X K → Prop
  | .inr (.inr (.inr _)) => False
  | _ => True

lemma red_project_adj {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K))
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    {u v : Vertices X K} (hu : IsCore u) (hv : IsCore v)
    (h : (anchorTwin D G).Adj u v) : G.Adj (project u) (project v) := by
  rcases u with (x | (i | (i | a))) <;>
    rcases v with (y | (j | (j | b))) <;>
    simp_all [IsCore, project, anchorTwin, SimpleGraph.compl_adj]

lemma core_of_no_anchor {X K : Type} {S : Finset (Vertices X K)}
    (hA : anchors S = ∅) {v : Vertices X K} (hv : v ∈ S) : IsCore v := by
  rcases v with (x | (i | (i | a))) <;> simp [IsCore]
  have ha : a ∈ anchors S := by simpa using hv
  rw [hA] at ha
  simp at ha

/-- A red clique without anchors projects injectively to an old red clique. -/
lemma red_card_lt_of_no_anchor {X K : Type} [DecidableEq X] [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {s : ℕ}
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    (hfree : G.CliqueFree s) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G).IsClique S) (hA : anchors S = ∅) : S.card < s := by
  classical
  have hmap : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj (project u) (project v) := by
    intro u hu v hv huv
    exact red_project_adj D G hsel (core_of_no_anchor hA hu) (core_of_no_anchor hA hv)
      (hS hu hv huv)
  have hinj : Set.InjOn (project : Vertices X K → X ⊕ K) S := by
    intro u hu v hv heq
    by_contra huv
    have hadj := hmap u hu v hv huv
    rw [heq] at hadj
    exact (G.irrefl hadj)
  have hc : G.IsClique (S.image project) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact hmap u hu v hv (fun heq => hxy (congrArg project heq))
  have h := clique_card_lt G hfree hc
  rwa [Finset.card_image_of_injOn hinj] at h

lemma red_outside_empty_of_anchor {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G).IsClique S) (hA : (anchors S).Nonempty) : outside S = ∅ := by
  obtain ⟨a, ha⟩ := hA
  have ha' : (Sum.inr (Sum.inr (Sum.inr a)) : Vertices X K) ∈ S := by simpa using ha
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : (Sum.inl x : Vertices X K) ∈ S := by simpa using hx
  have h := hS hx' ha' (by simp)
  exact h

lemma red_selected_compatible {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G).IsClique S) :
    ∀ i ∈ selected S, ∀ a ∈ anchors S, i ∈ D.sets a := by
  intro i hi a ha
  have hi' : (Sum.inr (Sum.inl i) : Vertices X K) ∈ S := by simpa using hi
  have ha' : (Sum.inr (Sum.inr (Sum.inr a)) : Vertices X K) ∈ S := by simpa using ha
  exact hS hi' ha' (by simp)

lemma red_twins_compatible {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G).IsClique S) :
    ∀ i ∈ twins S, ∀ a ∈ anchors S, i ∉ D.sets a := by
  intro i hi a ha
  have hi' : (Sum.inr (Sum.inr (Sum.inl i)) : Vertices X K) ∈ S := by simpa using hi
  have ha' : (Sum.inr (Sum.inr (Sum.inr a)) : Vertices X K) ∈ S := by simpa using ha
  exact hS hi' ha' (by simp)

lemma red_twins_independent {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G).IsClique S) : D.blue.IsIndepSet (twins S) := by
  intro i hi j hj hij
  have hi' : (Sum.inr (Sum.inr (Sum.inl i)) : Vertices X K) ∈ S := by simpa using hi
  have hj' : (Sum.inr (Sum.inr (Sum.inl j)) : Vertices X K) ∈ S := by simpa using hj
  have h := hS hi' hj' (by simpa using hij)
  exact ((SimpleGraph.compl_adj D.blue i j).mp h).2

/-- A red clique meeting anchors obeys the design's budget. -/
lemma red_card_le_of_anchor {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G).IsClique S) (hA : (anchors S).Nonempty) :
    S.card ≤ Fintype.card K := by
  have ho : (outside S).card = 0 := by rw [red_outside_empty_of_anchor D G hS hA]; simp
  have hb := D.budget (anchors S) (selected S) (twins S) hA
    (red_selected_compatible D G hS) (red_twins_compatible D G hS)
    (red_twins_independent D G hS)
  have hp := card_parts S
  omega

/-- The red graph remains `s`-clique-free. -/
theorem anchorTwin_red_free {X K : Type} [DecidableEq X] [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {s : ℕ}
    (hsize : Fintype.card K < s)
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    (hfree : G.CliqueFree s) : (anchorTwin D G).CliqueFree s := by
  intro S hS
  by_cases hA : (anchors S).Nonempty
  · have h := red_card_le_of_anchor D G hS.isClique hA
    have hc := hS.card_eq
    omega
  · have hA0 : anchors S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have h := red_card_lt_of_no_anchor D G hsel hfree hS.isClique hA0
    have hc := hS.card_eq
    omega


/- The blue analysis: in the selected/twin block the only blue old--old
edges are absent, the old--twin edges form a matching, and the twin--twin
blue graph is triangle-free.  With an anchor the usable block is independent. -/

lemma blue_anchor_card {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) : (anchors S).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  have ha' : (Sum.inr (Sum.inr (Sum.inr a)) : Vertices X K) ∈ S := by simpa using ha
  have hb' : (Sum.inr (Sum.inr (Sum.inr b)) : Vertices X K) ∈ S := by simpa using hb
  have h := hS ha' hb' (by simpa using hab)
  simp [SimpleGraph.compl_adj, anchorTwin, hab] at h

lemma blue_selected_card {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K))
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    {S : Finset (Vertices X K)} (hS : (anchorTwin D G)ᶜ.IsClique S) :
    (selected S).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have hi' : (Sum.inr (Sum.inl i) : Vertices X K) ∈ S := by simpa using hi
  have hj' : (Sum.inr (Sum.inl j) : Vertices X K) ∈ S := by simpa using hj
  have h := hS hi' hj' (by simpa using hij)
  have hn : ¬G.Adj (.inr i) (.inr j) := by
    simpa [SimpleGraph.compl_adj, anchorTwin, hij] using h
  exact hn (hsel i j hij)

lemma blue_twins_clique {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) : D.blue.IsClique (twins S) := by
  intro i hi j hj hij
  have hi' : (Sum.inr (Sum.inr (Sum.inl i)) : Vertices X K) ∈ S := by simpa using hi
  have hj' : (Sum.inr (Sum.inr (Sum.inl j)) : Vertices X K) ∈ S := by simpa using hj
  have h := hS hi' hj' (by simpa using hij)
  simpa [SimpleGraph.compl_adj, anchorTwin, hij] using h

lemma blue_twins_card {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) : (twins S).card ≤ 2 := by
  have h := clique_card_lt D.blue D.triangleFree (blue_twins_clique D G hS)
  omega

lemma blue_twins_match_selected {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K))
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    {S : Finset (Vertices X K)} (hS : (anchorTwin D G)ᶜ.IsClique S)
    {i : K} (hi : i ∈ selected S) : ∀ j ∈ twins S, j = i := by
  intro j hj
  by_contra hji
  have hij : i ≠ j := Ne.symm hji
  have hi' : (Sum.inr (Sum.inl i) : Vertices X K) ∈ S := by simpa using hi
  have hj' : (Sum.inr (Sum.inr (Sum.inl j)) : Vertices X K) ∈ S := by simpa using hj
  have h := hS hi' hj' (by simp)
  have hn : ¬G.Adj (.inr i) (.inr j) := by
    simpa [SimpleGraph.compl_adj, anchorTwin] using h
  exact hn (hsel i j hij)

/-- The selected/twin block has no blue triangle. -/
lemma blue_block_card {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K))
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    {S : Finset (Vertices X K)} (hS : (anchorTwin D G)ᶜ.IsClique S) :
    (selected S).card + (twins S).card ≤ 2 := by
  have hs := blue_selected_card D G hsel hS
  by_cases hselne : (selected S).Nonempty
  · obtain ⟨i, hi⟩ := hselne
    have hmatch := blue_twins_match_selected D G hsel hS hi
    have ht : (twins S).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj k hk
      exact (hmatch j hj).trans (hmatch k hk).symm
    omega
  · have hs0 : (selected S).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hselne)
    have ht := blue_twins_card D G hS
    omega

lemma blue_selected_not_mem {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) {i a : K}
    (hi : i ∈ selected S) (ha : a ∈ anchors S) : i ∉ D.sets a := by
  have hi' : (Sum.inr (Sum.inl i) : Vertices X K) ∈ S := by simpa using hi
  have ha' : (Sum.inr (Sum.inr (Sum.inr a)) : Vertices X K) ∈ S := by simpa using ha
  have h := hS hi' ha' (by simp)
  simpa [SimpleGraph.compl_adj, anchorTwin] using h

lemma blue_twin_mem {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) {i a : K}
    (hi : i ∈ twins S) (ha : a ∈ anchors S) : i ∈ D.sets a := by
  have hi' : (Sum.inr (Sum.inr (Sum.inl i)) : Vertices X K) ∈ S := by simpa using hi
  have ha' : (Sum.inr (Sum.inr (Sum.inr a)) : Vertices X K) ∈ S := by simpa using ha
  have h := hS hi' ha' (by simp)
  simpa [SimpleGraph.compl_adj, anchorTwin] using h

/-- Blue neighbours of an anchor in the selected/twin block are mutually
nonadjacent in blue: no matching pair is usable and the usable twin labels
form one of the independent sets of the design. -/
lemma blue_block_card_of_anchor {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K))
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    {S : Finset (Vertices X K)} (hS : (anchorTwin D G)ᶜ.IsClique S)
    (ha : (anchors S).Nonempty) : (selected S).card + (twins S).card ≤ 1 := by
  obtain ⟨a, ha⟩ := ha
  have hs := blue_selected_card D G hsel hS
  by_cases hselne : (selected S).Nonempty
  · obtain ⟨i, hi⟩ := hselne
    have hnot := blue_selected_not_mem D G hS hi ha
    have hmatch := blue_twins_match_selected D G hsel hS hi
    have ht0 : twins S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hjmem := blue_twin_mem D G hS hj ha
      rw [hmatch j hj] at hjmem
      exact hnot hjmem
    have ht : (twins S).card = 0 := by rw [ht0]; simp
    omega
  · have hs0 : (selected S).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hselne)
    have ht : (twins S).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      have hadj := blue_twins_clique D G hS hi hj hij
      have hiA := blue_twin_mem D G hS hi ha
      have hjA := blue_twin_mem D G hS hj ha
      exact D.independent a hiA hjA hij hadj
    omega

lemma blue_outside_clique {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) :
    Gᶜ.IsClique ((outside S).map (Function.Embedding.inl : X ↪ X ⊕ K)) := by
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
  have hx' : (Sum.inl x : Vertices X K) ∈ S := by simpa using hx
  have hy' : (Sum.inl y : Vertices X K) ∈ S := by simpa using hy
  have h := hS hx' hy' (by simpa using huv)
  simpa [SimpleGraph.compl_adj, anchorTwin] using h

lemma blue_outside_card_lt {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {t : ℕ} (hfree : Gᶜ.CliqueFree t)
    {S : Finset (Vertices X K)} (hS : (anchorTwin D G)ᶜ.IsClique S) :
    (outside S).card < t := by
  have h := clique_card_lt Gᶜ hfree (blue_outside_clique D G hS)
  simpa using h

/-- If a blue clique meets the block, the outside slice together with that
block vertex's old label is a blue clique in the old graph. -/
lemma blue_outside_card_lt_of_block {X K : Type} [DecidableEq X] [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {t : ℕ} (hfree : Gᶜ.CliqueFree t)
    {S : Finset (Vertices X K)} (hS : (anchorTwin D G)ᶜ.IsClique S)
    (hblock : (selected S).Nonempty ∨ (twins S).Nonempty) :
    (outside S).card + 1 < t := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∈ selected S ∨ i ∈ twins S := by
    rcases hblock with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr hi⟩
  have hcross : ∀ x ∈ outside S, Gᶜ.Adj (.inr i) (.inl x) := by
    intro x hx
    have hx' : (Sum.inl x : Vertices X K) ∈ S := by simpa using hx
    rcases hi with hi | hi
    · have hi' : (Sum.inr (Sum.inl i) : Vertices X K) ∈ S := by simpa using hi
      have h := hS hi' hx' (by simp)
      simpa [SimpleGraph.compl_adj, anchorTwin] using h
    · have hi' : (Sum.inr (Sum.inr (Sum.inl i)) : Vertices X K) ∈ S := by simpa using hi
      have h := hS hi' hx' (by simp)
      simpa [SimpleGraph.compl_adj, anchorTwin] using h
  let f : X ↪ X ⊕ K := Function.Embedding.inl
  have hn : (Sum.inr i : X ⊕ K) ∉ (outside S).map f := by simp [f]
  have hc : Gᶜ.IsClique ((insert (.inr i) ((outside S).map f) : Finset (X ⊕ K)) : Set (X ⊕ K)) := by
    simp only [Finset.coe_insert]
    apply (blue_outside_clique D G hS).insert
    intro v hv _
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact hcross x hx
  have h := clique_card_lt Gᶜ hfree hc
  rw [Finset.card_insert_of_notMem hn, Finset.card_map] at h
  exact h

/-- Every blue clique in the enlarged graph has at most `t` vertices. -/
theorem anchorTwin_blue_card_le {X K : Type} [DecidableEq X] [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {t : ℕ}
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    (hfree : Gᶜ.CliqueFree t) {S : Finset (Vertices X K)}
    (hS : (anchorTwin D G)ᶜ.IsClique S) : S.card ≤ t := by
  have ho := blue_outside_card_lt D G hfree hS
  have ha := blue_anchor_card D G hS
  have hp := card_parts S
  by_cases hblock : (selected S).Nonempty ∨ (twins S).Nonempty
  · have ho2 := blue_outside_card_lt_of_block D G hfree hS hblock
    by_cases hA : (anchors S).Nonempty
    · have hb := blue_block_card_of_anchor D G hsel hS hA
      omega
    · have hA0 : (anchors S).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hA)
      have hb := blue_block_card D G hsel hS
      omega
  · have hs0 : (selected S).card = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hblock (Or.inl h))
    have ht0 : (twins S).card = 0 := by
      apply Finset.card_eq_zero.mpr
      exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hblock (Or.inr h))
    omega

/-- Section 2.1: the anchor/twin graph is `(s,t+1)`-free. -/
theorem anchorTwin_cliqueFree {X K : Type} [DecidableEq X] [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) {s t : ℕ}
    (hsize : Fintype.card K < s)
    (hsel : ∀ i j : K, i ≠ j → G.Adj (.inr i) (.inr j))
    (hred : G.CliqueFree s) (hblue : Gᶜ.CliqueFree t) :
    (anchorTwin D G).CliqueFree s ∧ (anchorTwin D G)ᶜ.CliqueFree (t + 1) := by
  constructor
  · exact anchorTwin_red_free D G hsize hsel hred
  · intro S hS
    have h := anchorTwin_blue_card_le D G hsel hblue hS.isClique
    have hc := hS.card_eq
    omega


/-- Inclusion of the entire old graph into the constructed graph. -/
def oldEmbedding (X K : Type) : X ⊕ K ↪ Vertices X K where
  toFun
    | .inl x => .inl x
    | .inr i => .inr (.inl i)
  inj' := by rintro (x | i) (y | j) h <;> simp_all

/-- No edge between old vertices is recoloured. -/
theorem anchorTwin_preserves_old {X K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (X ⊕ K)) :
    (anchorTwin D G).comap (oldEmbedding X K) = G := by
  ext u v
  rcases u with (x | i) <;> rcases v with (y | j) <;> rfl

lemma compl_comap_equiv {V W : Type} (G : SimpleGraph V) (e : W ≃ V) :
    (G.comap e)ᶜ = Gᶜ.comap e := by
  ext u v
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj]
  rw [e.injective.ne_iff]

/-- Given a red clique indexed by any design, the explicit construction
adds two new vertices per selected old vertex while retaining the old graph. -/
theorem anchorTwin_exists_preserving {m s t : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (Fin m)) (C : Finset (Fin m))
    (hC : G.IsClique C) (hcard : C.card = Fintype.card K)
    (hsize : Fintype.card K < s)
    (hred : G.CliqueFree s) (hblue : Gᶜ.CliqueFree t) :
    ∃ (H : SimpleGraph (Fin (m + 2 * Fintype.card K)))
      (old : Fin m ↪ Fin (m + 2 * Fintype.card K)),
      H.CliqueFree s ∧ Hᶜ.CliqueFree (t + 1) ∧ H.comap old = G := by
  classical
  let X := {x : Fin m // x ∉ C}
  have hK : Fintype.card K = Fintype.card C := by
    rw [Fintype.card_coe, hcard]
  let eK : K ≃ C := Fintype.equivOfCardEq hK
  let e : X ⊕ K ≃ Fin m :=
    ((Equiv.sumCongr (Equiv.refl X) eK).trans (Equiv.sumComm X C)).trans
      (Equiv.sumCompl (fun x : Fin m => x ∈ C))
  let G' : SimpleGraph (X ⊕ K) := G.comap e
  have hr : G'.CliqueFree s :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained hred
  have hb : G'ᶜ.CliqueFree t := by
    change (G.comap e)ᶜ.CliqueFree t
    rw [compl_comap_equiv]
    exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding Gᶜ).isContained hblue
  have hsel : ∀ i j : K, i ≠ j → G'.Adj (.inr i) (.inr j) := by
    intro i j hij
    have hi : e (.inr i) ∈ C := by
      change (eK i).val ∈ C
      exact (eK i).property
    have hj : e (.inr j) ∈ C := by
      change (eK j).val ∈ C
      exact (eK j).property
    have hne : e (.inr i) ≠ e (.inr j) := by
      apply e.injective.ne
      simpa using hij
    exact hC hi hj hne
  obtain ⟨hR, hB⟩ := anchorTwin_cliqueFree D G' hsize hsel hr hb
  have hecard : Fintype.card X + Fintype.card K = m := by
    have h := Fintype.card_congr e
    simpa using h
  have hcardV : Fintype.card (Vertices X K) = m + 2 * Fintype.card K := by
    simp only [Vertices, Fintype.card_sum]
    omega
  let E : Vertices X K ≃ Fin (m + 2 * Fintype.card K) :=
    Fintype.equivFinOfCardEq hcardV
  let H := (anchorTwin D G').comap E.symm
  have hHred : H.CliqueFree s :=
    SimpleGraph.CliqueFree.comap
      (SimpleGraph.Embedding.comap E.symm.toEmbedding (anchorTwin D G')).isContained hR
  have hHblue : Hᶜ.CliqueFree (t + 1) := by
    change ((anchorTwin D G').comap E.symm)ᶜ.CliqueFree (t + 1)
    rw [compl_comap_equiv]
    exact SimpleGraph.CliqueFree.comap
      (SimpleGraph.Embedding.comap E.symm.toEmbedding (anchorTwin D G')ᶜ).isContained hB
  let old : Fin m ↪ Fin (m + 2 * Fintype.card K) :=
    e.symm.toEmbedding.trans ((oldEmbedding X K).trans E.toEmbedding)
  have hOld : H.comap old = G := by
    ext u v
    change (anchorTwin D G').Adj (E.symm (old u)) (E.symm (old v)) ↔ G.Adj u v
    have hu : E.symm (old u) = oldEmbedding X K (e.symm u) := by simp [old]
    have hv : E.symm (old v) = oldEmbedding X K (e.symm v) := by simp [old]
    rw [hu, hv]
    change ((anchorTwin D G').comap (oldEmbedding X K)).Adj (e.symm u) (e.symm v) ↔
      G.Adj u v
    rw [anchorTwin_preserves_old]
    change G.Adj (e (e.symm u)) (e (e.symm v)) ↔ G.Adj u v
    simp
  exact ⟨H, old, hHred, hHblue, hOld⟩

/-- The existential form of the labelled graph construction. -/
theorem anchorTwin_exists {m s t : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (D : Design K) (G : SimpleGraph (Fin m)) (C : Finset (Fin m))
    (hC : G.IsClique C) (hcard : C.card = Fintype.card K)
    (hsize : Fintype.card K < s)
    (hred : G.CliqueFree s) (hblue : Gᶜ.CliqueFree t) :
    ∃ H : SimpleGraph (Fin (m + 2 * Fintype.card K)),
      H.CliqueFree s ∧ Hᶜ.CliqueFree (t + 1) := by
  obtain ⟨H, _, hr, hb, _⟩ := anchorTwin_exists_preserving D G C hC hcard hsize hred hblue
  exact ⟨H, hr, hb⟩

/-- The concrete design adds `2s-2` vertices for every `s ≥ 5` and retains
all old edges and non-edges. -/
theorem offDiagonal_extension_preserving {m s t : ℕ} (hs : 5 ≤ s)
    (G : SimpleGraph (Fin m)) (C : Finset (Fin m))
    (hC : G.IsClique C) (hcard : C.card = s - 1)
    (hred : G.CliqueFree s) (hblue : Gᶜ.CliqueFree t) :
    ∃ (H : SimpleGraph (Fin (m + (2 * s - 2))))
      (old : Fin m ↪ Fin (m + (2 * s - 2))),
      H.CliqueFree s ∧ Hᶜ.CliqueFree (t + 1) ∧ H.comap old = G := by
  let k := s - 5
  have hk : Fintype.card (Index k) = s - 1 := by
    rw [index_card]
    dsimp [k]
    omega
  have hc : C.card = Fintype.card (Index k) := by omega
  have hsize : Fintype.card (Index k) < s := by omega
  obtain ⟨H, old, hr, hb, hpres⟩ :=
    anchorTwin_exists_preserving (design k) G C hC hc hsize hred hblue
  have heq : m + 2 * Fintype.card (Index k) = m + (2 * s - 2) := by omega
  rw [← heq]
  exact ⟨H, old, hr, hb, hpres⟩

/-- The existential form of the explicit `2s-2`-vertex extension. -/
theorem offDiagonal_extension {m s t : ℕ} (hs : 5 ≤ s)
    (G : SimpleGraph (Fin m)) (C : Finset (Fin m))
    (hC : G.IsClique C) (hcard : C.card = s - 1)
    (hred : G.CliqueFree s) (hblue : Gᶜ.CliqueFree t) :
    ∃ H : SimpleGraph (Fin (m + (2 * s - 2))),
      H.CliqueFree s ∧ Hᶜ.CliqueFree (t + 1) := by
  obtain ⟨H, _, hr, hb, _⟩ := offDiagonal_extension_preserving hs G C hC hcard hred hblue
  exact ⟨H, hr, hb⟩

/- ## Off-diagonal Ramsey numbers -/

/-- The classical graph Ramsey number, using the library's definition. -/
noncomputable abbrev R₂ (s t : ℕ) : ℕ := SimpleGraph.classicalRamsey s t

/-- Every red graph contains a red `s`-clique or a blue `t`-clique. -/
def OffGood (s t m : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin m), ¬G.CliqueFree s ∨ ¬Gᶜ.CliqueFree t

/-- The graph Ramsey number is the infimum of the clique formulation. -/
lemma offRamsey_eq_sInf_good (s t : ℕ) : R₂ s t = sInf {m | OffGood s t m} := by
  unfold R₂ SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, OffGood, ← SimpleGraph.not_cliqueFree_iff_top_isContained]

/-- On the diagonal this is exactly the subset-colouring Ramsey property. -/
lemma offGood_diagonal (n m : ℕ) : OffGood n n m ↔ Good n m := by
  classical
  constructor
  · intro h
    by_contra hbad
    obtain ⟨G, hr, hb⟩ := exists_critical_graph hbad
    rcases h G with hred | hblue
    · exact hred hr
    · exact hblue hb
  · intro h G
    by_contra hbad
    have hr : G.CliqueFree n := by simpa using (not_or.mp hbad).1
    have hb : Gᶜ.CliqueFree n := by simpa using (not_or.mp hbad).2
    exact not_good_of_cliqueFree G hr hb h

lemma offGood_nonempty (s t : ℕ) : {m | OffGood s t m}.Nonempty := by
  refine ⟨R (max s t), ?_⟩
  have h := (offGood_diagonal (max s t) (R (max s t))).mpr (good_at_ramsey (max s t))
  intro G
  rcases h G with hr | hb
  · left
    intro hfree
    exact hr (hfree.mono (le_max_left s t))
  · right
    intro hfree
    exact hb (hfree.mono (le_max_right s t))

lemma offGood_at_ramsey (s t : ℕ) : OffGood s t (R₂ s t) := by
  rw [offRamsey_eq_sInf_good]
  exact Nat.sInf_mem (offGood_nonempty s t)

lemma offRamsey_le_of_good {s t m : ℕ} (h : OffGood s t m) : R₂ s t ≤ m := by
  rw [offRamsey_eq_sInf_good]
  exact Nat.sInf_le h

lemma compl_comap_embedding {V W : Type} (G : SimpleGraph V) (e : W ↪ V) :
    (G.comap e)ᶜ = Gᶜ.comap e := by
  ext u v
  simp only [SimpleGraph.compl_adj, SimpleGraph.comap_adj]
  rw [e.injective.ne_iff]

/-- The off-diagonal Ramsey property is monotone in the number of vertices. -/
lemma offGood_mono_vertices {s t m M : ℕ} (hmM : m ≤ M) (h : OffGood s t m) :
    OffGood s t M := by
  classical
  intro G
  by_contra hbad
  have hr : G.CliqueFree s := by simpa using (not_or.mp hbad).1
  have hb : Gᶜ.CliqueFree t := by simpa using (not_or.mp hbad).2
  let e : Fin m ↪ Fin M := Fin.castLEEmb hmM
  have hr' : (G.comap e).CliqueFree s :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap e G).isContained hr
  have hb' : (G.comap e)ᶜ.CliqueFree t := by
    rw [compl_comap_embedding]
    exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap e Gᶜ).isContained hb
  rcases h (G.comap e) with hred | hblue
  · exact hred hr'
  · exact hblue hb'

lemma offGood_iff_ramsey_le (s t m : ℕ) : OffGood s t m ↔ R₂ s t ≤ m :=
  ⟨offRamsey_le_of_good, fun h => offGood_mono_vertices h (offGood_at_ramsey s t)⟩

lemma offGood_symm (s t m : ℕ) : OffGood s t m ↔ OffGood t s m := by
  constructor <;> intro h G
  · have hg := h Gᶜ
    simpa only [compl_compl, or_comm] using hg
  · have hg := h Gᶜ
    simpa only [compl_compl, or_comm] using hg

/-- Swapping colours interchanges the two Ramsey parameters. -/
theorem offRamsey_symm (s t : ℕ) : R₂ s t = R₂ t s := by
  rw [offRamsey_eq_sInf_good, offRamsey_eq_sInf_good]
  congr 1
  ext m
  exact offGood_symm s t m

/-- The graph definition used here agrees with the diagonal hypergraph
Ramsey number used in `Spec.lean`. -/
theorem offRamsey_diagonal (n : ℕ) : R₂ n n = R n := by
  rw [offRamsey_eq_sInf_good]
  change sInf {m | OffGood n n m} = sInf {m | Good n m}
  congr 1
  ext m
  exact offGood_diagonal n m

lemma offRamsey_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) : 0 < R₂ s t := by
  by_contra h
  have hz : R₂ s t = 0 := by omega
  have hg : OffGood s t 0 := by simpa [hz] using offGood_at_ramsey s t
  let G : SimpleGraph (Fin 0) := ⊥
  have hr : G.CliqueFree s := by
    apply SimpleGraph.cliqueFree_of_card_lt
    simp only [Fintype.card_fin]
    omega
  have hb : Gᶜ.CliqueFree t := by
    apply SimpleGraph.cliqueFree_of_card_lt
    simp only [Fintype.card_fin]
    omega
  rcases hg G with hr' | hb'
  · exact hr' hr
  · exact hb' hb

/-- A critical off-diagonal graph exists at one vertex below the Ramsey number. -/
lemma offCritical_graph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ G : SimpleGraph (Fin (R₂ s t - 1)), G.CliqueFree s ∧ Gᶜ.CliqueFree t := by
  classical
  have hpos := offRamsey_pos hs ht
  have hbad : ¬OffGood s t (R₂ s t - 1) := by
    intro h
    have hle := offRamsey_le_of_good h
    omega
  unfold OffGood at hbad
  push Not at hbad
  exact hbad


/- ## A top red clique in a critical graph -/

/-- Enumerate a finite graph after adjoining one vertex. -/
def oneVertexEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

/-- Add a vertex that copies the old red neighbourhood of `v`, but make
its edge to `v` red. -/
def redTwin {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph (V ⊕ Unit) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr _ => x = v ∨ G.Adj x v
    | .inr _, .inl x => x = v ∨ G.Adj v x
    | .inr u, .inr w => u ≠ w
  symm := ⟨by rintro (x | u) (y | w) h <;> simp_all [SimpleGraph.adj_comm, eq_comm]⟩
  loopless := ⟨by rintro (x | u) <;> simp⟩

/-- If `v` is in no old red `(s-1)`-clique, its red twin creates no new
red `s`-clique. -/
lemma redTwin_red_free {V : Type} {s : ℕ} (hs : 1 ≤ s) (G : SimpleGraph V) (v : V)
    (hfree : G.CliqueFree s)
    (havoid : ∀ C : Finset V, G.IsNClique (s - 1) C → v ∉ C) :
    (redTwin G v).CliqueFree s := by
  classical
  intro S hS
  have hc : G.IsClique S.toLeft := by
    intro x hx y hy hxy
    exact hS.isClique (by simpa using hx) (by simpa using hy) (by simpa using hxy)
  have hsum := Finset.card_toLeft_add_card_toRight (u := S)
  have hcard := hS.card_eq
  by_cases hnew : S.toRight.Nonempty
  · obtain ⟨u, hu⟩ := hnew
    have hu' : Sum.inr u ∈ S := by simpa using hu
    have hnle := unit_card_le_one S.toRight
    have hnpos := Finset.card_pos.mpr (show S.toRight.Nonempty from ⟨u, hu⟩)
    have hn : S.toRight.card = 1 := by omega
    by_cases hv : v ∈ S.toLeft
    · exact havoid S.toLeft ⟨hc, by omega⟩ hv
    · have hc' : G.IsClique ((insert v S.toLeft : Finset V) : Set V) := by
        simp only [Finset.coe_insert]
        apply hc.insert
        intro x hx _
        have hx' : Sum.inl x ∈ S := by simpa using hx
        have h := hS.isClique hu' hx' (by simp)
        change x = v ∨ G.Adj v x at h
        rcases h with heq | hadj
        · subst x
          exact (hv hx).elim
        · exact hadj
      apply hfree (insert v S.toLeft)
      refine ⟨hc', ?_⟩
      rw [Finset.card_insert_of_notMem hv]
      omega
  · have hn : S.toRight.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnew)
    apply hfree S.toLeft
    exact ⟨hc, by omega⟩

/-- A blue clique in the red-twin extension projects injectively to an old
blue clique, because the twin is red-adjacent to its original. -/
lemma redTwin_blue_free {V : Type} {t : ℕ} (G : SimpleGraph V) (v : V)
    (hfree : Gᶜ.CliqueFree t) : (redTwin G v)ᶜ.CliqueFree t := by
  classical
  intro S hS
  have hc : Gᶜ.IsClique S.toLeft := by
    intro x hx y hy hxy
    have h := hS.isClique (by simpa using hx) (by simpa using hy) (by simpa using hxy)
    simpa [SimpleGraph.compl_adj, redTwin, hxy] using h
  have hsum := Finset.card_toLeft_add_card_toRight (u := S)
  have hcard := hS.card_eq
  by_cases hnew : S.toRight.Nonempty
  · obtain ⟨u, hu⟩ := hnew
    have hu' : Sum.inr u ∈ S := by simpa using hu
    have hnle := unit_card_le_one S.toRight
    have hnpos := Finset.card_pos.mpr (show S.toRight.Nonempty from ⟨u, hu⟩)
    have hn : S.toRight.card = 1 := by omega
    have hv : v ∉ S.toLeft := by
      intro hv
      have hv' : Sum.inl v ∈ S := by simpa using hv
      have h := hS.isClique hu' hv' (by simp)
      simp [SimpleGraph.compl_adj, redTwin] at h
    have hc' : Gᶜ.IsClique ((insert v S.toLeft : Finset V) : Set V) := by
      simp only [Finset.coe_insert]
      apply hc.insert
      intro x hx hvx
      have hx' : Sum.inl x ∈ S := by simpa using hx
      have h := hS.isClique hu' hx' (by simp)
      have hnred : ¬G.Adj v x := by
        have hnot : ¬(x = v ∨ G.Adj v x) := (SimpleGraph.compl_adj _ _ _).mp h |>.2
        exact fun hadj => hnot (Or.inr hadj)
      exact (SimpleGraph.compl_adj G v x).mpr ⟨hvx, hnred⟩
    apply hfree (insert v S.toLeft)
    refine ⟨hc', ?_⟩
    rw [Finset.card_insert_of_notMem hv]
    omega
  · have hn : S.toRight.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnew)
    apply hfree S.toLeft
    exact ⟨hc, by omega⟩

/-- The reference's one-vertex twin step, enumerated by `Fin`. -/
lemma redTwin_fin_exists {m s t : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin m))
    (v : Fin m) (hr : G.CliqueFree s) (hb : Gᶜ.CliqueFree t)
    (havoid : ∀ C : Finset (Fin m), G.IsNClique (s - 1) C → v ∉ C) :
    ∃ H : SimpleGraph (Fin (m + 1)), H.CliqueFree s ∧ Hᶜ.CliqueFree t := by
  let E := (oneVertexEquiv m).symm
  let H := (redTwin G v).comap E
  have hHr : H.CliqueFree s :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap E.toEmbedding _).isContained
      (redTwin_red_free hs G v hr havoid)
  have hHb : Hᶜ.CliqueFree t := by
    change ((redTwin G v).comap E)ᶜ.CliqueFree t
    rw [compl_comap_equiv]
    exact SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap E.toEmbedding _).isContained
      (redTwin_blue_free G v hb)
  exact ⟨H, hHr, hHb⟩

/-- Every vertex of a critical `(s,t)` graph lies in a red `(s-1)`-clique.
A red twin of a vertex violating this would extend the graph, contradicting
criticality. -/
theorem offCritical_vertex_in_top_red {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (G : SimpleGraph (Fin (R₂ s t - 1))) (v : Fin (R₂ s t - 1))
    (hred : G.CliqueFree s) (hblue : Gᶜ.CliqueFree t) :
    ∃ C : Finset (Fin (R₂ s t - 1)), G.IsNClique (s - 1) C ∧ v ∈ C := by
  classical
  by_contra h
  push Not at h
  obtain ⟨H, hr, hb⟩ := redTwin_fin_exists hs G v hred hblue h
  have hpos := offRamsey_pos hs ht
  have heq : R₂ s t - 1 + 1 = R₂ s t := by omega
  have hg : OffGood s t (R₂ s t - 1 + 1) := by
    rw [heq]
    exact offGood_at_ramsey s t
  rcases hg H with hred | hblue
  · exact hred hr
  · exact hblue hb


lemma offRamsey_ge_two {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) : 2 ≤ R₂ s t := by
  by_contra h
  have hle : R₂ s t ≤ 1 := by omega
  have hg : OffGood s t 1 := (offGood_iff_ramsey_le s t 1).mpr hle
  let G : SimpleGraph (Fin 1) := ⊥
  have hr : G.CliqueFree s := by
    apply SimpleGraph.cliqueFree_of_card_lt
    simp only [Fintype.card_fin]
    omega
  have hb : Gᶜ.CliqueFree t := by
    apply SimpleGraph.cliqueFree_of_card_lt
    simp only [Fintype.card_fin]
    omega
  rcases hg G with hred | hblue
  · exact hred hr
  · exact hblue hb

/-- Existence of a top red clique, via the reference's vertexwise twin proof. -/
theorem offCritical_contains_top_red {s t : ℕ} (hs : 1 ≤ s) (ht : 2 ≤ t)
    (G : SimpleGraph (Fin (R₂ s t - 1))) (hred : G.CliqueFree s)
    (hblue : Gᶜ.CliqueFree t) :
    ∃ C : Finset (Fin (R₂ s t - 1)), G.IsNClique (s - 1) C := by
  by_cases hs1 : s = 1
  · subst s
    exact ⟨∅, by simp [SimpleGraph.isNClique_iff]⟩
  · have hs2 : 2 ≤ s := by omega
    have hR := offRamsey_ge_two hs2 ht
    let v : Fin (R₂ s t - 1) := ⟨0, by omega⟩
    obtain ⟨C, hC, _⟩ := offCritical_vertex_in_top_red hs (by omega) G v hred hblue
    exact ⟨C, hC⟩


/-- The off-diagonal additive increment of Section 2.2, for the library's
classical Ramsey numbers. -/
theorem offDiagonal_ramsey_additive (s t : ℕ) (hs : 5 ≤ s) (ht : 2 ≤ t) :
    R₂ s t + (2 * s - 2) ≤ R₂ s (t + 1) := by
  have hpos := offRamsey_pos (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  obtain ⟨G, hr, hb⟩ := offCritical_graph (by omega : 1 ≤ s) (by omega : 1 ≤ t)
  obtain ⟨C, hc⟩ := offCritical_contains_top_red (by omega : 1 ≤ s) ht G hr hb
  obtain ⟨H, hHr, hHb⟩ := offDiagonal_extension hs G C hc.isClique hc.card_eq hr hb
  have hbad : ¬OffGood s (t + 1) (R₂ s t - 1 + (2 * s - 2)) := by
    intro h
    rcases h H with hred | hblue
    · exact hred hHr
    · exact hblue hHb
  have hlt : R₂ s t - 1 + (2 * s - 2) < R₂ s (t + 1) := by
    by_contra h
    have hle : R₂ s (t + 1) ≤ R₂ s t - 1 + (2 * s - 2) := by omega
    exact hbad ((offGood_iff_ramsey_le s (t + 1) _).mpr hle)
  omega

/-- The diagonal additive bound requested here.  This is not a uniform
multiplicative gap. -/
theorem ramsey_strong_additive (n : ℕ) (hn : 5 ≤ n) :
    R n + (4 * n - 2) ≤ R (n + 1) := by
  have h1 := offDiagonal_ramsey_additive n n hn (by omega)
  have h2 := offDiagonal_ramsey_additive (n + 1) n (by omega) (by omega)
  rw [offRamsey_symm n (n + 1)] at h1
  rw [offRamsey_diagonal] at h1 h2
  omega

/-- The diagonal bound stated directly for the library's two-parameter
classical Ramsey number. -/
theorem classicalRamsey_diagonal_strong_additive (n : ℕ) (hn : 5 ≤ n) :
    SimpleGraph.classicalRamsey n n + (4 * n - 2) ≤
      SimpleGraph.classicalRamsey (n + 1) (n + 1) := by
  change R₂ n n + (4 * n - 2) ≤ R₂ (n + 1) (n + 1)
  rw [offRamsey_diagonal, offRamsey_diagonal]
  exact ramsey_strong_additive n hn

/-- The same theorem in the definition used by `Spec.lean`. -/
theorem hypergraphRamsey_two_strong_additive (n : ℕ) (hn : 5 ≤ n) :
    Combinatorics.hypergraphRamsey 2 n + (4 * n - 2) ≤
      Combinatorics.hypergraphRamsey 2 (n + 1) :=
  ramsey_strong_additive n hn

#print axioms base_budget_checked
#print axioms Design.next
#print axioms anchorTwin_cliqueFree
#print axioms anchorTwin_preserves_old
#print axioms anchorTwin_exists_preserving
#print axioms offDiagonal_extension_preserving
#print axioms offDiagonal_extension
#print axioms offRamsey_diagonal
#print axioms redTwin_red_free
#print axioms redTwin_blue_free
#print axioms offCritical_vertex_in_top_red
#print axioms offCritical_contains_top_red
#print axioms offDiagonal_ramsey_additive
#print axioms ramsey_strong_additive
#print axioms classicalRamsey_diagonal_strong_additive
#print axioms hypergraphRamsey_two_strong_additive

end Erdos812StrongAdditive
