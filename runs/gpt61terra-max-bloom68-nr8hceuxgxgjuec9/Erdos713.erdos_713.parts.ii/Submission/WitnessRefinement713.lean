import Submission.EightCoreReduction
import Submission.VertexCover713
import Submission.UpperLog713

/-!
# Constraints on large-core witnesses for Erdős 713(ii)

These are unconditional reductions of the independently stated rationality
question. They neither prove the rationality question nor exhibit a witness.
All graph containment statements in this file are ordinary, not induced.
-/

open SimpleGraph Filter Asymptotics Topology

namespace WitnessRefinement713

open scoped Classical in
/-- A finite minimum-degree-two graph is its own 2-core. -/
theorem univ_two_core_of_min_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hmin : ∀ v, 2 ≤ H.degree v) : LeafPeeling.IsTwoCore H Set.univ := by
  refine ⟨?_, fun T _ => Set.subset_univ T⟩
  intro v
  have hd : 2 ≤ Erdos713EightCore.classicalDegree H v.val := by
    simpa only [Erdos713EightCore.degree_eq_classicalDegree] using hmin v.val
  have he : Erdos713EightCore.classicalDegree H v.val =
      Erdos713EightCore.classicalDegree (H.induce Set.univ) v := by
    simpa only [Erdos713EightCore.degree_eq_classicalDegree,
      SimpleGraph.induceUnivIso_apply] using (SimpleGraph.induceUnivIso H).degree_eq v
  rw [he] at hd
  simpa only [Erdos713EightCore.degree_eq_classicalDegree] using hd

open scoped Classical in
/-- Cover rigidity directly on a minimum-degree-two graph, rather than on
    its definitionally different induced graph on `univ`. -/
theorem irrational_cover_rigidity {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v)
    (s : Set V) (hbip : H.IsBipartiteWith s sᶜ)
    (C : Set V) (hcover : H.IsVertexCover C)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    4 ≤ C.ncard ∧
      (C.ncard ≤ 4 → (C = s ∧ s.ncard = 4) ∨
        (C = sᶜ ∧ (sᶜ : Set V).ncard = 4)) ∧
      (5 ≤ s.ncard → 5 ≤ (sᶜ : Set V).ncard → 5 ≤ C.ncard) := by
  classical
  let s' : Set (Set.univ : Set V) := {v | v.val ∈ s}
  let C' : Set (Set.univ : Set V) := {v | v.val ∈ C}
  have hsbip : (H.induce Set.univ).IsBipartiteWith s' s'ᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w hvw
    exact hbip.mem_of_adj hvw
  have hc' : (H.induce Set.univ).IsVertexCover C' := by
    intro v w hvw
    exact hcover hvw
  have hs_card : s'.ncard = s.ncard := by
    simp [s', Set.ncard_subtype]
  have hsc_card : (s'ᶜ : Set (Set.univ : Set V)).ncard = (sᶜ : Set V).ncard := by
    change {v : (Set.univ : Set V) | v.val ∈ sᶜ}.ncard = (sᶜ : Set V).ncard
    rw [Set.ncard_subtype]
    simp
  have hc_card : C'.ncard = C.ncard := by
    simp [C', Set.ncard_subtype]
  have hlower := Erdos713VertexCover.irrational_core_vertex_cover_lower
    H Set.univ (univ_two_core_of_min_degree H hmin) s' hsbip C' hc' hc heq hirr
  constructor
  · simpa only [hc_card] using hlower.1
  constructor
  · intro hC
    have hC' : C'.ncard ≤ 4 := by simpa only [hc_card] using hC
    rcases Erdos713VertexCover.irrational_small_cover_is_full_side
        H Set.univ (univ_two_core_of_min_degree H hmin) s' hsbip C' hc' hC' hc heq hirr with
      ⟨hCs, hs⟩ | ⟨hCs, hs⟩
    · left
      refine ⟨?_, by simpa only [hs_card] using hs⟩
      ext v
      have hv := Set.ext_iff.mp hCs ⟨v, Set.mem_univ v⟩
      simpa [C', s'] using hv
    · right
      refine ⟨?_, by simpa only [hsc_card] using hs⟩
      ext v
      have hv := Set.ext_iff.mp hCs ⟨v, Set.mem_univ v⟩
      simpa [C', s'] using hv
  · intro hs hsc
    have hs' : 5 ≤ s'.ncard := by simpa only [hs_card] using hs
    have hsc' : 5 ≤ (s'ᶜ : Set (Set.univ : Set V)).ncard := by
      simpa only [hsc_card] using hsc
    simpa only [hc_card] using hlower.2 hs' hsc'

open scoped Classical in
/-- The number of vertices on a given side whose degree exceeds `k`. -/
noncomputable def highDegreeCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) (side : Set V) (k : ℕ) : ℕ :=
  Nat.card {v : side // k < H.degree v.val}

open scoped Classical in
/-- Restrictions that hold for every complete bipartition of an irrational
    sharp-power graph. The small exceptional-degree cases refer to ordinary
    (not necessarily induced) subgraph containment. -/
noncomputable def ExceptionalRestrictions {V : Type*} [Fintype V]
    (H : SimpleGraph V) (a : ℝ) : Prop :=
  ∀ s : Set V, H.IsBipartiteWith s sᶜ →
    (∀ k : ℕ, 1 ≤ k → highDegreeCount H sᶜ k ≤ k →
      a < 2 - 1 / (k : ℝ)) ∧
    (highDegreeCount H sᶜ 2 ≤ 2 → (cycleGraph 4).Free H) ∧
    (highDegreeCount H sᶜ 3 ≤ 3 →
      (completeBipartiteGraph (Fin 3) (Fin 3)).Free H)

open scoped Classical in
/-- An irrational sharp power satisfies all the exceptional-degree bounds;
    irrationality makes their rational upper endpoints strict. -/
theorem irrational_exceptional_restrictions {V : Type*} [Fintype V]
    (H : SimpleGraph V) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    ExceptionalRestrictions H a := by
  intro s hbip
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hhigh
    have hupper := Erdos713Exceptional.exceptional_exponent_le H s sᶜ k hk hbip
      (by simpa only [highDegreeCount] using hhigh) hc heq
    have hne : a ≠ 2 - 1 / (k : ℝ) := by
      intro h
      apply hirr
      refine ⟨(2 : ℚ) - 1 / (k : ℚ), ?_⟩
      push_cast
      exact h.symm
    exact lt_of_le_of_ne hupper hne
  · intro hhigh hc4
    exact hirr (Erdos713Exceptional.exceptional_two_C4_rationality H s sᶜ hbip
      (by simpa only [highDegreeCount] using hhigh) hc4 hc heq)
  · intro hhigh hK
    exact hirr (Erdos713Exceptional.exceptional_three_K33_rationality H s sᶜ hbip
      (by simpa only [highDegreeCount] using hhigh) hK hc heq)

open scoped Classical in
/-- Vertices belonging to a specified finite collection of connected components. -/
noncomputable def componentVertices {V : Type*} (G : SimpleGraph V)
    (s : Finset G.ConnectedComponent) : Set V :=
  {v | G.connectedComponentMk v ∈ s}

open scoped Classical in
/-- Adding one component gives a disjoint sum, up to graph isomorphism. -/
noncomputable def componentInsertIso {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (s : Finset G.ConnectedComponent) (hc : c ∉ s) :
    (c.toSimpleGraph ⊕g G.induce (componentVertices G s)) ≃g
      G.induce (componentVertices G (insert c s)) := by
  classical
  let f : c.supp ⊕ (componentVertices G s) → componentVertices G (insert c s) :=
    fun x => match x with
    | .inl v => ⟨v.val, Finset.mem_insert.mpr (Or.inl v.property)⟩
    | .inr v => ⟨v.val, Finset.mem_insert.mpr (Or.inr v.property)⟩
  have hf : Function.Injective f := by
    intro x y h
    have hv := congrArg Subtype.val h
    rcases x with x | x <;> rcases y with y | y <;> dsimp [f] at hv
    · exact congrArg Sum.inl (Subtype.ext hv)
    · have hs : G.connectedComponentMk y.val ∈ s := y.property
      rw [← hv, x.property] at hs
      exact (hc hs).elim
    · have hs : G.connectedComponentMk x.val ∈ s := x.property
      rw [hv, y.property] at hs
      exact (hc hs).elim
    · exact congrArg Sum.inr (Subtype.ext hv)
  have hsurj : Function.Surjective f := by
    intro v
    have hv : G.connectedComponentMk v.val ∈ insert c s := v.property
    rcases Finset.mem_insert.mp hv with hv | hv
    · exact ⟨Sum.inl ⟨v.val, hv⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨v.val, hv⟩, Subtype.ext rfl⟩
  let e := Equiv.ofBijective f ⟨hf, hsurj⟩
  refine ⟨e, ?_⟩
  intro x y
  rcases x with x | x <;> rcases y with y | y
  · rfl
  · have hn : ¬ G.Adj x.val y.val := by
      intro h
      have heq := ConnectedComponent.sound h.reachable
      have hs : G.connectedComponentMk y.val ∈ s := y.property
      rw [← heq, x.property] at hs
      exact hc hs
    have hel : (e (.inl x)).val = x.val := by
      change (f (.inl x)).val = x.val
      rfl
    have her : (e (.inr y)).val = y.val := by
      change (f (.inr y)).val = y.val
      rfl
    change G.Adj (e (.inl x)).val (e (.inr y)).val ↔ (false = true)
    rw [hel, her]
    simpa using hn
  · have hn : ¬ G.Adj x.val y.val := by
      intro h
      have heq := ConnectedComponent.sound h.reachable
      have hs : G.connectedComponentMk x.val ∈ s := x.property
      rw [heq, y.property] at hs
      exact hc hs
    have hel : (e (.inr x)).val = x.val := by
      change (f (.inr x)).val = x.val
      rfl
    have her : (e (.inl y)).val = y.val := by
      change (f (.inl y)).val = y.val
      rfl
    change G.Adj (e (.inr x)).val (e (.inl y)).val ↔ (false = true)
    rw [hel, her]
    simpa using hn
  · rfl

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- A nonempty finite union of components has upper log equal to the maximum
    of the upper logs of its components. -/
theorem upperLog_components_subset {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Finset G.ConnectedComponent) (hs : s.Nonempty) :
    UpperLog713.upperLog (fun n => extremalNumber n (G.induce (componentVertices G s))) =
      s.sup' hs (fun c => UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert c s hc ih =>
    by_cases hs' : s.Nonempty
    · have hgraph : (fun n => extremalNumber n (G.induce (componentVertices G (insert c s)))) =
          (fun n => extremalNumber n (c.toSimpleGraph ⊕g G.induce (componentVertices G s))) := by
        funext n
        exact (extremalNumber_congr_right (componentInsertIso G c s hc)).symm
      rw [hgraph, UpperLog713.disjoint_sum_upperLog, ih hs']
      exact (Finset.sup'_insert hs' (fun c : G.ConnectedComponent =>
        UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph))).symm
    · have hsempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
      subst s
      have hset : componentVertices G (insert c ∅) = c.supp := by
        ext v
        simp [componentVertices, ConnectedComponent.supp]
      rw [hset]
      simp only [Finset.insert_empty, Finset.sup'_singleton]
      rfl

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- For every nonempty finite graph, all component upper logs are bounded by
    the graph's upper log, and one component attains it. -/
theorem all_component_upperLog {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (∀ c : G.ConnectedComponent,
      UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph) ≤
        UpperLog713.upperLog (fun n => extremalNumber n G)) ∧
    ∃ c : G.ConnectedComponent,
      UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph) =
        UpperLog713.upperLog (fun n => extremalNumber n G) := by
  classical
  let u : Finset G.ConnectedComponent := Finset.univ
  have hu : u.Nonempty := Finset.univ_nonempty
  have hset : componentVertices G u = Set.univ := by
    ext v
    simp [componentVertices, u]
  have hgraph (n : ℕ) : extremalNumber n (G.induce (componentVertices G u)) =
      extremalNumber n G := by
    rw [hset]
    exact extremalNumber_congr_right (SimpleGraph.induceUnivIso G)
  have hmax := upperLog_components_subset G u hu
  simp only [hgraph] at hmax
  constructor
  · intro c
    calc
      UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph) ≤
          u.sup' hu (fun c => UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph)) :=
        Finset.le_sup' (s := u) (b := c)
          (fun cc : G.ConnectedComponent => UpperLog713.upperLog
            (fun n => extremalNumber n cc.toSimpleGraph)) (Finset.mem_univ c)
      _ = UpperLog713.upperLog (fun n => extremalNumber n G) := hmax.symm
  · obtain ⟨c, _, h⟩ := Finset.exists_mem_eq_sup' hu
      (fun c => UpperLog713.upperLog (fun n => extremalNumber n c.toSimpleGraph))
    exact ⟨c, h.symm.trans hmax.symm⟩


open scoped Classical in
/-- Restricting to a connected component does not change a vertex's degree. -/
theorem component_degree_eq {V : Type*} [Fintype V] (H : SimpleGraph V)
    (D : H.ConnectedComponent) (v : D) : D.toSimpleGraph.degree v = H.degree v.val := by
  have hN : H.neighborSet v.val ⊆ D.supp := by
    intro w hw
    exact D.mem_supp_of_adj_mem_supp v.property hw
  have he := SimpleGraph.degree_induce_of_neighborSet_subset (G := H) (v := v) hN
  convert he using 1
  apply Erdos713EightCore.degree_independent

open scoped Classical in
/-- A superlinear sharp power bounds every connected component's upper log,
    and some connected component attains it. No component sharp law is claimed. -/
theorem sharp_power_components {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    (∀ D : H.ConnectedComponent,
      UpperLog713.upperLog (fun n => extremalNumber n D.toSimpleGraph) ≤ a) ∧
    ∃ D : H.ConnectedComponent,
      UpperLog713.upperLog (fun n => extremalNumber n D.toSimpleGraph) = a := by
  have hu := UpperLog713.upperLog_of_sharp_power
    (fun n => extremalNumber n H) ha hc heq
  simpa only [hu] using all_component_upperLog H

open scoped Classical in
/-- The cover requirements are simultaneous, for every cover and every
    complete bipartition; a four-vertex cover is forced to be a whole side. -/
noncomputable def CoverRestrictions {V : Type*} [Fintype V]
    (H : SimpleGraph V) : Prop :=
  (∀ C : Set V, H.IsVertexCover C → 4 ≤ C.ncard) ∧
  ∀ s : Set V, H.IsBipartiteWith s sᶜ → ∀ C : Set V, H.IsVertexCover C →
    (C.ncard ≤ 4 → (C = s ∧ s.ncard = 4) ∨
      (C = sᶜ ∧ (sᶜ : Set V).ncard = 4)) ∧
    (5 ≤ s.ncard → 5 ≤ (sᶜ : Set V).ncard → 5 ≤ C.ncard)

/-- An arbitrary bipartition can be completed by assigning unassigned
    vertices to the complement of its first part. -/
theorem complete_bipartition {V : Type*} {H : SimpleGraph V} {s t : Set V}
    (hbip : H.IsBipartiteWith s t) : H.IsBipartiteWith s sᶜ := by
  refine ⟨disjoint_compl_right, ?_⟩
  intro x y hxy
  rcases hbip.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨hx, Set.disjoint_right.mp hbip.disjoint hy⟩
  · exact Or.inr ⟨Set.disjoint_right.mp hbip.disjoint hx, hy⟩

open scoped Classical in
/-- Every irrational sharp-power minimum-degree-two bipartite graph satisfies
    the universal cover restrictions. -/
theorem irrational_cover_restrictions {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hbip : H.IsBipartite) (hmin : ∀ v, 2 ≤ H.degree v)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    CoverRestrictions H := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hs := complete_bipartition hst
  constructor
  · intro C hC
    exact (irrational_cover_rigidity H hmin s hs C hC hc heq hirr).1
  · intro s hs C hC
    exact (irrational_cover_rigidity H hmin s hs C hC hc heq hirr).2

/-- Ordinary containment of each displayed small graph imposes a strict
    rational lower endpoint on the exponent. -/
def PatternRestrictions {V : Type*} (H : SimpleGraph V) (a : ℝ) : Prop :=
  (cycleGraph 4 ⊑ H → (3 / 2 : ℝ) < a) ∧
  (cycleGraph 6 ⊑ H → (4 / 3 : ℝ) < a) ∧
  (completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H → (5 / 3 : ℝ) < a)

/-- Irrationality makes the known small-graph lower bounds strict. -/
theorem irrational_pattern_restrictions {V : Type*} (H : SimpleGraph V)
    {a c : ℝ} (heq : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    PatternRestrictions H a := by
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    have hle := Erdos713TropicalSpecialCases.exponent_ge_three_halves_of_contains_cycle4 H h4 heq
    have hne : (3 / 2 : ℝ) ≠ a := by
      intro h
      apply hirr
      exact ⟨3 / 2, by norm_num at h ⊢; exact h⟩
    exact lt_of_le_of_ne hle hne
  · intro h6
    have hle := Erdos713EightCore.exponent_ge_four_thirds_of_contains_C6 H h6 heq
    have hne : (4 / 3 : ℝ) ≠ a := by
      intro h
      apply hirr
      exact ⟨4 / 3, by norm_num at h ⊢; exact h⟩
    exact lt_of_le_of_ne hle hne
  · intro hK
    have hle := Erdos713EightCore.exponent_ge_five_thirds_of_contains_K33 H hK heq
    have hne : (5 / 3 : ℝ) ≠ a := by
      intro h
      apply hirr
      exact ⟨5 / 3, by norm_num at h ⊢; exact h⟩
    exact lt_of_le_of_ne hle hne

/-- A two-sided power order determines upper log, even when the exponent is one. -/
theorem upperLog_of_theta_power (f : ℕ → ℕ) (b : ℝ) (hb : 1 ≤ b)
    (htheta : IsTheta atTop (fun n => (f n : ℝ)) (fun n => (n : ℝ) ^ b)) :
    UpperLog713.upperLog f = b := by
  obtain ⟨U, hU, hu⟩ := htheta.1.exists_pos
  obtain ⟨L, hL, hl⟩ := htheta.2.exists_pos
  apply (UpperLog713.profile_tendsto_of_power_bounds f b L⁻¹ (U + 1)
    (by positivity) (by positivity) ?_).limsup_eq
  filter_upwards [hu.bound, hl.bound, eventually_ge_atTop 1] with n hu hl hn
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ (n : ℝ) ^ b := Real.rpow_nonneg (by linarith) _
  have hnu : (n : ℝ) ≤ (n : ℝ) ^ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hb
  have hu' : (f n : ℝ) ≤ U * (n : ℝ) ^ b := by
    simpa only [IsBigOWith_def, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hp] using hu
  have hl' : (n : ℝ) ^ b ≤ L * (f n : ℝ) := by
    simpa only [IsBigOWith_def, Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hp] using hl
  constructor
  · have : L⁻¹ * (n : ℝ) ^ b ≤ (f n : ℝ) := by
      rw [inv_mul_eq_div, div_le_iff₀ hL]
      simpa only [mul_comm] using hl'
    linarith
  · nlinarith

open scoped Classical in
/-- For a nonempty minimum-degree-two graph with a small bipartition side,
    the established two-sided growth bounds force rational upper log. -/
theorem small_side_upperLog_rational {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v) {s t : Set V}
    (hbip : H.IsBipartiteWith s t) (hsmall : s.ncard ≤ 3 ∨ t.ncard ≤ 3) :
    UpperLog713.upperLog (fun n => extremalNumber n H) ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical
  by_cases hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H
  · have htheta := Erdos713ThreeSideMain.three_side_contains_K33_isTheta H hbip hsmall hK
    have hlog := upperLog_of_theta_power (fun n => extremalNumber n H) (5 / 3) (by norm_num) htheta
    exact ⟨5 / 3, by norm_num; exact hlog.symm⟩
  by_cases h4 : cycleGraph 4 ⊑ H
  · have htheta := Erdos713ThreeSideMain.three_side_K33_free_contains_C4_isTheta H hbip hsmall hK h4
    have hlog := upperLog_of_theta_power (fun n => extremalNumber n H) (3 / 2) (by norm_num) htheta
    exact ⟨3 / 2, by norm_num; exact hlog.symm⟩
  have hdeg : ∀ v, 2 ≤ (H.neighborSet v).ncard := by
    intro v
    simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hmin v
  have hcard := Erdos713ThreeSideStructure.card_le_six_of_C4_free_min_degree_two
    H hbip hsmall h4 hdeg
  have hforest : ¬ H.IsAcyclic := by
    intro hh
    obtain ⟨v, hv⟩ := Erdos713Forest.forest_exists_degree_le_one H hh
    have hv1 : (H.neighborSet v).ncard ≤ 1 := by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using hv
    have hv2 := hdeg v
    omega
  have h6 := Erdos713SixVertex.contains_C6_of_C4_free_nonforest H hbip.isBipartite hcard h4 hforest
  obtain ⟨e⟩ := Erdos713SixVertex.cycle6_iso_of_C4_free H hbip.isBipartite hcard h4 h6
  have htheta : IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
    simpa only [SimpleGraph.extremalNumber_congr_right e] using
      Erdos713SixVertexTheta.cycle6_isTheta
  have hlog := upperLog_of_theta_power (fun n => extremalNumber n H) (4 / 3) (by norm_num) htheta
  exact ⟨4 / 3, by norm_num; exact hlog.symm⟩

open scoped Classical in
theorem irrational_upperLog_sides_large {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v) {a : ℝ}
    (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) :
    ∀ s t : Set V, H.IsBipartiteWith s t → 4 ≤ s.ncard ∧ 4 ≤ t.ncard := by
  intro s t hbip
  have hno : ¬(s.ncard ≤ 3 ∨ t.ncard ≤ 3) := by
    intro hsmall
    have hr := small_side_upperLog_rational H hmin hbip hsmall
    rw [hlog] at hr
    exact hirr hr
  constructor <;> omega


open scoped Classical in
/-- No sharp power is assumed: a 2+2 cover forces a rational upper log. -/
theorem two_by_two_upperLog_rational {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v)
    (s : Set V) (hbip : H.IsBipartiteWith s sᶜ)
    (A B : Set V) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : H.IsVertexCover (A ∪ B)) (hAs : A.ncard ≤ 2) (hBs : B.ncard ≤ 2) :
    UpperLog713.upperLog (fun n => extremalNumber n H) ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical
  let s' : Set (Set.univ : Set V) := {v | v.val ∈ s}
  let A' : Set (Set.univ : Set V) := {v | v.val ∈ A}
  let B' : Set (Set.univ : Set V) := {v | v.val ∈ B}
  have hbip' : (H.induce Set.univ).IsBipartiteWith s' s'ᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w hvw
    exact hbip.mem_of_adj hvw
  have hA' : A' ⊆ s' := by intro v hv; exact hA hv
  have hB' : B' ⊆ s'ᶜ := by intro v hv; exact hB hv
  have hcover' : (H.induce Set.univ).IsVertexCover (A' ∪ B') := by
    intro v w hvw
    exact hcover hvw
  have hAc : A'.ncard = A.ncard := by
    rw [show A' = {v : (Set.univ : Set V) | v.val ∈ A} from rfl, Set.ncard_subtype]
    simp
  have hBc : B'.ncard = B.ncard := by
    rw [show B' = {v : (Set.univ : Set V) | v.val ∈ B} from rfl, Set.ncard_subtype]
    simp
  have hedge : 2 ≤ H.edgeFinset.card := by
    let v : V := Classical.choice inferInstance
    exact (hmin v).trans (H.degree_le_card_edgeFinset v)
  have hc := Erdos713VertexCover.two_by_two_core_isTheta_cases H Set.univ
    (univ_two_core_of_min_degree H hmin) s' hbip' A' B' hA' hB' hcover'
    (by simpa only [hAc] using hAs) (by simpa only [hBc] using hBs) hedge
  rcases hc with h1 | h43 | h32
  · have h1' : IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
      simpa only [Real.rpow_one] using h1
    have hlog := upperLog_of_theta_power (fun n => extremalNumber n H) 1 (by norm_num) h1'
    exact ⟨1, by simpa using hlog.symm⟩
  · have hlog := upperLog_of_theta_power (fun n => extremalNumber n H)
      (4 / 3) (by norm_num) h43
    exact ⟨4 / 3, by norm_num; exact hlog.symm⟩
  · have hlog := upperLog_of_theta_power (fun n => extremalNumber n H)
      (3 / 2) (by norm_num) h32
    exact ⟨3 / 2, by norm_num; exact hlog.symm⟩

open scoped Classical in
/-- Even without a sharp equivalent, a split four-cover is a full side
    if the upper log is irrational. -/
theorem upperLog_irrational_four_cover_split {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v)
    (s : Set V) (hbip : H.IsBipartiteWith s sᶜ)
    (A B : Set V) (hA : A ⊆ s) (hB : B ⊆ sᶜ)
    (hcover : H.IsVertexCover (A ∪ B)) (hsum : A.ncard + B.ncard ≤ 4)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) :
    (A = s ∧ B = ∅ ∧ s.ncard = 4) ∨
      (B = sᶜ ∧ A = ∅ ∧ (sᶜ : Set V).ncard = 4) := by
  classical
  have hlarge := irrational_upperLog_sides_large H hmin hlog hirr s sᶜ hbip
  by_cases hAsmall : A.ncard ≤ 2
  · by_cases hBsmall : B.ncard ≤ 2
    · have hr := two_by_two_upperLog_rational H hmin s hbip A B hA hB hcover
        hAsmall hBsmall
      rw [hlog] at hr
      exact (hirr hr).elim
    · have hAone : A.ncard ≤ 1 := by omega
      have hcover' : H.IsVertexCover (B ∪ A) := by
        simpa only [Set.union_comm] using hcover
      have hsub : sᶜ ⊆ B := Erdos713VertexCover.left_subset_cover_of_opposite_cover_le_one
        H hbip.symm hB hA hcover' hAone hmin
      have hBsub := Set.ncard_le_ncard hsub
      have hBeq : B = sᶜ := Set.Subset.antisymm hB hsub
      have hA0 : A.ncard = 0 := by omega
      have hAempty : A = ∅ := (Set.ncard_eq_zero (Set.toFinite A)).mp hA0
      have hB4 : (sᶜ : Set V).ncard = 4 := by omega
      exact Or.inr ⟨hBeq, hAempty, hB4⟩
  · have hBone : B.ncard ≤ 1 := by omega
    have hsub : s ⊆ A := Erdos713VertexCover.left_subset_cover_of_opposite_cover_le_one
      H hbip hA hB hcover hBone hmin
    have hAsub := Set.ncard_le_ncard hsub
    have hAeq : A = s := Set.Subset.antisymm hA hsub
    have hB0 : B.ncard = 0 := by omega
    have hBempty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hB0
    have hA4 : s.ncard = 4 := by omega
    exact Or.inl ⟨hAeq, hBempty, hA4⟩

open scoped Classical in
theorem upperLog_irrational_small_cover {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v)
    (s : Set V) (hbip : H.IsBipartiteWith s sᶜ)
    (C : Set V) (hcover : H.IsVertexCover C) (hC : C.ncard ≤ 4)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) :
    (C = s ∧ s.ncard = 4) ∨ (C = sᶜ ∧ (sᶜ : Set V).ncard = 4) := by
  classical
  let A : Set V := C ∩ s
  let B : Set V := C \ s
  have hsplit : A ∪ B = C := by
    simpa only [A, B] using Set.inter_union_sdiff C s
  have hA : A ⊆ s := Set.inter_subset_right
  have hB : B ⊆ sᶜ := by intro v hv; exact hv.2
  have hcover' : H.IsVertexCover (A ∪ B) := by rwa [hsplit]
  have hsum : A.ncard + B.ncard ≤ 4 := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard C s
    change A.ncard + B.ncard = C.ncard at h
    omega
  rcases upperLog_irrational_four_cover_split H hmin s hbip A B hA hB
      hcover' hsum hlog hirr with ⟨hAeq, hBeq, hs⟩ | ⟨hBeq, hAeq, hs⟩
  · left
    refine ⟨?_, hs⟩
    calc
      C = A ∪ B := hsplit.symm
      _ = s := by rw [hAeq, hBeq]; simp
  · right
    refine ⟨?_, hs⟩
    calc
      C = A ∪ B := hsplit.symm
      _ = sᶜ := by rw [hAeq, hBeq]; simp

open scoped Classical in
/-- Irrational upper-log analog of cover restrictions, without a sharp law. -/
theorem upperLog_irrational_cover_rigidity {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hmin : ∀ v, 2 ≤ H.degree v)
    (s : Set V) (hbip : H.IsBipartiteWith s sᶜ)
    (C : Set V) (hcover : H.IsVertexCover C)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) :
    4 ≤ C.ncard ∧
      (C.ncard ≤ 4 → (C = s ∧ s.ncard = 4) ∨
        (C = sᶜ ∧ (sᶜ : Set V).ncard = 4)) ∧
      (5 ≤ s.ncard → 5 ≤ (sᶜ : Set V).ncard → 5 ≤ C.ncard) := by
  have hsmall := upperLog_irrational_small_cover H hmin s hbip C hcover
  constructor
  · by_contra hlt
    have hC : C.ncard ≤ 4 := by omega
    rcases hsmall hC hlog hirr with ⟨hCeq, hs⟩ | ⟨hCeq, hs⟩
    · rw [hCeq] at hlt; omega
    · rw [hCeq] at hlt; omega
  · constructor
    · exact fun hC => hsmall hC hlog hirr
    · intro hleft hright
      by_contra hlt
      have hC : C.ncard ≤ 4 := by omega
      rcases hsmall hC hlog hirr with ⟨_, hs⟩ | ⟨_, hs⟩ <;> omega



/-- A polynomial upper bound controls upper log, without a sharp law. -/
theorem upperLog_le_of_bigO (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n ^ 2)
    (b : ℝ) (hb : 1 ≤ b)
    (hbig : IsBigO atTop (fun n => (f n : ℝ)) (fun n => (n : ℝ) ^ b)) :
    UpperLog713.upperLog f ≤ b := by
  obtain ⟨U, hU, hu⟩ := hbig.exists_pos
  have hlogt : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ => Real.log (U + 1) / Real.log (n : ℝ))
      atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds hlogt
  apply le_of_forall_pos_le_add
  intro ε hε
  unfold UpperLog713.upperLog
  apply limsup_le_of_le (UpperLog713.profile_cobounded f hf)
  filter_upwards [hu.bound, herr.eventually_lt_const hε, eventually_ge_atTop 2]
    with n hu hnerr hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hp : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hnpos b
  have hnu : (n : ℝ) ≤ (n : ℝ) ^ b := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (n : ℝ) by linarith) hb
  have hu' : (f n : ℝ) ≤ U * (n : ℝ) ^ b := by
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_pos hp] using hu
  have hscale : (f n : ℝ) + (n : ℝ) ≤ (U + 1) * (n : ℝ) ^ b := by nlinarith
  have hlog := Real.log_le_log (show 0 < (f n : ℝ) + (n : ℝ) by positivity) hscale
  rw [Real.log_mul (by positivity : U + 1 ≠ 0) (ne_of_gt hp), Real.log_rpow hnpos] at hlog
  rw [div_lt_iff₀ hlogpos] at hnerr
  unfold UpperLog713.profile
  rw [div_le_iff₀ hlogpos]
  nlinarith

/-- Upper log is monotone for pointwise ordered, quadratically bounded sequences. -/
theorem upperLog_mono (f g : ℕ → ℕ) (hf : ∀ n, f n ≤ n ^ 2)
    (hg : ∀ n, g n ≤ n ^ 2) (hfg : ∀ n, f n ≤ g n) :
    UpperLog713.upperLog f ≤ UpperLog713.upperLog g := by
  unfold UpperLog713.upperLog
  apply limsup_le_limsup _ (UpperLog713.profile_cobounded f hf) (UpperLog713.profile_bounded g hg)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogpos : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by linarith)).le
  unfold UpperLog713.profile
  apply div_le_div_of_nonneg_right _ hlogpos
  apply Real.log_le_log (by positivity)
  have hreal : (f n : ℝ) ≤ (g n : ℝ) := by exact_mod_cast hfg n
  linarith

/-- Graph containment makes upper log monotone. -/
theorem upperLog_of_contained {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    (hsub : F ⊑ H) :
    UpperLog713.upperLog (fun n => extremalNumber n F) ≤
      UpperLog713.upperLog (fun n => extremalNumber n H) := by
  exact upperLog_mono _ _ (UpperLog713.extremal_le_square F)
    (UpperLog713.extremal_le_square H) (fun _ => hsub.extremalNumber_le)

open scoped Classical in
/-- All exceptional restrictions hold if only the upper log is irrational. -/
theorem upperLog_irrational_exceptional_restrictions {V : Type*} [Fintype V]
    (H : SimpleGraph V) {a : ℝ}
    (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) : ExceptionalRestrictions H a := by
  intro s hbip
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hhigh
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hkR
    have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one₀ hkpos).2 hkR
    have hb : 1 ≤ (2 : ℝ) - 1 / (k : ℝ) := by linarith
    have hbig := Erdos713Exceptional.extremal_bipartition_isBigO H s sᶜ k hk hbip
      (by simpa only [highDegreeCount] using hhigh)
    have hupper := upperLog_le_of_bigO (fun n => extremalNumber n H)
      (UpperLog713.extremal_le_square H) _ hb hbig
    rw [hlog] at hupper
    have hne : a ≠ 2 - 1 / (k : ℝ) := by
      intro hh
      apply hirr
      refine ⟨(2 : ℚ) - 1 / (k : ℚ), ?_⟩
      push_cast
      exact hh.symm
    exact lt_of_le_of_ne hupper hne
  · intro hhigh h4
    have ht := Erdos713Exceptional.exceptional_two_C4_isTheta H s sᶜ hbip
      (by simpa only [highDegreeCount] using hhigh) h4
    have he := upperLog_of_theta_power (fun n => extremalNumber n H) (3 / 2) (by norm_num) ht
    rw [hlog] at he
    apply hirr
    exact ⟨3 / 2, by norm_num; exact he.symm⟩
  · intro hhigh hK
    have ht := Erdos713Exceptional.exceptional_three_K33_isTheta H s sᶜ hbip
      (by simpa only [highDegreeCount] using hhigh) hK
    have he := upperLog_of_theta_power (fun n => extremalNumber n H) (5 / 3) (by norm_num) ht
    rw [hlog] at he
    apply hirr
    exact ⟨5 / 3, by norm_num; exact he.symm⟩

/-- Small-graph containment also bounds an irrational upper log strictly. -/
theorem upperLog_irrational_pattern_restrictions {V : Type*} (H : SimpleGraph V)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) : PatternRestrictions H a := by
  have hc4theta := Erdos713Exceptional.contains_C4_isTheta_of_upper (cycleGraph 4)
    (SimpleGraph.IsContained.refl _) Erdos713C4Upper.extremal_cycle4_isBigO
  have hc4log := upperLog_of_theta_power (fun n => extremalNumber n (cycleGraph 4))
    (3 / 2) (by norm_num) hc4theta
  have hc6log := upperLog_of_theta_power (fun n => extremalNumber n (cycleGraph 6))
    (4 / 3) (by norm_num) Erdos713SixVertexTheta.cycle6_isTheta
  have hKlog := upperLog_of_theta_power
    (fun n => extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)))
    (5 / 3) (by norm_num) Erdos713SixVertexTheta.K33_isTheta
  refine ⟨?_, ?_, ?_⟩
  · intro h4
    have hl := upperLog_of_contained h4
    rw [hc4log, hlog] at hl
    have hne : (3 / 2 : ℝ) ≠ a := by
      intro hh
      exact hirr ⟨3 / 2, by norm_num at hh ⊢; exact hh⟩
    exact lt_of_le_of_ne hl hne
  · intro h6
    have hl := upperLog_of_contained h6
    rw [hc6log, hlog] at hl
    have hne : (4 / 3 : ℝ) ≠ a := by
      intro hh
      exact hirr ⟨4 / 3, by norm_num at hh ⊢; exact hh⟩
    exact lt_of_le_of_ne hl hne
  · intro hK
    have hl := upperLog_of_contained hK
    rw [hKlog, hlog] at hl
    have hne : (5 / 3 : ℝ) ≠ a := by
      intro hh
      exact hirr ⟨5 / 3, by norm_num at hh ⊢; exact hh⟩
    exact lt_of_le_of_ne hl hne



/-- The profile's linear padding guarantees upper log at least one. -/
theorem one_le_upperLog (f : ℕ → ℕ) (hf : ∀ n, f n ≤ n ^ 2) :
    1 ≤ UpperLog713.upperLog f := by
  unfold UpperLog713.upperLog
  apply le_limsup_of_frequently_le _ (UpperLog713.profile_bounded f hf)
  exact ((UpperLog713.profile_eventually_bounds f hf).mono (fun _ h => h.1)).frequently

/-- A rational-power big-O bound gives a strict bound on an irrational upper log. -/
theorem irrational_upperLog_lt_of_bigO {V : Type*} (H : SimpleGraph V)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) (b : ℚ) (hb : (1 : ℝ) ≤ (b : ℝ))
    (hbig : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (b : ℝ))) : a < (b : ℝ) := by
  have hle := upperLog_le_of_bigO (fun n => extremalNumber n H)
    (UpperLog713.extremal_le_square H) (b : ℝ) hb hbig
  rw [hlog] at hle
  apply lt_of_le_of_ne hle
  intro hh
  exact hirr ⟨b, hh.symm⟩

/-- Upper log is invariant under graph isomorphism. -/
theorem upperLog_eq_of_iso {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) :
    UpperLog713.upperLog (fun n => extremalNumber n A) =
      UpperLog713.upperLog (fun n => extremalNumber n B) := by
  congr 1
  funext n
  exact SimpleGraph.extremalNumber_congr_right e

open scoped Classical in
/-- On at most eight vertices, an irrational upper log already forces one of
    the six literal graphs, even without any sharp asymptotic for the graph. -/
theorem irrational_upperLog_le_eight_is_six {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hbip : H.IsBipartite) (hmin : ∀ v, 2 ≤ H.degree v)
    (hcard : Fintype.card V ≤ 8) {a : ℝ}
    (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) : Fintype.card V = 8 ∧
      ∃ i : Fin 6, Nonempty (Erdos713EightCore.sixIndexed i ≃g H) := by
  classical
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hcomp := complete_bipartition hst
  have hsides := irrational_upperLog_sides_large H hmin hlog hirr s sᶜ hcomp
  have hsum := Set.ncard_add_ncard_compl s
  rw [Nat.card_eq_fintype_card] at hsum
  have hs4 : s.ncard = 4 := by omega
  have ht4 : (sᶜ : Set V).ncard = 4 := by omega
  have h8 : Fintype.card V = 8 := by omega
  refine ⟨h8, ?_⟩
  rcases Erdos713EightCore.balanced_growth_or_six H s hcomp hs4 ht4 hmin with hsettled | hsix
  · rcases hsettled with (h32 | h53) | h43
    · have hh := upperLog_of_theta_power (fun n => extremalNumber n H) (3 / 2) (by norm_num) h32
      rw [hlog] at hh
      exact (hirr ⟨3 / 2, by norm_num; exact hh.symm⟩).elim
    · have hh := upperLog_of_theta_power (fun n => extremalNumber n H) (5 / 3) (by norm_num) h53
      rw [hlog] at hh
      exact (hirr ⟨5 / 3, by norm_num; exact hh.symm⟩).elim
    · have hh := upperLog_of_theta_power (fun n => extremalNumber n H) (4 / 3) (by norm_num) h43
      rw [hlog] at hh
      exact (hirr ⟨4 / 3, by norm_num; exact hh.symm⟩).elim
  · exact (Erdos713EightCore.sixException_iff_indexed H).mp hsix


set_option maxHeartbeats 2000000 in
/-- The existing six open intervals also follow from irrational upper log,
    without assuming a sharp coefficient for the graph. -/
theorem irrational_upperLog_six_intervals {V : Type*} (H : SimpleGraph V)
    (hsix : Erdos713EightCore.SixException H) {a : ℝ}
    (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) : Erdos713EightCore.SixIntervalException H a := by
  have aux (M : SimpleGraph (Fin 4 ⊕ Fin 4)) (e : M ≃g H)
      (h4 : cycleGraph 4 ⊑ M)
      (hu : IsBigO atTop (fun n : ℕ => (extremalNumber n M : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ))) : (3 / 2 : ℝ) < a ∧ a < 5 / 3 := by
    have hM := (upperLog_eq_of_iso e).trans hlog
    have hlow := (upperLog_irrational_pattern_restrictions M hM hirr).1 h4
    have hh := irrational_upperLog_lt_of_bigO M hM hirr (5 / 3 : ℚ) (by norm_num)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hu)
    exact ⟨hlow, by simpa only [Rat.cast_div, Rat.cast_ofNat] using hh⟩
  rcases hsix with h8 | hmid | hK
  · obtain ⟨e⟩ := h8
    have hM := (upperLog_eq_of_iso e).trans hlog
    have hlo := one_le_upperLog (fun n => extremalNumber n Erdos713EightCore.C8)
      (UpperLog713.extremal_le_square Erdos713EightCore.C8)
    rw [hM] at hlo
    have hlo' : 1 < a := lt_of_le_of_ne hlo (by
      intro hh
      exact hirr ⟨1, by simpa using hh⟩)
    have hhi := irrational_upperLog_lt_of_bigO Erdos713EightCore.C8 hM hirr
      (3 / 2 : ℚ) (by norm_num)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using Erdos713EightCore.C8_upper)
    exact Or.inl ⟨⟨e⟩, hlo', by simpa only [Rat.cast_div, Rat.cast_ofNat] using hhi⟩
  · have hinter : (3 / 2 : ℝ) < a ∧ a < 5 / 3 := by
      rcases hmid with h | h | h | h
      · obtain ⟨e⟩ := h
        exact aux Erdos713EightCore.JoinC6 e Erdos713EightCore.four_cycles_in_middle.1 Erdos713EightCore.JoinC6_upper
      · obtain ⟨e⟩ := h
        exact aux Erdos713EightCore.Cube e Erdos713EightCore.four_cycles_in_middle.2.1 Erdos713EightCore.Cube_upper
      · obtain ⟨e⟩ := h
        exact aux Erdos713EightCore.F12 e Erdos713EightCore.four_cycles_in_middle.2.2.1 Erdos713EightCore.F12_upper
      · obtain ⟨e⟩ := h
        exact aux Erdos713EightCore.F11 e Erdos713EightCore.four_cycles_in_middle.2.2.2 Erdos713EightCore.F11_upper
    exact Or.inr (Or.inl ⟨hmid, hinter⟩)
  · obtain ⟨e⟩ := hK
    have hM := (upperLog_eq_of_iso e).trans hlog
    have hlo := (upperLog_irrational_pattern_restrictions Erdos713EightCore.K44 hM hirr).2.2
      Erdos713EightCore.K33_contained_K44
    have hhi := irrational_upperLog_lt_of_bigO Erdos713EightCore.K44 hM hirr
      (7 / 4 : ℚ) (by norm_num)
      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using Erdos713EightCore.K44_upper)
    exact Or.inr (Or.inr ⟨⟨e⟩, hlo,
      by simpa only [Rat.cast_div, Rat.cast_ofNat] using hhi⟩)


open scoped Classical in
/-- Covers are rigid under irrational upper log, not just a sharp law. -/
theorem upperLog_irrational_cover_restrictions {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hbip : H.IsBipartite) (hmin : ∀ v, 2 ≤ H.degree v)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) : CoverRestrictions H := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hs := complete_bipartition hst
  constructor
  · intro C hC
    exact (upperLog_irrational_cover_rigidity H hmin s hs C hC hlog hirr).1
  · intro s hs C hC
    exact (upperLog_irrational_cover_rigidity H hmin s hs C hC hlog hirr).2

open scoped Classical in
/-- The number of high-degree vertices is bounded by the side's size. -/
theorem highDegreeCount_le_side {V : Type*} [Fintype V]
    (H : SimpleGraph V) (side : Set V) (k : ℕ) :
    highDegreeCount H side k ≤ side.ncard := by
  have hi : Function.Injective
      (fun v : {v : side // k < H.degree v.val} => v.val) := Subtype.val_injective
  have hh := Nat.card_le_card_of_injective _ hi
  simpa only [highDegreeCount, Nat.card_coe_set_eq] using hh

open scoped Classical in
/-- Each nonempty side gives its own strict Kővári–Sós–Turán upper exponent. -/
theorem irrational_upperLog_side_exponent_lt {V : Type*} [Fintype V] (H : SimpleGraph V)
    (s : Set V) (hbip : H.IsBipartiteWith s sᶜ) {a : ℝ}
    (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) :
    (1 ≤ s.ncard → a < 2 - 1 / (s.ncard : ℝ)) ∧
    (1 ≤ (sᶜ : Set V).ncard → a < 2 - 1 / ((sᶜ : Set V).ncard : ℝ)) := by
  have hrestr := upperLog_irrational_exceptional_restrictions H hlog hirr
  have aux (t : Set V) (ht : H.IsBipartiteWith t tᶜ) (hn : 1 ≤ (tᶜ : Set V).ncard) :
      a < 2 - 1 / ((tᶜ : Set V).ncard : ℝ) := by
    let k := (tᶜ : Set V).ncard
    have hc : highDegreeCount H tᶜ k ≤ k := highDegreeCount_le_side H tᶜ k
    exact (hrestr t ht).1 k hn hc
  constructor
  · intro hn
    have hsym : H.IsBipartiteWith (sᶜ : Set V) (sᶜ : Set V)ᶜ := by
      simpa only [compl_compl] using hbip.symm
    have hh := aux sᶜ hsym (by simpa only [compl_compl] using hn)
    simpa only [compl_compl] using hh
  · exact aux s hbip

open scoped Classical in
/-- Every cover of at most four vertices imposes a strict `7/4` upper bound. -/
noncomputable def FourCoverExponentBound {V : Type*} [Fintype V]
    (H : SimpleGraph V) (a : ℝ) : Prop :=
  ∀ C : Set V, H.IsVertexCover C → C.ncard ≤ 4 → a < 7 / 4

open scoped Classical in
/-- A four-cover forces the irrational upper log below `7/4`. -/
theorem upperLog_four_cover_lt_seven_fourths {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hbip : H.IsBipartite) (hmin : ∀ v, 2 ≤ H.degree v)
    {a : ℝ} (hlog : UpperLog713.upperLog (fun n => extremalNumber n H) = a)
    (hirr : Irrational a) (C : Set V) (hC : H.IsVertexCover C) (hsmall : C.ncard ≤ 4) :
    a < (7 / 4 : ℝ) := by
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hs := complete_bipartition hst
  have hc := (upperLog_irrational_cover_rigidity H hmin s hs C hC hlog hirr).2.1 hsmall
  rcases hc with ⟨_, hs4⟩ | ⟨_, hs4⟩
  · have h := (irrational_upperLog_side_exponent_lt H s hs hlog hirr).1 (by omega)
    rw [hs4] at h
    norm_num at h ⊢
    exact h
  · have h := (irrational_upperLog_side_exponent_lt H s hs hlog hirr).2 (by omega)
    rw [hs4] at h
    norm_num at h ⊢
    exact h

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Structural constraints on any component which attains an irrational upper
    logarithmic exponent, without assuming that component has a sharp law. -/
theorem component_irrational_constraints {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hbip : H.IsBipartite) (hmin : ∀ v, 2 ≤ H.degree v)
    {a : ℝ} (hirr : Irrational a) (D : H.ConnectedComponent)
    (hlog : UpperLog713.upperLog (fun n => extremalNumber n D.toSimpleGraph) = a) :
    8 ≤ D.supp.ncard ∧
    (∀ s t : Set D, D.toSimpleGraph.IsBipartiteWith s t → 4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
    CoverRestrictions D.toSimpleGraph ∧ FourCoverExponentBound D.toSimpleGraph a ∧
    ExceptionalRestrictions D.toSimpleGraph a ∧ PatternRestrictions D.toSimpleGraph a ∧
    (D.supp.ncard ≤ 8 → ∃ i : Fin 6,
      Nonempty (Erdos713EightCore.sixIndexed i ≃g D.toSimpleGraph) ∧
      Erdos713EightCore.SixIntervalException (Erdos713EightCore.sixIndexed i) a) := by
  classical
  obtain ⟨v, hv⟩ := D.nonempty_supp
  let : Nonempty D := ⟨⟨v, hv⟩⟩
  have hbipD : D.toSimpleGraph.IsBipartite :=
    SimpleGraph.Colorable.of_hom (SimpleGraph.Embedding.induce (G := H) D.supp).toHom hbip
  have hminD : ∀ v : D, 2 ≤ D.toSimpleGraph.degree v := by
    intro w
    rw [component_degree_eq]
    exact hmin w.val
  have hlarge := irrational_upperLog_sides_large D.toSimpleGraph hminD hlog hirr
  obtain ⟨s, t, hst⟩ := hbipD.exists_isBipartiteWith
  have hcomp := complete_bipartition hst
  have hlarge' := hlarge s sᶜ hcomp
  have hsum := Set.ncard_add_ncard_compl s
  have hcard : 8 ≤ Nat.card D := by omega
  have hCardEq : Nat.card D = D.supp.ncard := by
    change Nat.card {x : V // x ∈ D.supp} = D.supp.ncard
    exact Nat.card_coe_set_eq D.supp
  have hcardD : 8 ≤ D.supp.ncard := by
    rw [← hCardEq]
    exact hcard
  refine ⟨hcardD, hlarge,
    upperLog_irrational_cover_restrictions D.toSimpleGraph hbipD hminD hlog hirr,
    (fun C hC hsmall => upperLog_four_cover_lt_seven_fourths
      D.toSimpleGraph hbipD hminD hlog hirr C hC hsmall),
    upperLog_irrational_exceptional_restrictions D.toSimpleGraph hlog hirr,
    upperLog_irrational_pattern_restrictions D.toSimpleGraph hlog hirr, ?_⟩
  intro hsmall
  have hsmallNat : Nat.card D ≤ 8 := by
    rw [hCardEq]
    exact hsmall
  have hsmallF : Fintype.card D ≤ 8 := by
    simpa only [Nat.card_eq_fintype_card] using hsmallNat
  obtain ⟨_, i, ⟨e⟩⟩ := irrational_upperLog_le_eight_is_six
    D.toSimpleGraph hbipD hminD hsmallF hlog hirr
  have hsix : Erdos713EightCore.SixException D.toSimpleGraph :=
    (Erdos713EightCore.sixException_iff_indexed D.toSimpleGraph).mpr ⟨i, ⟨e⟩⟩
  have hinterval := irrational_upperLog_six_intervals D.toSimpleGraph hsix hlog hirr
  exact ⟨i, ⟨e⟩, hinterval.of_iso e.symm⟩


open scoped Classical in
/-- Upper-log information about the actual connected components. This is not
    the assertion that a component has a sharp asymptotic equivalent. -/
noncomputable def ComponentRestrictions {V : Type*} [Fintype V]
    (H : SimpleGraph V) (a : ℝ) : Prop :=
  (∀ D : H.ConnectedComponent, ∀ v : D, 2 ≤ D.toSimpleGraph.degree v) ∧
  (∀ D : H.ConnectedComponent,
    UpperLog713.upperLog (fun n => extremalNumber n D.toSimpleGraph) ≤ a) ∧
  (∃ D : H.ConnectedComponent,
    UpperLog713.upperLog (fun n => extremalNumber n D.toSimpleGraph) = a) ∧
  ∀ D : H.ConnectedComponent,
    UpperLog713.upperLog (fun n => extremalNumber n D.toSimpleGraph) = a →
      8 ≤ D.supp.ncard ∧
      (∀ s t : Set D, D.toSimpleGraph.IsBipartiteWith s t →
        4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
      CoverRestrictions D.toSimpleGraph ∧ FourCoverExponentBound D.toSimpleGraph a ∧
      ExceptionalRestrictions D.toSimpleGraph a ∧ PatternRestrictions D.toSimpleGraph a ∧
      (D.supp.ncard ≤ 8 → ∃ i : Fin 6,
        Nonempty (Erdos713EightCore.sixIndexed i ≃g D.toSimpleGraph) ∧
        Erdos713EightCore.SixIntervalException (Erdos713EightCore.sixIndexed i) a)

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Pointwise refinement: no lower bound on the order, exponent interval,
    or bipartition sizes is assumed. The graph, exponent, and coefficient
    are unchanged, and no component sharp law is introduced. -/
theorem sharp_irrational_core_constraints {V : Type*} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (hbip : H.IsBipartite) (hmin : ∀ v, 2 ≤ H.degree v)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    a ∈ Set.Ioo 1 2 ∧
    (∀ s t : Set V, H.IsBipartiteWith s t → 4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
    CoverRestrictions H ∧ FourCoverExponentBound H a ∧ ExceptionalRestrictions H a ∧
    PatternRestrictions H a ∧ ComponentRestrictions H a := by
  have ha1 : 1 < a := lt_of_le_of_ne
    (Erdos713Exceptional.positive_power_exponent_at_least_one H hc heq) (by
      intro h
      exact hirr ⟨1, by simpa using h⟩)
  have hlog := UpperLog713.upperLog_of_sharp_power (fun n => extremalNumber n H) ha1 hc heq
  have hsides := irrational_upperLog_sides_large H hmin hlog hirr
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hcomp := complete_bipartition hst
  have hs4 := (hsides s sᶜ hcomp).1
  have hs1 : 1 ≤ s.ncard := by omega
  have hbound := (irrational_upperLog_side_exponent_lt H s hcomp hlog hirr).1 hs1
  have hpos : 0 < (s.ncard : ℝ) := by exact_mod_cast (show 0 < s.ncard by omega)
  have hdiv : 0 < 1 / (s.ncard : ℝ) := by positivity
  have ha2 : a < 2 := by linarith
  have hcomps := sharp_power_components H ha1 hc heq
  refine ⟨⟨ha1, ha2⟩, hsides,
    irrational_cover_restrictions H hbip hmin hc heq hirr,
    (fun C hC hsmall => upperLog_four_cover_lt_seven_fourths H hbip hmin hlog hirr C hC hsmall),
    irrational_exceptional_restrictions H hc heq hirr,
    irrational_pattern_restrictions H heq hirr, ?_⟩
  refine ⟨?_, hcomps.1, hcomps.2, ?_⟩
  · intro D w
    rw [component_degree_eq]
    exact hmin w.val
  · intro D hDlog
    exact component_irrational_constraints H hbip hmin hirr D hDlog

open scoped Classical in
/-- A large possible obstruction, strengthened by universal vertex-cover,
    exceptional-degree, pattern-containment, and connected-component facts. -/
noncomputable def RefinedLargeCoreIrrationalWitness : Prop :=
  ∃ (q : ℕ) (S : Set (Fin q)) (H : SimpleGraph S) (a c : ℝ),
    9 ≤ S.ncard ∧ H.IsBipartite ∧ (∀ v, 2 ≤ H.degree v) ∧
    (∀ s t : Set S, H.IsBipartiteWith s t → 4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
    a ∈ Set.Ioo 1 2 ∧ 0 < c ∧ Irrational a ∧
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) ∧
    CoverRestrictions H ∧ FourCoverExponentBound H a ∧ ExceptionalRestrictions H a ∧
    PatternRestrictions H a ∧ ComponentRestrictions H a

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- The refinement removes no actual large-core obstruction and keeps the
    same graph, exponent and coefficient. -/
theorem refined_large_core_iff_large_core :
    RefinedLargeCoreIrrationalWitness ↔ Erdos713EightCore.LargeCoreIrrationalWitness := by
  constructor
  · rintro ⟨q, S, H, a, c, h9, hbip, hdeg, hsides, ha, hc, hirr, heq, _⟩
    exact ⟨q, S, H, a, c, h9, hbip, hdeg, hsides, ⟨ha.1.le, ha.2⟩, hc, hirr, heq⟩
  · rintro ⟨q, S, H, a, c, h9, hbip, hdeg, _hsides, _ha, hc, hirr, heq⟩
    have hSn : S.Nonempty := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
    obtain ⟨v, hv⟩ := hSn
    let : Nonempty S := ⟨⟨v, hv⟩⟩
    have h := sharp_irrational_core_constraints H hbip hdeg hc heq hirr
    exact ⟨q, S, H, a, c, h9, hbip, hdeg, h.2.1, h.1, hc, hirr, heq, h.2.2⟩

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Exact disproof reduction, with the six literal candidates and the
    strengthened large-core obstruction. -/
theorem not_rationalityStatement_iff_refined_or_literal_six :
    ¬ Erdos713Research.RationalityStatement ↔
      RefinedLargeCoreIrrationalWitness ∨ Erdos713EightCore.SixLiteralIrrationalWitness := by
  rw [refined_large_core_iff_large_core]
  exact Erdos713EightCore.not_rationalityStatement_iff_core_or_literal_six

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Unconditional exact reduction of the independent rationality statement.
    It does not assert either conjunct on the right. -/
theorem rationalityStatement_iff_six_and_no_refined_large_core :
    Erdos713Research.RationalityStatement ↔
      Erdos713EightCore.SixSharpPowersRational ∧ ¬ RefinedLargeCoreIrrationalWitness := by
  rw [refined_large_core_iff_large_core]
  exact Erdos713EightCore.rationalityStatement_iff_six_and_no_large_core

/-! ## Kernel axiom audit -/

#print axioms univ_two_core_of_min_degree
#print axioms irrational_cover_rigidity
#print axioms highDegreeCount
#print axioms ExceptionalRestrictions
#print axioms irrational_exceptional_restrictions
#print axioms componentVertices
#print axioms componentInsertIso
#print axioms upperLog_components_subset
#print axioms all_component_upperLog
#print axioms component_degree_eq
#print axioms sharp_power_components
#print axioms CoverRestrictions
#print axioms complete_bipartition
#print axioms irrational_cover_restrictions
#print axioms PatternRestrictions
#print axioms irrational_pattern_restrictions
#print axioms upperLog_of_theta_power
#print axioms small_side_upperLog_rational
#print axioms irrational_upperLog_sides_large
#print axioms two_by_two_upperLog_rational
#print axioms upperLog_irrational_four_cover_split
#print axioms upperLog_irrational_small_cover
#print axioms upperLog_irrational_cover_rigidity
#print axioms upperLog_le_of_bigO
#print axioms upperLog_mono
#print axioms upperLog_of_contained
#print axioms upperLog_irrational_exceptional_restrictions
#print axioms upperLog_irrational_pattern_restrictions
#print axioms one_le_upperLog
#print axioms irrational_upperLog_lt_of_bigO
#print axioms upperLog_eq_of_iso
#print axioms irrational_upperLog_le_eight_is_six
#print axioms irrational_upperLog_six_intervals
#print axioms upperLog_irrational_cover_restrictions
#print axioms highDegreeCount_le_side
#print axioms irrational_upperLog_side_exponent_lt
#print axioms FourCoverExponentBound
#print axioms upperLog_four_cover_lt_seven_fourths
#print axioms component_irrational_constraints
#print axioms ComponentRestrictions
#print axioms sharp_irrational_core_constraints
#print axioms RefinedLargeCoreIrrationalWitness
#print axioms refined_large_core_iff_large_core
#print axioms not_rationalityStatement_iff_refined_or_literal_six
#print axioms rationalityStatement_iff_six_and_no_refined_large_core

end WitnessRefinement713
