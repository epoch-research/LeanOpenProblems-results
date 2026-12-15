import Submission.EightCoreThetaGrowth

/-!
# Six remaining eight-vertex cores

The eight-vertex theta pattern is now proved to have `Θ(n^(4/3))` growth.
Together with the two new `Θ(n^(3/2))` results this reduces the original
nine candidates to six. The resulting universal witness reduction includes
conservative, independently kernel-checked exponent intervals.

This remains a partial result: neither the unrestricted rationality claim
nor the existence of an irrational witness is asserted here.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

/-- The six explicitly named patterns not settled by this development. -/
def SixException {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (C8 ≃g G) ∨ MiddleException G ∨ Nonempty (K44 ≃g G)

/-- The three extremal orders proved in the balanced order-eight analysis. -/
def ExtendedSettled {V : Type*} (G : SimpleGraph V) : Prop :=
  Settled G ∨ IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
    (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ))

/-- One more of the seven patterns has a proved rational extremal order. -/
theorem seven_growth_or_six {V : Type*} (G : SimpleGraph V) (h : SevenException G) :
    ExtendedSettled G ∨ SixException G := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · obtain ⟨e⟩ := h
    apply Or.inl
    apply Or.inr
    simpa only [← SimpleGraph.extremalNumber_congr_right e] using
      Erdos713EightCoreTheta.Theta333_isTheta
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr h))

open scoped Classical in
/-- Every balanced minimum-degree-two core has one of three proved growth
    orders, or is isomorphic to one of the six named patterns. -/
theorem balanced_growth_or_six {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hbip : G.IsBipartiteWith s sᶜ) (hs : s.ncard = 4) (ht : sᶜ.ncard = 4)
    (hmin : ∀ v, 2 ≤ G.degree v) : ExtendedSettled G ∨ SixException G := by
  rcases balanced_growth_or_seven G s hbip hs ht hmin with h | h
  · exact Or.inl (Or.inl h)
  · exact seven_growth_or_six G h

/-- A positive sharp power in one of the settled growth classes has the
    corresponding rational exponent. -/
theorem extended_settled_power_exponent {V : Type*} (G : SimpleGraph V)
    (h : ExtendedSettled G) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 4/3 ∨ a = 3/2 ∨ a = 5/3 := by
  rcases h with h | h
  · rcases settled_power_exponent G h hc heq with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exact Or.inl (exponent_eq_of_theta G hc heq h)

open scoped Classical in
/-- A positive sharp exponent for any bipartite graph with a 2-core of at
    most eight vertices is one of four rational values, unless the core has
    exactly eight vertices and is one of the six named patterns. Arbitrarily
    many peeled leaves and isolates are permitted. -/
theorem core_le_eight_power_classification_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = 1 ∨ a = 4/3 ∨ a = 3/2 ∨ a = 5/3 ∨
      (S.ncard = 8 ∧ SixException (G.induce S)) := by
  rcases core_le_eight_power_classification_seven G hbip S hS hcard hc heq with
    h | h | h | h | ⟨h8, hseven⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases seven_growth_or_six (G.induce S) hseven with hsettled | hsix
    · by_cases ha1 : a = 1
      · exact Or.inl ha1
      · have ha : 1 < a := lt_of_le_of_ne
          (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq) (Ne.symm ha1)
        have hcore : IsEquivalent atTop
            (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
            (fun n : ℕ => c * (n : ℝ) ^ a) :=
          (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
        rcases extended_settled_power_exponent (G.induce S) hsettled hc hcore with ha | ha | ha
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h8, hsix⟩)))

open scoped Classical in
/-- An explicit rationality consequence for all non-exceptional cores of
    order at most eight. -/
theorem core_le_eight_rationality_of_not_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    (hnot : ¬ SixException (G.induce S)) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : ∃ r : ℚ, a = r := by
  rcases core_le_eight_power_classification_six G hbip S hS hcard hc heq with
    h | h | h | h | h
  · exact ⟨1, by norm_num [h]⟩
  · exact ⟨4/3, by norm_num [h]⟩
  · exact ⟨3/2, by norm_num [h]⟩
  · exact ⟨5/3, by norm_num [h]⟩
  · exact (hnot h.2).elim

open scoped Classical in
/-- An irrational sharp-power witness with a core of order at most eight
    has exactly eight core vertices and one of the six named core graphs. -/
theorem irrational_core_le_eight_is_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    S.ncard = 8 ∧ SixException (G.induce S) := by
  rcases core_le_eight_power_classification_six G hbip S hS hcard hc heq with
    h | h | h | h | h
  · exact (hirr ⟨1, by norm_num [h]⟩).elim
  · exact (hirr ⟨4/3, by norm_num [h]⟩).elim
  · exact (hirr ⟨3/2, by norm_num [h]⟩).elim
  · exact (hirr ⟨5/3, by norm_num [h]⟩).elim
  · exact h

/-- The six remaining patterns with the rigorous open exponent intervals
    obtained from the elementary bounds in this development. -/
def SixIntervalException {V : Type*} (G : SimpleGraph V) (a : ℝ) : Prop :=
  (Nonempty (C8 ≃g G) ∧ 1 < a ∧ a < 3/2) ∨
  (MiddleException G ∧ 3/2 < a ∧ a < 5/3) ∨
  (Nonempty (K44 ≃g G) ∧ 5/3 < a ∧ a < 7/4)

/-- Eliminating the theta branch preserves the separately proved interval
    restrictions for every other case. -/
theorem seven_intervals_to_six {V : Type*} (G : SimpleGraph V) {a c : ℝ}
    (h : SevenIntervalException G a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    SixIntervalException G a := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · obtain ⟨⟨e⟩, _, _⟩ := h
    have ha := Erdos713EightCoreTheta.Theta333_power_exponent hc (power_equivalent_of_iso e heq)
    exact (hirr ⟨4/3, by norm_num [ha]⟩).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

open scoped Classical in
/-- The irrational witness restriction includes the certified open interval
    for each remaining core, after transferring the same sharp coefficient. -/
theorem irrational_core_le_eight_has_six_intervals {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    S.ncard = 8 ∧ SixIntervalException (G.induce S) a := by
  obtain ⟨h8, hseven⟩ := irrational_core_le_eight_has_interval G hbip S hS hcard hc heq hirr
  have ha : 1 < a := by
    apply lt_of_le_of_ne (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq)
    intro h
    exact hirr ⟨1, by simpa using h⟩
  have hcore : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
  exact ⟨h8, seven_intervals_to_six (G.induce S) hseven hc hcore hirr⟩

open scoped Classical in
/-- Universal witness reduction. If the independent rationality statement
    fails, a witness exists whose unique 2-core has at least nine vertices,
    or is one of the six eight-vertex patterns in the stated open interval.
    Every bipartition of the core has at least four vertices on each side. -/
theorem not_rationalityStatement_implies_six_core_reduction
    (h : ¬ Erdos713Research.RationalityStatement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin q)) (a c : ℝ),
      8 ≤ q ∧ G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
      a ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) ∧ Irrational a ∧
      ∃! S : Set (Fin q), LeafPeeling.IsTwoCore G S ∧ (G.induce S).IsBipartite ∧
        8 ≤ S.ncard ∧ (∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
          4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
        (9 ≤ S.ncard ∨ (S.ncard = 8 ∧ SixIntervalException (G.induce S) a)) := by
  obtain ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, hS, _⟩ :=
    Erdos713ThreeSideMain.not_rationalityStatement_implies_large_sides_witness h
  refine ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, ?_, ?_⟩
  · refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ?_⟩
    by_cases h9 : 9 ≤ S.ncard
    · exact Or.inl h9
    · exact Or.inr (irrational_core_le_eight_has_six_intervals G hbip S hS.1 (by omega) hc heq hirr)
  · intro T hT
    exact hT.1.unique hS.1

#print axioms seven_growth_or_six
#print axioms balanced_growth_or_six
#print axioms extended_settled_power_exponent
#print axioms core_le_eight_power_classification_six
#print axioms core_le_eight_rationality_of_not_six
#print axioms irrational_core_le_eight_is_six
#print axioms seven_intervals_to_six
#print axioms irrational_core_le_eight_has_six_intervals
#print axioms not_rationalityStatement_implies_six_core_reduction
end Erdos713EightCore
