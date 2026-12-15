import Submission.EightCoreCompleteness

/-!
# Literal eight-core witnesses and the remaining universal problem

Peeling preserves the same positive sharp superlinear power, including its
coefficient. Consequently an eight-core counterexample can be replaced by
one of six explicitly indexed graphs, and a larger counterexample can be
replaced by its minimum-degree-two core. The results below are reductions:
they assert neither the existence of such a witness nor rationality for the
six remaining graphs.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

/-- The named exception predicate is exactly the finite indexed list. -/
theorem sixException_iff_indexed {V : Type*} (G : SimpleGraph V) :
    SixException G ↔ ∃ i : Fin 6, Nonempty (sixIndexed i ≃g G) := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact ⟨0, h⟩
    · rcases h with h | h | h | h
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨i, h⟩
    fin_cases i
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr h)

/-- The interval-refined exception is stable under graph isomorphism. -/
theorem SixIntervalException.of_iso {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    {a : ℝ} (h : SixIntervalException A a) (e : A ≃g B) : SixIntervalException B a := by
  rcases h with ⟨⟨f⟩, hl, hu⟩ | ⟨hm, hl, hu⟩ | ⟨⟨f⟩, hl, hu⟩
  · exact Or.inl ⟨⟨f.trans e⟩, hl, hu⟩
  · apply Or.inr; apply Or.inl
    refine ⟨?_, hl, hu⟩
    rcases hm with h | h | h | h
    · obtain ⟨f⟩ := h
      exact Or.inl ⟨f.trans e⟩
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inl ⟨f.trans e⟩)
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨f.trans e⟩))
    · obtain ⟨f⟩ := h
      exact Or.inr (Or.inr (Or.inr ⟨f.trans e⟩))
  · exact Or.inr (Or.inr ⟨⟨f.trans e⟩, hl, hu⟩)

/-- The interval refinement implies the unrefined exception predicate. -/
theorem SixIntervalException.to_six {V : Type*} {G : SimpleGraph V} {a : ℝ}
    (h : SixIntervalException G a) : SixException G := by
  rcases h with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

open scoped Classical in
/-- An irrational witness with an at-most-eight-vertex core yields literally
    one of the six indexed graphs with the *same* exponent and coefficient. -/
theorem core_le_eight_irrational_witness_is_literal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    S.ncard = 8 ∧ ∃ i : Fin 6,
      Nonempty (sixIndexed i ≃g G.induce S) ∧
      SixIntervalException (sixIndexed i) a ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n (sixIndexed i) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) := by
  obtain ⟨h8, hinterval⟩ :=
    irrational_core_le_eight_has_six_intervals G hbip S hS hcard hc heq hirr
  have ha : 1 < a := by
    apply lt_of_le_of_ne (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq)
    intro h
    exact hirr ⟨1, by simpa using h⟩
  have hcore := (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
  obtain ⟨i, ⟨e⟩⟩ := (sixException_iff_indexed (G.induce S)).mp hinterval.to_six
  exact ⟨h8, i, ⟨e⟩, hinterval.of_iso e.symm, power_equivalent_of_iso e hcore⟩

/-- Every positive sharp power of every candidate has rational exponent. -/
def SixSharpPowersRational : Prop :=
  ∀ (i : Fin 6) (a c : ℝ), 0 < c →
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n (sixIndexed i) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) → ∃ r : ℚ, a = r

open scoped Classical in
/-- Settling the six graphs settles every bipartite graph with a 2-core of
    order at most eight, regardless of how many leaves or isolates it has. -/
theorem core_le_eight_rationality_of_six_powers (hsix : SixSharpPowersRational)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : ∃ r : ℚ, a = r := by
  rcases core_le_eight_power_classification_six G hbip S hS hcard hc heq with
    h | h | h | h | ⟨_, hSix⟩
  · exact ⟨1, by norm_num [h]⟩
  · exact ⟨4/3, by norm_num [h]⟩
  · exact ⟨3/2, by norm_num [h]⟩
  · exact ⟨5/3, by norm_num [h]⟩
  · by_cases ha1 : a = 1
    · exact ⟨1, by norm_num [ha1]⟩
    · have ha : 1 < a := lt_of_le_of_ne
        (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq) (Ne.symm ha1)
      have hcore := (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
      obtain ⟨i, ⟨e⟩⟩ := (sixException_iff_indexed (G.induce S)).mp hSix
      exact hsix i a c hc (power_equivalent_of_iso e hcore)

/-- Uniform rationality for all bipartite graphs with at-most-eight cores,
    stated over small finite types (and without restricting the exponent). -/
def EightCoreSharpRationality : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Set V),
    G.IsBipartite → LeafPeeling.IsTwoCore G S → S.ncard ≤ 8 →
    ∀ (a c : ℝ), 0 < c →
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) → ∃ r : ℚ, a = r

open scoped Classical in
/-- The six remaining literal graphs are an exact reduction of the entire
    at-most-eight-core rationality problem, not just a necessary list. -/
theorem eight_core_rationality_iff_six :
    EightCoreSharpRationality ↔ SixSharpPowersRational := by
  constructor
  · intro hall i a c hc heq
    apply hall (Fin 4 ⊕ Fin 4) (sixIndexed i) Set.univ
      (sixIndexed_bipartition i).isBipartite (sixIndexed_two_core i) ?_ a c hc heq
    simp
  · intro hsix V _ G S hbip hS hcard a c hc heq
    exact core_le_eight_rationality_of_six_powers hsix G hbip S hS hcard hc heq

open scoped Classical in
/-- Failure of the unrestricted statement produces either a witness which
    is itself a core of order at least nine, with both sides of every
    bipartition of size at least four, or a literal six-pattern witness in
    its certified interval. The exponent and coefficient are unchanged. -/
theorem not_rationalityStatement_implies_core_or_literal_six
    (h : ¬ Erdos713Research.RationalityStatement) :
    (∃ (q : ℕ) (S : Set (Fin q)) (H : SimpleGraph S) (a c : ℝ),
      9 ≤ S.ncard ∧ H.IsBipartite ∧ (∀ v, 2 ≤ H.degree v) ∧
      (∀ s t : Set S, H.IsBipartiteWith s t → 4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
      a ∈ Set.Ico 1 2 ∧ 0 < c ∧ Irrational a ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a)) ∨
    (∃ (i : Fin 6) (a c : ℝ), a ∈ Set.Ico 1 2 ∧ 0 < c ∧ Irrational a ∧
      SixIntervalException (sixIndexed i) a ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n (sixIndexed i) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a)) := by
  obtain ⟨q, G, a, c, _, hbip, _, ha, hc, heq, hirr, S, hS, _⟩ :=
    not_rationalityStatement_implies_six_core_reduction h
  have ha' : 1 < a := lt_of_le_of_ne ha.1 (by
    intro he
    exact hirr ⟨1, by simpa using he⟩)
  have hcore := (LeafPeeling.two_core_power_iff G S hS.1 ha' (ne_of_gt hc)).mp heq
  rcases hS.2.2.2.2 with hlarge | ⟨h8, hinterval⟩
  · exact Or.inl ⟨q, S, G.induce S, a, c, hlarge, hS.2.1, hS.1.1,
      hS.2.2.2.1, ha, hc, hirr, hcore⟩
  · obtain ⟨_, i, _, hi, he⟩ :=
      core_le_eight_irrational_witness_is_literal G hbip S hS.1 (by omega) hc heq hirr
    exact Or.inr ⟨i, a, c, ha, hc, hirr, hi, he⟩

/-- The six candidates all satisfy the specification's nondegeneracy
    condition. -/
theorem sixIndexed_two_edges (i : Fin 6) : 2 ≤ (sixIndexed i).edgeFinset.card := by
  rw [sixIndexed_edge_counts]
  fin_cases i <;> decide

/-- The cardinal of an edge set is independent of the finite enumeration
    used to elaborate `edgeFinset`. -/
theorem edgeFinset_card_eq_natCard {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = Nat.card G.edgeSet := by
  rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- A common `7/4` upper bound applies to all six candidates. -/
theorem sixIndexed_upper (i : Fin 6) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n (sixIndexed i) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (7 / 4 : ℝ)) := by
  have hhigh : highCol (patternRows (sixPatternIndex i)) 4 ≤ 4 := by
    fin_cases i <;> decide
  have h := matrix_exceptional_upper (patternRows (sixPatternIndex i)) 4 (by decide) hhigh
  norm_num at h
  exact h

/-- A positive sharp power for any candidate lies in the original range
    `[1,2)`, even though the preceding at-most-eight-core result did not
    need that range as a hypothesis. -/
theorem sixIndexed_sharp_exponent_range (i : Fin 6) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (sixIndexed i) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.Ico 1 2 := by
  have hl := Erdos713Exceptional.positive_power_exponent_at_least_one (sixIndexed i) hc heq
  have hu := Erdos713Exceptional.equivalent_exponent_le_of_isBigO
    (sixIndexed i) hc heq (sixIndexed_upper i)
  exact ⟨hl, by linarith⟩

open scoped Classical in
/-- Relabeling transports the original `Fin q` statement to any finite
    vertex type, with no change to the sharp power or coefficient. -/
theorem rationalityStatement_fintype {V : Type*} [Fintype V]
    (h : Erdos713Research.RationalityStatement) (G : SimpleGraph V)
    (hbip : G.IsBipartite) (hedges : 2 ≤ G.edgeFinset.card) {a c : ℝ}
    (ha : a ∈ Set.Ico 1 2) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.map e
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hiso : G ≃g H := SimpleGraph.Iso.map e G
  have hbipH : H.IsBipartite := SimpleGraph.Colorable.map e.toEmbedding hbip
  have hedgesH : 2 ≤ H.edgeFinset.card := by
    rw [← hiso.card_edgeFinset_eq]
    exact hedges
  have heqH : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) := power_equivalent_of_iso hiso.symm heq
  exact h _ H hbipH hedgesH a c ha hc heqH

open scoped Classical in
/-- A minimum-degree-two graph on at least nine vertices could in principle
    be a witness; this predicate does not assert that one exists. -/
noncomputable def LargeCoreIrrationalWitness : Prop :=
  ∃ (q : ℕ) (S : Set (Fin q)) (H : SimpleGraph S) (a c : ℝ),
    9 ≤ S.ncard ∧ H.IsBipartite ∧ (∀ v, 2 ≤ H.degree v) ∧
    (∀ s t : Set S, H.IsBipartiteWith s t → 4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
    a ∈ Set.Ico 1 2 ∧ 0 < c ∧ Irrational a ∧
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)

def SixLiteralIrrationalWitness : Prop :=
  ∃ (i : Fin 6) (a c : ℝ), a ∈ Set.Ico 1 2 ∧ 0 < c ∧ Irrational a ∧
    SixIntervalException (sixIndexed i) a ∧
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n (sixIndexed i) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- The normalized witness reduction is exact in both directions. -/
theorem not_rationalityStatement_iff_core_or_literal_six :
    ¬ Erdos713Research.RationalityStatement ↔
      LargeCoreIrrationalWitness ∨ SixLiteralIrrationalWitness := by
  constructor
  · exact not_rationalityStatement_implies_core_or_literal_six
  · intro h hall
    rcases h with h | h
    · obtain ⟨q, S, H, a, c, h9, hbip, hdeg, _, ha, hc, hirr, heq⟩ := h
      have hpos : 0 < S.ncard := by omega
      obtain ⟨v, hv⟩ := (Set.ncard_pos (Set.toFinite S)).mp hpos
      have hedge : 2 ≤ H.edgeFinset.card :=
        (hdeg ⟨v, hv⟩).trans (H.degree_le_card_edgeFinset ⟨v, hv⟩)
      exact hirr (rationalityStatement_fintype hall H hbip hedge ha hc heq)
    · obtain ⟨i, a, c, ha, hc, hirr, _, heq⟩ := h
      exact hirr (rationalityStatement_fintype hall (sixIndexed i)
        (sixIndexed_bipartition i).isBipartite
        (by simpa only [edgeFinset_card_eq_natCard] using sixIndexed_two_edges i) ha hc heq)

set_option maxHeartbeats 2000000 in
open scoped Classical in
/-- Equivalently, the original universal statement is reduced exactly to
    rationality for the six candidates plus the absence of a large-core
    irrational witness. -/
theorem rationalityStatement_iff_six_and_no_large_core :
    Erdos713Research.RationalityStatement ↔
      SixSharpPowersRational ∧ ¬ LargeCoreIrrationalWitness := by
  constructor
  · intro hall
    constructor
    · intro i a c hc heq
      have ha := sixIndexed_sharp_exponent_range i hc heq
      have hr := rationalityStatement_fintype hall (sixIndexed i)
        (sixIndexed_bipartition i).isBipartite
        (by simpa only [edgeFinset_card_eq_natCard] using sixIndexed_two_edges i) ha hc heq
      obtain ⟨r, hr⟩ := hr
      exact ⟨r, hr.symm⟩
    · intro hlarge
      exact ((not_rationalityStatement_iff_core_or_literal_six).mpr (Or.inl hlarge)) hall
  · rintro ⟨hsix, hlarge⟩
    by_contra hnot
    rcases (not_rationalityStatement_iff_core_or_literal_six).mp hnot with h | h
    · exact hlarge h
    · obtain ⟨i, a, c, _, hc, hirr, _, heq⟩ := h
      obtain ⟨r, hr⟩ := hsix i a c hc heq
      exact hirr ⟨r, hr.symm⟩

#print axioms sixException_iff_indexed
#print axioms SixIntervalException.of_iso
#print axioms core_le_eight_irrational_witness_is_literal
#print axioms core_le_eight_rationality_of_six_powers
#print axioms eight_core_rationality_iff_six
#print axioms not_rationalityStatement_implies_core_or_literal_six
#print axioms sixIndexed_two_edges
#print axioms sixIndexed_upper
#print axioms sixIndexed_sharp_exponent_range
#print axioms rationalityStatement_fintype
#print axioms not_rationalityStatement_iff_core_or_literal_six
#print axioms rationalityStatement_iff_six_and_no_large_core
end Erdos713EightCore
