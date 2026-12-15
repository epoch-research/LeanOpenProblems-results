import Submission.EightCoreSeven

/-!
# Certified exponent intervals for the remaining eight-core patterns

These are deliberately only the bounds proved by the imported Lean results.
They do not assume the sharper even-cycle, theta, or join theorems from the
research notes. A listed interval is a necessary condition for an
irrational sharp exponent, not an existence claim.
-/
open SimpleGraph Filter Asymptotics
namespace Erdos713EightCore

open scoped Classical in
/-- A Boolean matrix with a certified exceptional-degree budget inherits the
    corresponding general extremal upper bound. -/
theorem matrix_exceptional_upper (q : Quad) (k : ℕ) (hk : 1 ≤ k)
    (hhigh : highCol q k ≤ k) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n (matrixGraph q) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (k : ℝ))) := by
  have hh : Nat.card {v : (leftᶜ : Set (Fin 4 ⊕ Fin 4)) //
      k < (matrixGraph q).degree v.val} ≤ k := by
    rw [card_highCols]
    exact hhigh
  exact Erdos713Exceptional.extremal_bipartition_isBigO (matrixGraph q) left leftᶜ k hk
    (matrixGraph_bipartition q) (by simpa only [degree_eq_classicalDegree] using hh)

/-- The eight-cycle and three-path theta have the elementary `3/2` upper
    bound available from their degree-two side. -/
theorem C8_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n C8 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 0) 2 (by decide) (by decide)
  norm_num at h
  exact h

theorem Theta333_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n Theta333 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 1) 2 (by decide) (by decide)
  norm_num at h
  exact h

/-- The four dense non-complete candidates have the general `5/3` upper
    bound; no sharper join theorem is assumed here. -/
theorem JoinC6_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n JoinC6 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 2) 3 (by decide) (by decide)
  norm_num at h
  exact h

theorem Cube_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n Cube : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 3) 3 (by decide) (by decide)
  norm_num at h
  exact h

theorem F12_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n F12 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 4) 3 (by decide) (by decide)
  norm_num at h
  exact h

theorem F11_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n F11 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 5) 3 (by decide) (by decide)
  norm_num at h
  exact h

/-- The complete graph `K₄,₄` has the general `7/4` upper bound. -/
theorem K44_upper :
    IsBigO atTop (fun n : ℕ => (extremalNumber n K44 : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (7 / 4 : ℝ)) := by
  have h := matrix_exceptional_upper (patternRows 8) 4 (by decide) (by decide)
  norm_num at h
  exact h

/-- A six-cycle is an ordinary subgraph of the theta pattern. -/
theorem cycle6_contained_Theta333 : cycleGraph 6 ⊑ Theta333 := by
  let f : Fin 6 → Fin 4 ⊕ Fin 4 :=
    ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 2, Sum.inl 3, Sum.inr 1]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let hom : cycleGraph 6 →g Theta333 := {
    toFun := f
    map_rel' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact False.elim ((by decide : ¬ (cycleGraph 6).Adj _ _) hij)
        | exact (by decide)
  }
  exact ⟨⟨hom, hf⟩⟩

/-- Each of the four dense intermediate patterns contains a four-cycle. -/
theorem four_cycles_in_middle :
    cycleGraph 4 ⊑ JoinC6 ∧ cycleGraph 4 ⊑ Cube ∧
      cycleGraph 4 ⊑ F12 ∧ cycleGraph 4 ⊑ F11 := by
  exact ⟨contains_C4_of_test (patternRows 2) (by decide),
    contains_C4_of_test (patternRows 3) (by decide),
    contains_C4_of_test (patternRows 4) (by decide),
    contains_C4_of_test (patternRows 5) (by decide)⟩

/-- `K₄,₄` contains `K₃,₃`. -/
theorem K33_contained_K44 : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ K44 :=
  contains_K33_of_test (patternRows 8) (by decide)

/-- Extremal-number monotonicity as a real-valued big-O statement. -/
theorem extremal_isBigO_of_contained {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    (h : A ⊑ B) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (extremalNumber n B : ℝ)) := by
  apply isBigO_of_le atTop
  intro n
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast (h.extremalNumber_le (n := n))

/-- A sharp power for any graph containing a six-cycle has exponent at least
    `4/3`. -/
theorem exponent_ge_four_thirds_of_contains_C6 {V : Type*} (G : SimpleGraph V)
    (hc6 : cycleGraph 6 ⊑ G) {a c : ℝ}
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : (4 / 3 : ℝ) ≤ a := by
  apply Erdos713SixVertexC6.exponent_ge_four_thirds_of_isBigO
  exact ((extremal_isBigO_of_contained hc6).trans heq.isBigO).trans
    (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)

/-- A sharp power for any graph containing `K₃,₃` has exponent at least
    `5/3`. -/
theorem exponent_ge_five_thirds_of_contains_K33 {V : Type*} (G : SimpleGraph V)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) {a c : ℝ}
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : (5 / 3 : ℝ) ≤ a := by
  apply Erdos713SixVertexK33Lower.exponent_ge_five_thirds_of_isBigO
  exact ((extremal_isBigO_of_contained hK).trans heq.isBigO).trans
    (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)


/-- Irrationality makes a rational closed interval strict at both ends. -/
theorem irrational_strict_between {a : ℝ} (hirr : Irrational a) (p q : ℚ)
    (hl : (p : ℝ) ≤ a) (hu : a ≤ (q : ℝ)) :
    (p : ℝ) < a ∧ a < (q : ℝ) := by
  have hne (x : ℚ) : a ≠ (x : ℝ) := by
    intro h
    exact hirr ⟨x, h.symm⟩
  exact ⟨lt_of_le_of_ne hl (Ne.symm (hne p)), lt_of_le_of_ne hu (hne q)⟩

/-- A graph with a `C₄` lower bound and a `5/3` upper bound can only have
    an irrational sharp exponent strictly between these two values. -/
theorem middle_irrational_bounds {V : Type*} (G : SimpleGraph V)
    (hc4 : cycleGraph 4 ⊑ G)
    (hupper : IsBigO atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)))
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    (3 / 2 : ℝ) < a ∧ a < 5 / 3 := by
  have hl := Erdos713TropicalSpecialCases.exponent_ge_three_halves_of_contains_cycle4 G hc4 heq
  have hu := Erdos713Exceptional.equivalent_exponent_le_of_isBigO G hc heq hupper
  have h := irrational_strict_between hirr (3/2 : ℚ) (5/3 : ℚ)
    (by simpa using hl) (by simpa using hu)
  norm_num at h
  exact h

/-- Certified open interval for an irrational sharp exponent of `C₈`.
    This uses only the elementary bounds available in Lean, not the sharper
    classical even-cycle bounds. -/
theorem C8_irrational_bounds {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n C8 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    (1 : ℝ) < a ∧ a < 3 / 2 := by
  have hl := Erdos713Exceptional.positive_power_exponent_at_least_one C8 hc heq
  have hu := Erdos713Exceptional.equivalent_exponent_le_of_isBigO C8 hc heq C8_upper
  have h := irrational_strict_between hirr (1 : ℚ) (3/2 : ℚ)
    (by simpa using hl) (by simpa using hu)
  norm_num at h
  exact h

/-- Certified open interval for an irrational sharp exponent of the theta
    pattern, using its six-cycle and its elementary `3/2` upper bound. -/
theorem Theta333_irrational_bounds {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n Theta333 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    (4 / 3 : ℝ) < a ∧ a < 3 / 2 := by
  have hl := exponent_ge_four_thirds_of_contains_C6 Theta333 cycle6_contained_Theta333 heq
  have hu := Erdos713Exceptional.equivalent_exponent_le_of_isBigO Theta333 hc heq Theta333_upper
  have h := irrational_strict_between hirr (4/3 : ℚ) (3/2 : ℚ)
    (by simpa using hl) (by simpa using hu)
  norm_num at h
  exact h

/-- Certified open interval for an irrational sharp exponent of `K₄,₄`. -/
theorem K44_irrational_bounds {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n K44 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    (5 / 3 : ℝ) < a ∧ a < 7 / 4 := by
  have hl := exponent_ge_five_thirds_of_contains_K33 K44 K33_contained_K44 heq
  have hu := Erdos713Exceptional.equivalent_exponent_le_of_isBigO K44 hc heq K44_upper
  have h := irrational_strict_between hirr (5/3 : ℚ) (7/4 : ℚ)
    (by simpa using hl) (by simpa using hu)
  norm_num at h
  exact h

/-- The four intermediate candidate isomorphism types. -/
def MiddleException {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (JoinC6 ≃g G) ∨ Nonempty (Cube ≃g G) ∨
    Nonempty (F12 ≃g G) ∨ Nonempty (F11 ≃g G)

/-- The seven patterns together with the open intervals proved for any
    irrational sharp exponent. -/
def SevenIntervalException {V : Type*} (G : SimpleGraph V) (a : ℝ) : Prop :=
  (Nonempty (C8 ≃g G) ∧ 1 < a ∧ a < 3/2) ∨
  (Nonempty (Theta333 ≃g G) ∧ 4/3 < a ∧ a < 3/2) ∨
  (MiddleException G ∧ 3/2 < a ∧ a < 5/3) ∨
  (Nonempty (K44 ≃g G) ∧ 5/3 < a ∧ a < 7/4)

/-- Isomorphism transports the full equivalent power, including the same
    coefficient, back to the labeled pattern. -/
theorem power_equivalent_of_iso {V W : Type*} {A : SimpleGraph V} {B : SimpleGraph W}
    (e : A ≃g B) {a c : ℝ}
    (h : IsEquivalent atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) := by
  simpa only [SimpleGraph.extremalNumber_congr_right e] using h

/-- Every irrational sharp-power instance of the seven-candidate list obeys
    the interval appropriate to its certified isomorphism type. -/
theorem seven_exception_intervals {V : Type*} (G : SimpleGraph V) (h : SevenException G)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    SevenIntervalException G a := by
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨⟨e⟩, C8_irrational_bounds hc (power_equivalent_of_iso e heq) hirr⟩
  · obtain ⟨e⟩ := h
    exact Or.inr (Or.inl ⟨⟨e⟩, Theta333_irrational_bounds hc (power_equivalent_of_iso e heq) hirr⟩)
  · obtain ⟨e⟩ := h
    apply Or.inr; apply Or.inr; apply Or.inl
    exact ⟨Or.inl ⟨e⟩, middle_irrational_bounds JoinC6 four_cycles_in_middle.1
      JoinC6_upper hc (power_equivalent_of_iso e heq) hirr⟩
  · obtain ⟨e⟩ := h
    apply Or.inr; apply Or.inr; apply Or.inl
    exact ⟨Or.inr (Or.inl ⟨e⟩), middle_irrational_bounds Cube four_cycles_in_middle.2.1
      Cube_upper hc (power_equivalent_of_iso e heq) hirr⟩
  · obtain ⟨e⟩ := h
    apply Or.inr; apply Or.inr; apply Or.inl
    exact ⟨Or.inr (Or.inr (Or.inl ⟨e⟩)), middle_irrational_bounds F12 four_cycles_in_middle.2.2.1
      F12_upper hc (power_equivalent_of_iso e heq) hirr⟩
  · obtain ⟨e⟩ := h
    apply Or.inr; apply Or.inr; apply Or.inl
    exact ⟨Or.inr (Or.inr (Or.inr ⟨e⟩)), middle_irrational_bounds F11 four_cycles_in_middle.2.2.2
      F11_upper hc (power_equivalent_of_iso e heq) hirr⟩
  · obtain ⟨e⟩ := h
    exact Or.inr (Or.inr (Or.inr ⟨⟨e⟩, K44_irrational_bounds hc (power_equivalent_of_iso e heq) hirr⟩))


open scoped Classical in
/-- An irrational sharp power with a core of order at most eight has an
    eight-vertex core in the appropriate open interval. The same coefficient
    is transferred exactly through leaf peeling. -/
theorem irrational_core_le_eight_has_interval {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hbip : G.IsBipartite) (S : Set V)
    (hS : LeafPeeling.IsTwoCore G S) (hcard : S.ncard ≤ 8)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) (hirr : Irrational a) :
    S.ncard = 8 ∧ SevenIntervalException (G.induce S) a := by
  obtain ⟨h8, hseven⟩ := irrational_core_le_eight_is_seven G hbip S hS hcard hc heq hirr
  have ha : 1 < a := by
    apply lt_of_le_of_ne (Erdos713Exceptional.positive_power_exponent_at_least_one G hc heq)
    intro h
    exact hirr ⟨1, by simpa using h⟩
  have hcore : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (G.induce S) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (LeafPeeling.two_core_power_iff G S hS ha (ne_of_gt hc)).mp heq
  exact ⟨h8, seven_exception_intervals (G.induce S) hseven hc hcore hirr⟩

open scoped Classical in
/-- Universal failure reduction with certified interval information. A
    counterexample must have a unique core of order at least nine, or one
    of the seven explicitly named cores with its stated open interval.
    This does not assert the existence of any counterexample. -/
theorem not_rationalityStatement_implies_interval_core_reduction
    (h : ¬ Erdos713Research.RationalityStatement) :
    ∃ (q : ℕ) (G : SimpleGraph (Fin q)) (a c : ℝ),
      8 ≤ q ∧ G.IsBipartite ∧ 2 ≤ G.edgeFinset.card ∧
      a ∈ Set.Ico 1 2 ∧ 0 < c ∧
      IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) ∧ Irrational a ∧
      ∃! S : Set (Fin q), LeafPeeling.IsTwoCore G S ∧ (G.induce S).IsBipartite ∧
        8 ≤ S.ncard ∧ (∀ s t : Set S, (G.induce S).IsBipartiteWith s t →
          4 ≤ s.ncard ∧ 4 ≤ t.ncard) ∧
        (9 ≤ S.ncard ∨ (S.ncard = 8 ∧ SevenIntervalException (G.induce S) a)) := by
  obtain ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, hS, _⟩ :=
    Erdos713ThreeSideMain.not_rationalityStatement_implies_large_sides_witness h
  refine ⟨q, G, a, c, hq, hbip, hedges, ha, hc, heq, hirr, S, ?_, ?_⟩
  · refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, ?_⟩
    by_cases h9 : 9 ≤ S.ncard
    · exact Or.inl h9
    · exact Or.inr (irrational_core_le_eight_has_interval G hbip S hS.1 (by omega) hc heq hirr)
  · intro T hT
    exact hT.1.unique hS.1

#print axioms matrix_exceptional_upper
#print axioms C8_upper
#print axioms Theta333_upper
#print axioms JoinC6_upper
#print axioms Cube_upper
#print axioms K44_upper
#print axioms cycle6_contained_Theta333
#print axioms four_cycles_in_middle
#print axioms K33_contained_K44
#print axioms exponent_ge_four_thirds_of_contains_C6
#print axioms exponent_ge_five_thirds_of_contains_K33
#print axioms C8_irrational_bounds
#print axioms Theta333_irrational_bounds
#print axioms K44_irrational_bounds
#print axioms seven_exception_intervals
#print axioms irrational_core_le_eight_has_interval
#print axioms not_rationalityStatement_implies_interval_core_reduction
end Erdos713EightCore
