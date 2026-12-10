import Submission.KernelLemmas
import Submission.SparseBranch

/-!
# Reduction of the cycle decomposition bound to the dense step

`DenseHL` asks only for the inductive step above the sparse density threshold. Its recursive
hypotheses are on strictly smaller supports in the *same* vertex type, and all use the same
multiplier `C`. The sparse step is a theorem; bounded orders are paid by single edges.
`phiBudget_two_children` and `Part.add_two_children` provide the payment rule for a dense
step which saves a quarter of an order parameter across two children.
-/

namespace EG

universe u

/-- The remaining dense step. The dense theorem may specify its own lower bounds on the
multiplier and on the order, but must work uniformly beyond them. -/
def DenseHL (K0 : ℝ) (N0 : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V)),
    On S E → N0 ≤ S.card → (S.card : ℝ) ^ 2 / (Real.log S.card) ^ 16 < (E.card : ℝ) →
    ∀ C : ℝ, K0 ≤ C →
      (∀ (T : Finset V) (F : Finset (Sym2 V)), T.card < S.card → On T F →
        Part F.val (phiBudget C T.card)) → Part E.val (phiBudget C S.card)

/-- The deficit `s / 4` pays `K * s` pieces whenever `8 * K ≤ C`. All vertex inequalities
are real inequalities: no truncated subtraction, division, or per-child rounding is needed. -/
theorem phiBudget_two_children {n mQ mB a : ℕ} {K C s : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hK : 8 * K ≤ C)
    (hsize : (mQ : ℝ) + mB ≤ n - s / 4) (hcost : (a : ℝ) ≤ K * s) :
    phiBudget C mQ + phiBudget C mB + a ≤ phiBudget C n := by
  have hsum : (([mQ, mB].sum : ℕ) : ℝ) + s / 4 ≤ n := by
    simpa using (le_sub_iff_add_le.mp hsize)
  have hpay : (a : ℝ) ≤ C * (s / 4) / 2 := by
    linarith only [hcost, mul_le_mul_of_nonneg_right hK hs]
  simpa using phiBudget_dense_real hC (by positivity : 0 ≤ s / 4) hsum hpay

/-- Glue a paid partition to the two child partitions and charge everything to the parent.
For a quotient step the caller can use this after lifting the quotient partition. -/
theorem Part.add_two_children {V : Type*} {Q B A : Multiset (Sym2 V)} {n mQ mB a : ℕ}
    {K C s : ℝ} (hQ : Part Q (phiBudget C mQ)) (hB : Part B (phiBudget C mB)) (hA : Part A a)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hK : 8 * K ≤ C)
    (hsize : (mQ : ℝ) + mB ≤ n - s / 4) (hcost : (a : ℝ) ≤ K * s) :
    Part (Q + B + A) (phiBudget C n) :=
  ((hQ.add hB).add hA).mono (phiBudget_two_children hC hs hK hsize hcost)

/-- Bounding unoriented edges by ordered pairs avoids any division or special case at zero. -/
theorem On.card_edges_le_sq {V : Type*} {S : Finset V} {E : Finset (Sym2 V)} (h : On S E) :
    E.card ≤ S.card ^ 2 := by
  classical
  calc
    E.card ≤ S.sym2.card := Finset.card_le_card fun e he ↦ Finset.mem_sym2_iff.mpr (h e he).2
    _ ≤ S.card ^ 2 := by
      rw [Finset.sym2_eq_image, pow_two, ← Finset.card_product]
      exact Finset.card_image_le

/-- A single, integral multiplier suffices at every node of the strong induction. -/
theorem exists_phiRow_of_dense {K0 : ℝ} {N0 : ℕ} (dense : DenseHL.{u} K0 N0) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (S : Finset V) (E : Finset (Sym2 V)),
      On S E → Part E.val (phiBudget C S.card) := by
  obtain ⟨Ns, hNs⟩ := exists_sparseBudget_cutoff
  let N := max N0 Ns
  obtain ⟨C, hK, h1, hbase⟩ : ∃ C : ℕ, K0 ≤ (C : ℝ) ∧ 1 ≤ (C : ℝ) ∧ 2 * (N : ℝ) ≤ C := by
    simpa only [max_le_iff] using exists_nat_ge (max K0 (max 1 (2 * (N : ℝ))))
  refine ⟨C, ?_⟩
  intro V _ _
  suffices all : ∀ n (S : Finset V) (E : Finset (Sym2 V)), S.card = n → On S E →
      Part E.val (phiBudget C S.card) from fun S E ↦ all S.card S E rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro S E rfl hOn
    by_cases hsmall : S.card ≤ N
    · have hn : 2 * (S.card : ℝ) ≤ C := by
        linarith only [(Nat.cast_le.mpr hsmall : (S.card : ℝ) ≤ N), hbase]
      exact (Part.allSingles E (fun e he ↦ (hOn e he).1)).mono
        (hOn.card_edges_le_sq.trans (sq_le_phiBudget hn))
    · have hlarge : N ≤ S.card := (lt_of_not_ge hsmall).le
      have smaller (T : Finset V) (F : Finset (Sym2 V)) (hlt : T.card < S.card) (hTF : On T F) :
          Part F.val (phiBudget C T.card) := ih T.card hlt T F rfl hTF
      by_cases hs : (E.card : ℝ) ≤ (S.card : ℝ) ^ 2 / (Real.log S.card) ^ 16
      · exact sparse_branch h1 (hNs _ ((le_max_right N0 Ns).trans hlarge)) hOn hs smaller
      · exact dense S E hOn ((le_max_left N0 Ns).trans hlarge) (lt_of_not_ge hs) C hK smaller

open Filter SimpleGraph
open scoped Classical in
/-- From one uniform dense-step assumption, obtain the literal big-O decomposition bound for
finite simple graphs. The graph predicate here reduces to the one in the problem statement. -/
theorem erdos_of_dense (h : ∃ (K0 : ℝ) (N0 : ℕ), DenseHL.{u} K0 N0) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, CycleOrEdge H.coe) ∧
        G.IsDecomposition D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨K0, N0, dense⟩ := h
  obtain ⟨C, row⟩ := exists_phiRow_of_dense dense
  exact erdosBound_of_row C fun S E hOn ↦ (row S E hOn).mono (phiBudget_le_mul C S.card)

end EG
