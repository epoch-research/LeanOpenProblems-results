import Submission.Erdos548CriticalCore

/-!
A strengthened unrestricted reduction for Erdős--Sós.  Starting from any
finite graph of positive surplus 2e-rn, choose a smallest positive induced
vertex set, then delete edges until the surplus is exactly 1 or 2.  Every
proper vertex subset is non-positive, and every nonempty set has incident
surplus at least the *entire* remaining surplus.  Deleting edges preserves
non-embedding, so a hypothetical counterexample has such a sparse core.

The main selection lemma is stated even for finite hypergraphs.  This is a
reduction, not a proof of the tree-embedding conjecture.
-/

open SimpleGraph
open Erdos548CriticalCore

namespace Erdos548SparseCore

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A smallest positive-surplus induced subset; every proper subset is
    non-positive. -/
theorem exists_vertex_minimal_core (edges : Finset E) (vertices : E → Finset V)
    (hnonempty : ∀ e ∈ edges, (vertices e).Nonempty) (U : Finset V) (r : ℕ)
    (h : r * U.card < 2 * (induced edges vertices U).card) :
    ∃ W : Finset V, W ⊆ U ∧ W.Nonempty ∧
      r * W.card < 2 * (induced edges vertices W).card ∧
      ∀ S : Finset V, S ⊆ W → S ≠ W →
        2 * (induced edges vertices S).card ≤ r * S.card := by
  classical
  let candidates : Finset (Finset V) := U.powerset.filter
    (fun W => r * W.card < 2 * (induced edges vertices W).card)
  have hne : candidates.Nonempty := by
    refine ⟨U, ?_⟩
    simp [candidates, h]
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image candidates Finset.card hne
  have hWU : W ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
  have hWpos : r * W.card < 2 * (induced edges vertices W).card :=
    (Finset.mem_filter.mp hW).2
  have hWne : W.Nonempty := by
    by_contra hn
    have hWempty : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hEempty : induced edges vertices (∅ : Finset V) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heE, heSub⟩ := Finset.mem_filter.mp he
      obtain ⟨v, hv⟩ := hnonempty e heE
      have : v ∈ (∅ : Finset V) := heSub hv
      simp at this
    rw [hWempty, hEempty] at hWpos
    simp at hWpos
  refine ⟨W, hWU, hWne, hWpos, ?_⟩
  intro S hSW hSne
  have hsmall : S.card < W.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSW, hSne⟩)
  by_contra hn
  have hSpos : r * S.card < 2 * (induced edges vertices S).card := by omega
  have hScan : S ∈ candidates := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (hSW.trans hWU), hSpos⟩
  have hle := hmin S hScan
  omega

/-- One can additionally retain only floor(r|W|/2)+1 edges.  The inequalities
    avoid natural subtraction: the remaining surplus is 1 or 2. -/
theorem exists_trimmed_critical_core (edges : Finset E) (vertices : E → Finset V)
    (hnonempty : ∀ e ∈ edges, (vertices e).Nonempty) (U : Finset V) (r : ℕ)
    (h : r * U.card < 2 * (induced edges vertices U).card) :
    ∃ (W : Finset V) (F : Finset E), W ⊆ U ∧ W.Nonempty ∧
      F ⊆ induced edges vertices W ∧
      r * W.card < 2 * F.card ∧ 2 * F.card ≤ r * W.card + 2 ∧
      (∀ S : Finset V, S ⊆ W → S ≠ W →
        2 * (induced F vertices S).card ≤ r * S.card) ∧
      (∀ A : Finset V, A ⊆ W → A.Nonempty →
        r * W.card + 2 * (incident F vertices W A).card ≥
          2 * F.card + r * A.card) := by
  classical
  obtain ⟨W, hWU, hWne, hWpos, hminimal⟩ :=
    exists_vertex_minimal_core edges vertices hnonempty U r h
  let q := r * W.card / 2 + 1
  have hqle : q ≤ (induced edges vertices W).card := by
    dsimp [q]
    omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hqle
  have hFpos : r * W.card < 2 * F.card := by
    rw [hFcard]
    dsimp [q]
    omega
  have hFtop : 2 * F.card ≤ r * W.card + 2 := by
    rw [hFcard]
    dsimp [q]
    omega
  have hFedges : F ⊆ edges := by
    intro e he
    exact (Finset.mem_filter.mp (hFsub he)).1
  have hsmall : ∀ S : Finset V, S ⊆ W → S ≠ W →
      2 * (induced F vertices S).card ≤ r * S.card := by
    intro S hSW hSne
    have hsub : induced F vertices S ⊆ induced edges vertices S := by
      intro e he
      obtain ⟨heF, heS⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hFedges heF, heS⟩
    have hcard := Finset.card_le_card hsub
    have hprev := hminimal S hSW hSne
    omega
  have hFW : induced F vertices W = F := by
    apply Finset.filter_true_of_mem
    intro e he
    exact (Finset.mem_filter.mp (hFsub he)).2
  refine ⟨W, F, hWU, hWne, hFsub, hFpos, hFtop, hsmall, ?_⟩
  intro A hAW hAne
  have hSne : W \ A ≠ W := by
    intro heq
    obtain ⟨v, hv⟩ := hAne
    have hvW : v ∈ W := hAW hv
    have hvdiff : v ∈ W \ A := by rw [heq]; exact hvW
    exact (Finset.mem_sdiff.mp hvdiff).2 hv
  have hnotpos := hsmall (W \ A) Finset.sdiff_subset hSne
  have hcard : (W \ A).card + A.card = W.card := Finset.card_sdiff_add_card_eq_card hAW
  have hmul : r * (W \ A).card + r * A.card = r * W.card := by
    rw [← Nat.mul_add, hcard]
  have hsub : induced F vertices (W \ A) ⊆ induced F vertices W :=
    induced_mono F vertices Finset.sdiff_subset
  have hsum : (incident F vertices W A).card + (induced F vertices (W \ A)).card = F.card := by
    calc
      _ = (induced F vertices W).card := Finset.card_sdiff_add_card_eq_card hsub
      _ = F.card := congrArg Finset.card hFW
  omega

/-- Graph specialization: F is a subset of the original graph's edges. -/
theorem graph_has_trimmed_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (h : r * Fintype.card V < 2 * G.edgeFinset.card) :
    ∃ (W : Finset V) (F : Finset (Sym2 V)), W.Nonempty ∧
      F ⊆ induced G.edgeFinset Sym2.toFinset W ∧
      r * W.card < 2 * F.card ∧ 2 * F.card ≤ r * W.card + 2 ∧
      (∀ S : Finset V, S ⊆ W → S ≠ W →
        2 * (induced F Sym2.toFinset S).card ≤ r * S.card) ∧
      (∀ A : Finset V, A ⊆ W → A.Nonempty →
        r * W.card + 2 * (incident F Sym2.toFinset W A).card ≥
          2 * F.card + r * A.card) := by
  classical
  have hE : ∀ e ∈ G.edgeFinset, (Sym2.toFinset e).Nonempty := by
    intro e he
    exact Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty e)
  have hdense : r * (Finset.univ : Finset V).card <
      2 * (induced G.edgeFinset Sym2.toFinset Finset.univ).card := by
    simpa [induced] using h
  obtain ⟨W, F, _, hwne, hF, hpos, htop, hsmall, hinc⟩ :=
    exists_trimmed_critical_core G.edgeFinset Sym2.toFinset hE Finset.univ r hdense
  exact ⟨W, F, hwne, hF, hpos, htop, hsmall, hinc⟩

/-- If a dense graph omits a target, the trimmed graph on the selected vertex
    set still omits it.  No assumptions on the target are required. -/
theorem trimmed_counterexample_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Type*} (T : SimpleGraph X) (r : ℕ)
    (h : r * Fintype.card V < 2 * G.edgeFinset.card)
    (hfree : ¬ T.IsContained G) :
    ∃ (W : Finset V) (F : Finset (Sym2 V)), W.Nonempty ∧
      F ⊆ induced G.edgeFinset Sym2.toFinset W ∧
      r * W.card < 2 * F.card ∧ 2 * F.card ≤ r * W.card + 2 ∧
      (∀ S : Finset V, S ⊆ W → S ≠ W →
        2 * (induced F Sym2.toFinset S).card ≤ r * S.card) ∧
      (∀ A : Finset V, A ⊆ W → A.Nonempty →
        r * W.card + 2 * (incident F Sym2.toFinset W A).card ≥
          2 * F.card + r * A.card) ∧
      ¬ T.IsContained ((SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).induce (W : Set V)) := by
  classical
  obtain ⟨W, F, hne, hF, hpos, htop, hsmall, hinc⟩ := graph_has_trimmed_core G r h
  have hFedges : F ⊆ G.edgeFinset := by
    intro e he
    exact (Finset.mem_filter.mp (hF he)).1
  have hFset : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mp (hFedges he)
  have hle : SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) ≤ G := by
    simpa using SimpleGraph.fromEdgeSet_mono hFset
  refine ⟨W, F, hne, hF, hpos, htop, hsmall, hinc, ?_⟩
  intro hcopy
  apply hfree
  have hs : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).induce (W : Set V) ⊑
      SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) :=
    ⟨SimpleGraph.Copy.induce (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))) (W : Set V)⟩
  exact SimpleGraph.IsContained.trans (SimpleGraph.IsContained.trans hcopy hs)
    (SimpleGraph.IsContained.of_le hle)

/-- A vertex-minimal positive graph has an edge across every nontrivial
    partition of its vertices.  This is the finite cut characterization of
    connectedness, expressed directly in terms of the selected edge set. -/
theorem minimal_core_every_cut_crosses (F : Finset (Sym2 V)) (W : Finset V) (r : ℕ)
    (hpos : r * W.card < 2 * F.card)
    (hsmall : ∀ S : Finset V, S ⊆ W → S ≠ W →
      2 * (induced F Sym2.toFinset S).card ≤ r * S.card)
    (hinc : ∀ A : Finset V, A ⊆ W → A.Nonempty →
      r * W.card + 2 * (incident F Sym2.toFinset W A).card ≥
        2 * F.card + r * A.card)
    (A : Finset V) (hAW : A ⊆ W) (hne : A.Nonempty) (hproper : A ≠ W) :
    ∃ u ∈ A, ∃ v ∈ W \ A, s(u, v) ∈ F := by
  classical
  by_contra hn
  push Not at hn
  have heq : incident F Sym2.toFinset W A = induced F Sym2.toFinset A := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [incident, induced, Finset.mem_sdiff, Finset.mem_filter,
        Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      constructor
      · rintro ⟨⟨he, huW, hvW⟩, hnot⟩
        have hor : u ∈ A ∨ v ∈ A := by
          by_contra h
          push Not at h
          apply hnot
          exact ⟨he, ⟨huW, h.1⟩, ⟨hvW, h.2⟩⟩
        rcases hor with huA | hvA
        · have hvA : v ∈ A := by
            by_contra hvA
            exact hn u huA v (Finset.mem_sdiff.mpr ⟨hvW, hvA⟩) he
          exact ⟨he, huA, hvA⟩
        · have huA : u ∈ A := by
            by_contra huA
            have herev : s(v, u) ∈ F := by simpa only [Sym2.eq_swap] using he
            exact hn v hvA u (Finset.mem_sdiff.mpr ⟨huW, huA⟩) herev
          exact ⟨he, huA, hvA⟩
      · rintro ⟨he, huA, hvA⟩
        refine ⟨⟨he, hAW huA, hAW hvA⟩, ?_⟩
        rintro ⟨_, huDiff, _⟩
        exact huDiff.2 huA
  have h1 := hsmall A hAW hproper
  have h2 := hinc A hAW hne
  rw [heq] at h2
  omega

/-- The surplus of an edge-minimal core is determined by the parity of rn. -/
theorem surplus_parity (r n m : ℕ) (hpos : r * n < 2 * m)
    (hupper : 2 * m ≤ r * n + 2) :
    (r * n % 2 = 1 ∧ 2 * m = r * n + 1) ∨
      (r * n % 2 = 0 ∧ 2 * m = r * n + 2) := by
  omega

/-- The strengthened incident inequality gives a one-degree improvement in
    the even-product case: each singleton meets at least (r+2)/2 edges. -/
theorem even_surplus_singleton_bound (edges : Finset E) (vertices : E → Finset V)
    (W : Finset V) (r : ℕ) (v : V) (hv : v ∈ W)
    (hpos : r * W.card < 2 * edges.card)
    (hupper : 2 * edges.card ≤ r * W.card + 2)
    (heven : r * W.card % 2 = 0)
    (hinc : ∀ A : Finset V, A ⊆ W → A.Nonempty →
      r * W.card + 2 * (incident edges vertices W A).card ≥
        2 * edges.card + r * A.card) :
    r + 2 ≤ 2 * (incident edges vertices W {v}).card := by
  have h := hinc {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hpar := surplus_parity r W.card edges.card hpos hupper
  simp only [Finset.card_singleton, Nat.mul_one] at h
  omega

/-- The positive trimmed graph has enough vertices to host a (r+1)-edge tree. -/
theorem trimmed_core_order_large [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (F : Finset (Sym2 V)) (r : ℕ)
    (hF : F ⊆ induced G.edgeFinset Sym2.toFinset W)
    (hpos : r * W.card < 2 * F.card) : r + 2 ≤ W.card := by
  classical
  have hle := Finset.card_le_card hF
  have hW : r * W.card < 2 * (induced G.edgeFinset Sym2.toFinset W).card := by omega
  have heq : (induced G.edgeFinset Sym2.toFinset W).card =
      (G.induce (W : Set V)).edgeFinset.card := by
    exact card_filter_edgeFinset_toFinset_subset W
  have hdense : r * Fintype.card ↥(W : Set V) <
      2 * (G.induce (W : Set V)).edgeFinset.card := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset]
    rw [heq] at hW
    exact hW
  have hs := dense_graph_order_large (G.induce (W : Set V)) r hdense
  simpa using hs

/-- Direct form of the reduction under the specification's rational +1
    hypothesis.  In particular a counterexample can be assumed to have
    surplus 1 or 2, all proper induced subsets below threshold, and every
    nontrivial cut crossed. -/
theorem spec_counterexample_trimmed_core (n k : ℕ) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {X : Type*} (T : SimpleGraph X)
    (hG : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (hfree : ¬ T.IsContained G) :
    ∃ (W : Finset (Fin n)) (F : Finset (Sym2 (Fin n))),
      W.Nonempty ∧ k + 1 ≤ W.card ∧ F ⊆ induced G.edgeFinset Sym2.toFinset W ∧
      (k - 1) * W.card < 2 * F.card ∧ 2 * F.card ≤ (k - 1) * W.card + 2 ∧
      (∀ S : Finset (Fin n), S ⊆ W → S ≠ W →
        2 * (induced F Sym2.toFinset S).card ≤ (k - 1) * S.card) ∧
      (∀ A : Finset (Fin n), A ⊆ W → A.Nonempty →
        (k - 1) * W.card + 2 * (incident F Sym2.toFinset W A).card ≥
          2 * F.card + (k - 1) * A.card) ∧
      (∀ A : Finset (Fin n), A ⊆ W → A.Nonempty → A ≠ W →
        ∃ u ∈ A, ∃ v ∈ W \ A, s(u, v) ∈ F) ∧
      ¬ T.IsContained ((SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce
        (W : Set (Fin n))) := by
  classical
  have hsub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  have hq : ((k - 1 : ℕ) : ℚ) * n < 2 * (G.edgeSet.ncard : ℚ) := by
    rw [hsub]
    linarith
  have hnat : (k - 1) * n < 2 * G.edgeSet.ncard := by exact_mod_cast hq
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hdense : (k - 1) * Fintype.card (Fin n) < 2 * G.edgeFinset.card := by
    simpa [hcard] using hnat
  obtain ⟨W, F, hne, hF, hpos, htop, hsmall, hinc, hfreeCore⟩ :=
    trimmed_counterexample_core G T (k - 1) hdense hfree
  have hs := trimmed_core_order_large G W F (k - 1) hF hpos
  refine ⟨W, F, hne, ?_, hF, hpos, htop, hsmall, hinc, ?_, hfreeCore⟩
  · omega
  · intro A hAW hAne hAproper
    exact minimal_core_every_cut_crosses F W (k - 1) hpos hsmall hinc A hAW hAne hAproper

/-- The remaining embedding problem on the selected sparse critical cores.
    This is an explicit unproved principle, not an axiom or claimed theorem. -/
noncomputable def SparseCoreEmbeddingPrinciple : Prop := by
  classical
  exact ∀ (n k : ℕ), 1 ≤ k → ∀ (G : SimpleGraph (Fin n))
    (T : SimpleGraph (Fin (k + 1))), T.IsTree →
    ∀ (W : Finset (Fin n)) (F : Finset (Sym2 (Fin n))),
      W.Nonempty → k + 1 ≤ W.card → F ⊆ induced G.edgeFinset Sym2.toFinset W →
      (k - 1) * W.card < 2 * F.card → 2 * F.card ≤ (k - 1) * W.card + 2 →
      (∀ S : Finset (Fin n), S ⊆ W → S ≠ W →
        2 * (induced F Sym2.toFinset S).card ≤ (k - 1) * S.card) →
      (∀ A : Finset (Fin n), A ⊆ W → A.Nonempty →
        (k - 1) * W.card + 2 * (incident F Sym2.toFinset W A).card ≥
          2 * F.card + (k - 1) * A.card) →
      (∀ A : Finset (Fin n), A ⊆ W → A.Nonempty → A ≠ W →
        ∃ u ∈ A, ∃ v ∈ W \ A, s(u, v) ∈ F) →
      T.IsContained ((SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).induce
        (W : Set (Fin n)))

/-- It suffices to settle the explicitly stated sparse-core embedding
    principle.  This theorem does not assert the principle itself. -/
theorem sparse_core_principle_implies_original (hcore : SparseCoreEmbeddingPrinciple) :
    ∀ (n k : ℕ), k + 1 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ) →
      ∀ (T : SimpleGraph (Fin (k + 1))), T.IsTree → T.IsContained G := by
  classical
  intro n k hkn G hG T hT
  by_cases hzero : k = 0
  · subst k
    change SimpleGraph (Fin 1) at T
    change 1 ≤ n at hkn
    have heq : T = ⊥ := Subsingleton.elim _ _
    rw [heq, bot_isContained_iff_card_le]
    simpa using hkn
  · have hk : 1 ≤ k := by omega
    by_contra hfree
    obtain ⟨W, F, hne, hsize, hF, hpos, htop, hsmall, hinc, hcuts, hfreeCore⟩ :=
      spec_counterexample_trimmed_core n k hk G T hG hfree
    apply hfreeCore
    exact hcore n k hk G T hT W F hne hsize hF hpos htop hsmall hinc hcuts

#print axioms sparse_core_principle_implies_original
#print axioms spec_counterexample_trimmed_core
#print axioms exists_vertex_minimal_core
#print axioms exists_trimmed_critical_core
#print axioms graph_has_trimmed_core
#print axioms trimmed_counterexample_core
#print axioms minimal_core_every_cut_crosses
#print axioms surplus_parity
#print axioms even_surplus_singleton_bound
#print axioms trimmed_core_order_large

end Erdos548SparseCore
