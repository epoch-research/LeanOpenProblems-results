import Submission.TerminalCleanup.Ledger
import Submission.RainbowPathLift

/-!
# Mixed-role terminal cleanup with an exact original-edge partition

First discard tokens with any label in the terminal range, at a cost of at
most `k * M` tokens. On the remaining graph, repeatedly extract and simply
lift a set-rainbow cycle of at least `M` auxiliary edges. The forest bound
controls the final sparse graph. Every split is reassembled using the exact
immutable footprint ledger; shared vertices and nonproper labels are allowed.
-/

set_option maxHeartbeats 2000000

namespace TerminalCleanup

open SimpleGraph LongRainbow

variable {A V : Type*} [Fintype A] [Fintype V]
  {H K : SimpleGraph A} {G : SimpleGraph V}
  {f : A → V} {L : Sym2 A → Finset V} {P : Sym2 A → Finset (Sym2 V)}

open scoped Classical in
omit [Fintype V] in
/-- Label class bounds survive arbitrary auxiliary edge deletion. -/
lemma label_class_mono {M : ℕ} (hK : K ≤ H)
    (hclass : ∀ x : V, (H.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M) :
    ∀ x : V, (K.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M := by
  intro x
  apply le_trans (Finset.card_le_card _) (hclass x)
  intro e he
  obtain ⟨he, hx⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨edgeFinset_mono hK he, hx⟩

namespace PathSystem

variable (S : PathSystem H G f L P)

open scoped Classical in
/-- On clean auxiliary edges the unrestricted path system satisfies the
terminal-avoidance condition needed for simple rainbow lifting. -/
def toRepresentation
    (havoid : ∀ e ∈ H.edgeSet, ∀ x ∈ L e, x ∉ Set.range f) :
    PathRepresentation H G f L where
  injective := S.injective
  path := S.path
  isPath := S.isPath
  internal_mem := S.internal_mem
  labels_avoid := havoid

open scoped Classical in
/-- Greedy cycle extraction on a clean family. This is a proved graph theorem,
not an abstract extraction hypothesis. Each lifted cycle consumes at least
`M` distinct auxiliary tokens and precisely their original resources. -/
theorem clean_hasDecomposition {ell s M : ℕ} (hM : 3 ≤ M)
    (hlen : ∀ {u v} (h : H.Adj u v), (S.path h).length ≤ ell)
    (hnonempty : ∀ e ∈ H.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ H.edgeFinset, (L e).card ≤ s)
    (hclass : ∀ x : V, (H.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M)
    (hP : H.edgeSet.PairwiseDisjoint P)
    (havoid : ∀ e ∈ H.edgeSet, ∀ x ∈ L e, x ∉ Set.range f) :
    ColoredLift.HasDecomposition (represented G H P)
      (H.edgeFinset.card / M + ell * (s + 1) * Fintype.card A * M) := by
  let B := ell * (s + 1) * Fintype.card A * M
  have hthreshold : (s * M + M - 3) * (Fintype.card A - 1) ≤
      (s + 1) * Fintype.card A * M := by
    calc
      (s * M + M - 3) * (Fintype.card A - 1) ≤ (s * M + M) * Fintype.card A :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = (s + 1) * Fintype.card A * M := by ring
  have aux : ∀ m (K : SimpleGraph A), K ≤ H → K.edgeFinset.card = m →
      ColoredLift.HasDecomposition (represented G K P) (K.edgeFinset.card / M + B) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro K hK hcount
      by_cases hsmall : K.edgeFinset.card ≤ (s * M + M - 3) * (Fintype.card A - 1)
      · apply (S.hasDecomposition_singletons hlen hK).mono
        have hsingle : ell * K.edgeFinset.card ≤ B := by
          calc
            ell * K.edgeFinset.card ≤ ell * ((s + 1) * Fintype.card A * M) :=
              Nat.mul_le_mul_left _ (hsmall.trans hthreshold)
            _ = B := by dsimp [B]; ring
        exact hsingle.trans (Nat.le_add_left B _)
      · obtain ⟨n, hn, hcycle⟩ := exists_long_set_rainbow_cycle K L hM
          (fun e he => hnonempty e (edgeFinset_mono hK he))
          (fun e he => hsize e (edgeFinset_mono hK he))
          (label_class_mono hK hclass) (lt_of_not_ge hsmall)
        obtain ⟨h3, q, hq, ha, hr⟩ := hcycle
        let R := (S.restrict hK).toRepresentation
          (fun e he x hx => havoid e (edgeSet_mono hK he) x hx)
        let C := cyclicSubgraph h3 q ha
        let Q := R.cyclicLiftSubgraph h3 q ha
        have hC : C.spanningCoe ≤ K := C.spanningCoe_le
        have hCcard : C.spanningCoe.edgeFinset.card = n := by
          rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
          change (cyclicSubgraph h3 q ha).edgeSet.ncard = n
          rw [cyclicSubgraph_edgeSet, Set.ncard_range_of_injective (cyclicEdge_injective h3 q hq)]
          simp
        have hfoot : ∀ i, (R.path (ha i)).edgeSet =
            (P s(q i, q (finRotate n i)) : Set (Sym2 V)) := by
          intro i
          exact S.footprint (hK (ha i))
        have hledger : (represented G C.spanningCoe P).edgeSet = Q.edgeSet := by
          rw [S.edgeSet_represented (hC.trans hK), Subgraph.edgeSet_spanningCoe]
          change (⋃ e ∈ (cyclicSubgraph h3 q ha).edgeSet, (P e : Set (Sym2 V))) =
            (R.cyclicLiftSubgraph h3 q ha).edgeSet
          rw [cyclicSubgraph_edgeSet, PathRepresentation.cyclicLiftSubgraph_edgeSet]
          simp only [hfoot]
          ext z
          simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
          aesop
        have dcycle : ColoredLift.HasDecomposition (represented G C.spanningCoe P) 1 :=
          hasDecomposition_of_cycle (R.cyclicLiftSubgraph_spec h3 q hq ha hr).1 hledger
        have hremove : (K \ C.spanningCoe).edgeFinset.card + n = K.edgeFinset.card := by
          rw [edgeFinset_sdiff, ← hCcard]
          exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hC)
        have hlt : (K \ C.spanningCoe).edgeFinset.card < m := by omega
        have drest := ih _ hlt (K \ C.spanningCoe) (sdiff_le.trans hK) (by simp only [edgeFinset_card_eq_ncard])
        have dall := dcycle.union drest (represented_mono hC) (represented_mono sdiff_le)
          (represented_disjoint hP (hC.trans hK) (sdiff_le.trans hK) disjoint_sdiff_self_right)
          (by rw [← represented_sup, sup_sdiff_cancel_right hC])
        apply dall.mono
        have hdiv : (K \ C.spanningCoe).edgeFinset.card / M + 1 ≤ K.edgeFinset.card / M := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr
          have hm := Nat.div_mul_le_self (K \ C.spanningCoe).edgeFinset.card M
          simp only [edgeFinset_card_eq_ncard] at hm hremove ⊢
          nlinarith
        simp only [edgeFinset_card_eq_ncard] at hdiv ⊢
        omega
  exact aux _ H le_rfl rfl

open scoped Classical in
/-- Full mixed-role terminal cleanup. No global separation of terminal and
internal roles is assumed. The output is an exact finite partition into
connected 2-regular subgraphs and singleton original edges. -/
theorem hasDecomposition {ell s M : ℕ} (hM : 3 ≤ M)
    (hlen : ∀ {u v} (h : H.Adj u v), (S.path h).length ≤ ell)
    (hnonempty : ∀ e ∈ H.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ H.edgeFinset, (L e).card ≤ s)
    (hclass : ∀ x : V, (H.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M)
    (hP : H.edgeSet.PairwiseDisjoint P) :
    ColoredLift.HasDecomposition (represented G H P)
      (H.edgeFinset.card / M + ell * (s + 2) * Fintype.card A * M) := by
  let K := clean H f L
  have hK : K ≤ H := clean_le
  have hPc : K.edgeSet.PairwiseDisjoint P := by
    intro e he d hd hne
    exact hP (edgeSet_mono hK he) (edgeSet_mono hK hd) hne
  have dc := (S.restrict hK).clean_hasDecomposition hM
    (fun h => hlen (hK h))
    (fun e he => hnonempty e (edgeFinset_mono hK he))
    (fun e he => hsize e (edgeFinset_mono hK he))
    (label_class_mono hK hclass) hPc
    (fun _ he _ hx => labels_avoid_clean he hx)
  have dd := S.hasDecomposition_singletons hlen (K := H \ K) sdiff_le
  have dall := dc.union dd (represented_mono hK) (represented_mono sdiff_le)
    (represented_disjoint hP hK sdiff_le disjoint_sdiff_self_right)
    (by rw [← represented_sup, sup_sdiff_cancel_right hK])
  apply dall.mono
  have hd : (H \ K).edgeFinset.card ≤ Fintype.card A * M := dirty_card_le hclass
  have hdiv : K.edgeFinset.card / M ≤ H.edgeFinset.card / M :=
    Nat.div_le_div_right (Finset.card_le_card (edgeFinset_mono hK))
  have hs := Nat.mul_le_mul_left ell hd
  simp only [edgeFinset_card_eq_ncard] at hs hdiv ⊢
  calc
    _ ≤ H.edgeSet.ncard / M + ell * (s + 1) * Fintype.card A * M +
        ell * (Fintype.card A * M) := Nat.add_le_add (Nat.add_le_add_right hdiv _) hs
    _ = H.edgeSet.ncard / M + ell * (s + 2) * Fintype.card A * M := by ring

open scoped Classical in
/-- Use the cleanup on any original graph identified with the exact resource
union. This is the adapter for an external resource ledger. -/
theorem hasDecomposition_of_edgeSet {ell s M : ℕ} (hM : 3 ≤ M)
    (hlen : ∀ {u v} (h : H.Adj u v), (S.path h).length ≤ ell)
    (hnonempty : ∀ e ∈ H.edgeFinset, (L e).Nonempty)
    (hsize : ∀ e ∈ H.edgeFinset, (L e).card ≤ s)
    (hclass : ∀ x : V, (H.edgeFinset.filter (fun e => x ∈ L e)).card ≤ M)
    (hP : H.edgeSet.PairwiseDisjoint P)
    (Q : SimpleGraph V) (hQ : Q.edgeSet = ⋃ e ∈ H.edgeSet, (P e : Set (Sym2 V))) :
    ColoredLift.HasDecomposition Q
      (H.edgeFinset.card / M + ell * (s + 2) * Fintype.card A * M) := by
  have he : represented G H P = Q := edgeSet_injective ((S.edgeSet_represented le_rfl).trans hQ.symm)
  rw [← he]
  exact S.hasDecomposition hM hlen hnonempty hsize hclass hP

end PathSystem

end TerminalCleanup
