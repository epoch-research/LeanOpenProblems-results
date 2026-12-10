import Submission.OnlinePairing.Cancellation

/-! # One complete online update, with exact disjoint edge accounting -/

namespace OnlinePairing

open SimpleGraph ColoredLift
open scoped Classical

set_option maxHeartbeats 1000000

variable {A W : Type*}

/-- Absolute cycle budget per right vertex. It does not depend on either side. -/
noncomputable def cycleBudget : ℕ :=
  max RainbowCliquePartition.threshold RainbowPartitionSampling.partCount

lemma threshold_le_budget : RainbowCliquePartition.threshold ≤ cycleBudget := le_max_left _ _
lemma partCount_le_budget : RainbowPartitionSampling.partCount ≤ cycleBudget := le_max_right _ _

/-- All residual edges have colors among the vertices already processed. -/
def UsesColors (H : SimpleGraph A) (c : Sym2 A → W) (s : Finset W) : Prop :=
  ∀ e ∈ H.edgeSet, c e ∈ s

lemma UsesColors.mono {H K : SimpleGraph A} {c : Sym2 A → W} {s : Finset W}
    (hu : UsesColors H c s) (hK : K ≤ H) : UsesColors K c s :=
  fun e he => hu e (SimpleGraph.edgeSet_mono hK he)

lemma UsesColors.fresh {H : SimpleGraph A} {c : Sym2 A → W} {s : Finset W}
    (hu : UsesColors H c s) {w : W} (hw : w ∉ s) : Fresh H c w := by
  intro e he hc
  exact hw (hc ▸ hu e he)

lemma UsesColors.recolor {H M : SimpleGraph A} {c : Sym2 A → W} {s : Finset W}
    (hu : UsesColors H c s) (w : W) :
    UsesColors (H ⊔ M) (OnlinePairing.recolor M c w) (insert w s) := by
  intro e he
  by_cases hm : e ∈ M.edgeSet
  · rw [recolor_new M c w hm]
    exact Finset.mem_insert_self _ _
  · have heH : e ∈ H.edgeSet := (SimpleGraph.edgeSet_sup H M ▸ he).resolve_right hm
    rw [OnlinePairing.recolor, if_neg hm]
    exact Finset.mem_insert_of_mem (hu e heH)

/-- Remove exactly `K` from the old representation and pay exactly the
incoming incidences in `T`. The complementary incidences remain available. -/
lemma split_ledger {H K : SimpleGraph A} {c : Sym2 A → W} {w : W}
    (hp : Proper H c) (hK : K ≤ H) (hf : Fresh H c w)
    (S T : Finset A) (hTS : T ⊆ S) :
    Disjoint (graph K c ⊔ star T w) (graph (H \ K) c ⊔ star (S \ T) w) ∧
      (graph K c ⊔ star T w) ⊔ (graph (H \ K) c ⊔ star (S \ T) w) =
        graph H c ⊔ star S w := by
  constructor
  · rw [disjoint_sup_left, disjoint_sup_right, disjoint_sup_right]
    refine ⟨⟨?_, graph_disjoint_star (hf.mono hK) (S \ T)⟩,
      ⟨(graph_disjoint_star (hf.mono sdiff_le) T).symm, ?_⟩⟩
    · exact ColoredLift.graph_disjoint hp hK sdiff_le disjoint_sdiff_self_right
    · exact star_disjoint Finset.sdiff_disjoint.symm w
  · have hOld : graph K c ⊔ graph (H \ K) c = graph H c := by
      rw [← graph_sup, sup_sdiff_cancel_right hK]
    have hNew : star T w ⊔ star (S \ T) w = star S w := by
      rw [← star_union, Finset.union_sdiff_of_subset hTS]
    calc
      (graph K c ⊔ star T w) ⊔ (graph (H \ K) c ⊔ star (S \ T) w) =
          (graph K c ⊔ graph (H \ K) c) ⊔ (star T w ⊔ star (S \ T) w) := by ac_rfl
      _ = graph H c ⊔ star S w := by rw [hOld, hNew]

/-- General online completion after specifying paid old edges and paid new
incidences. The remaining new incidences are stored using any freed matching. -/
lemma finish_step [Fintype A] [Fintype W]
    (H K M : SimpleGraph A) (c : Sym2 A → W) (s : Finset W) (w : W)
    (S T : Finset A) (hp : Proper H c) (hu : UsesColors H c s) (hw : w ∉ s)
    (hK : K ≤ H) (hTS : T ⊆ S) (hM : MatchingOn M (S \ T))
    (hd : Disjoint (H \ K) M) (hPaid : Paid (graph K c ⊔ star T w) cycleBudget) :
    ∃ (H' : SimpleGraph A) (c' : Sym2 A → W) (R : SimpleGraph (A ⊕ W)),
      Proper H' c' ∧ UsesColors H' c' (insert w s) ∧ Paid R cycleBudget ∧
      Disjoint R (graph H' c') ∧ R ⊔ graph H' c' = graph H c ⊔ star S w := by
  let H' := (H \ K) ⊔ M
  let c' := OnlinePairing.recolor M c w
  obtain ⟨hdisj, hcover⟩ := split_ledger hp hK (hu.fresh hw) S T hTS
  refine ⟨H', c', graph K c ⊔ star T w,
    proper_recolor (hp.mono sdiff_le) hM hd ((hu.fresh hw).mono sdiff_le),
    (hu.mono sdiff_le).recolor w, hPaid, ?_, ?_⟩
  · simpa only [H', c', graph_recolor hM hd] using hdisj
  · simpa only [H', c', graph_recolor hM hd] using hcover

/-- The complete even-neighbor online step. The small case cancels paired
old/new paths as four-cycles; the large case uses the bounded even rainbow
clique partition and reuses alternate freed pairs. -/
theorem even_step [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (s : Finset W) (w : W) (S : Finset A)
    (hp : Proper H c) (hu : UsesColors H c s) (hw : w ∉ s) (he : Even S.card) :
    ∃ (H' : SimpleGraph A) (c' : Sym2 A → W) (R : SimpleGraph (A ⊕ W)),
      Proper H' c' ∧ UsesColors H' c' (insert w s) ∧ Paid R cycleBudget ∧
      Disjoint R (graph H' c') ∧ R ⊔ graph H' c' = graph H c ⊔ star S w := by
  classical
  obtain ⟨T, M, hTS, hTe, hClique, hM, hMH⟩ := exists_complement_matching H S he
  by_cases hsmall : T.card < RainbowCliquePartition.threshold
  · obtain ⟨K, hKH, hKT⟩ := exists_matchingOn_clique H T hClique hTe
    have hd : Disjoint (H \ K) M := hMH.symm.mono_left sdiff_le
    have hPaid : Paid (graph K c ⊔ star T w) cycleBudget :=
      (matching_cancellation_half K c T w hKT ((hu.fresh hw).mono hKH)).mono
        ((Nat.div_le_self _ 2).trans (hsmall.le.trans threshold_le_budget))
    exact finish_step H K M c s w S T hp hu hw hKH hTS hM hd hPaid
  · obtain ⟨K, P, hKH, hPK, hPT, hPaid⟩ := clique_frees_matching H c hp T hClique hTe
      (Nat.le_of_not_gt hsmall)
    have hJ : MatchingOn (M ⊔ P) S := by
      have hs : (S \ T) ∪ T = S := Finset.sdiff_union_of_subset hTS
      rw [← hs]
      exact hM.sup hPT Finset.sdiff_disjoint
    have hd : Disjoint (H \ K) (M ⊔ P) := by
      rw [disjoint_sup_right]
      exact ⟨hMH.symm.mono_left sdiff_le, disjoint_sdiff_self_left.mono_right hPK⟩
    have hPaid' : Paid (graph K c ⊔ star (∅ : Finset A) w) cycleBudget := by
      simpa using hPaid.mono partCount_le_budget
    exact finish_step H K (M ⊔ P) c s w S ∅ hp hu hw hKH (Finset.empty_subset _)
      (by simpa using hJ) hd hPaid'

/-- Trim at most one neighbor to obtain even cardinality. -/
lemma exists_even_trim (S : Finset A) :
    ∃ E U : Finset A, Even E.card ∧ Disjoint E U ∧ E ∪ U = S ∧ U.card ≤ 1 := by
  classical
  by_cases he : Even S.card
  · exact ⟨S, ∅, he, by simp, by simp, by simp⟩
  · have hn : S.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at he
      exact he (by simp)
    obtain ⟨a, ha⟩ := hn
    refine ⟨S.erase a, {a}, ?_, ?_, ?_, by simp⟩
    · rw [Finset.card_erase_of_mem ha, Nat.even_iff]
      have hmod := Nat.not_even_iff.mp he
      omega
    · simp
    · ext b
      by_cases hba : b = a <;> simp [hba, ha]

lemma star_edgeSet (S : Finset A) (w : W) :
    (star S w).edgeSet = (fun a => s(Sum.inl a, Sum.inr w)) '' (S : Set A) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    cases x <;> cases y <;> simp [star, Set.mem_image, eq_comm]

lemma star_card_edges [Fintype A] [Fintype W] (S : Finset A) (w : W) :
    (star S w).edgeFinset.card = S.card := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, star_edgeSet,
    Set.ncard_image_of_injective]
  · simp
  · intro a b hab
    simpa [Sym2.eq_iff] using hab

lemma paid_star [Fintype A] [Fintype W] (S : Finset A) (w : W) : Paid (star S w) S.card := by
  simpa only [star_card_edges] using Paid.singleton_edges (star S w)

/-- The online update including the possible parity singleton. -/
theorem step [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (s : Finset W) (w : W) (S : Finset A)
    (hp : Proper H c) (hu : UsesColors H c s) (hw : w ∉ s) :
    ∃ (H' : SimpleGraph A) (c' : Sym2 A → W) (R : SimpleGraph (A ⊕ W)),
      Proper H' c' ∧ UsesColors H' c' (insert w s) ∧ Paid R (cycleBudget + 1) ∧
      Disjoint R (graph H' c') ∧ R ⊔ graph H' c' = graph H c ⊔ star S w := by
  classical
  obtain ⟨E, U, he, hEU, hES, hUc⟩ := exists_even_trim S
  obtain ⟨H', c', R, hp', hu', hPaid, hd, hcover⟩ := even_step H c s w E hp hu hw he
  have hUG : Disjoint (star U w) (graph H c ⊔ star E w) := by
    rw [disjoint_sup_right]
    exact ⟨(graph_disjoint_star (hu.fresh hw) U).symm, star_disjoint hEU.symm w⟩
  have hRle : R ≤ graph H c ⊔ star E w := by rw [← hcover]; exact le_sup_left
  have hLle : graph H' c' ≤ graph H c ⊔ star E w := by rw [← hcover]; exact le_sup_right
  refine ⟨H', c', R ⊔ star U w, hp', hu',
    hPaid.union ((paid_star U w).mono hUc) (hUG.mono_right hRle).symm,
    ?_, ?_⟩
  · rw [disjoint_sup_left]
    exact ⟨hd, hUG.mono_right hLle⟩
  · calc
      (R ⊔ star U w) ⊔ graph H' c' = (R ⊔ graph H' c') ⊔ star U w := by ac_rfl
      _ = (graph H c ⊔ star E w) ⊔ star U w := by rw [hcover]
      _ = graph H c ⊔ star S w := by rw [sup_assoc, ← star_union, hES]

end OnlinePairing
