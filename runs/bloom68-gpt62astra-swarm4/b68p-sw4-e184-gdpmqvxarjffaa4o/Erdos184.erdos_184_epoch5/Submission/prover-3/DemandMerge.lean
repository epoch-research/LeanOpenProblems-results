import Submission.DemandFinish
import Submission.Dyadic

/-! Glue a paid family to a partition on edges that avoid the reserve. The merged family
covers the required edges; it need not equal them, since a routed cycle can use reserve edges. -/

open Finset SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*} [Fintype V]

/-- A certificate for an explicit family `T` of at most `b` disjoint good pieces in `G`.
Only the edges in `required` have to be covered. -/
structure ReqFamily (G : SimpleGraph V) (required : Finset (Sym2 V))
    (T : Finset (Finset (Sym2 V))) (b : ℕ) : Prop where
  good : ∀ t ∈ T, Core.Good G t
  disj : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint s t
  /-- Coverage does not depend on which equality test the consumer uses for its `biUnion`. -/
  cover [DecidableEq (Sym2 V)] : required ⊆ T.biUnion id
  cost : T.card ≤ b

open scoped Classical in
/-- The coverage argument for `finish_small_reserve_family`, using the same classical `biUnion`
as that theorem even if the input partition used a different decidable equality. -/
theorem ReqFamily.coverOff {G : SimpleGraph V} {A : Finset (Sym2 V)}
    {T : Finset (Finset (Sym2 V))} {b : ℕ} (F : ReqFamily G A T b) {R : Finset V}
    (hc : ∀ ⦃u v⦄, G.Adj u v → u ∉ R → v ∉ R → s(u, v) ∈ A) :
    ∀ ⦃u v⦄, G.Adj u v → u ∉ R → v ∉ R → s(u, v) ∈ T.biUnion id :=
  fun {_ _} a hu hv ↦ F.cover (hc a hu hv)

namespace PaidFamily

variable {G M : SimpleGraph V} {E : Finset (Sym2 V)} {U : Finset V} (D : PaidFamily G E U)
variable [DecidableEq (Finset (Sym2 V))]

/-- Keep the actual routed cost before applying its uniform `33 * n` bound. -/
theorem withExtra_card_le (TM : Finset (Finset (Sym2 V))) :
    (TM ∪ D.parts).card ≤ D.parts.card + TM.card ∧
      D.parts.card + TM.card ≤ 33 * Fintype.card V + TM.card := by
  refine ⟨?_, Nat.add_le_add_right D.cost _⟩
  simpa only [Nat.add_comm] using card_union_le TM D.parts

variable [DecidableEq (Sym2 V)]

/-- The graph-free gluing step, when the additional pieces are already good in `G`. -/
theorem withExtraOfGood {A : Finset (Sym2 V)} (TM : Finset (Finset (Sym2 V)))
    (hgood : ∀ t ∈ TM, Core.Good G t)
    (hdis : ∀ s ∈ TM, ∀ t ∈ TM, s ≠ t → Disjoint s t)
    (hunion : TM.biUnion id = A) (hEA : Disjoint E A) (hAU : ∀ e ∈ A, ∀ x ∈ U, x ∉ e) :
    ReqFamily G (E ∪ A) (TM ∪ D.parts) (33 * Fintype.card V + TM.card) := by
  have cross {s t} (hs : s ∈ TM) (ht : t ∈ D.parts) : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro e hes het
    have heA : e ∈ A := hunion ▸ mem_biUnion.mpr ⟨s, hs, hes⟩
    have hextra := D.extra e
    simp only [mem_biUnion] at hextra
    rcases hextra ⟨t, ht, het⟩ with heE | ⟨x, hxU, hxe⟩
    · exact Finset.disjoint_left.mp hEA heE heA
    · exact hAU e heA x hxU hxe
  obtain ⟨hcard, hcost⟩ := D.withExtra_card_le TM
  refine ⟨?_, ?_, ?_, hcard.trans hcost⟩
  · intro t ht
    exact (mem_union.mp ht).elim (hgood t) (D.good t)
  · intro s hs t ht hne
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · exact hdis s hs t ht hne
    · exact cross hs ht
    · exact (cross ht hs).symm
    · exact D.disj s hs t ht hne
  · intro _ e he
    simp only [mem_union] at he
    simp only [mem_biUnion, mem_union]
    rcases he with he | he
    · have heD := D.cover he
      simp only [mem_biUnion] at heD
      obtain ⟨t, ht, het⟩ := heD
      exact ⟨t, Or.inr ht, het⟩
    · rw [← hunion] at he
      simp only [mem_biUnion] at he
      obtain ⟨t, ht, het⟩ := he
      exact ⟨t, Or.inl ht, het⟩

variable [Fintype M.edgeSet]

/-- Add a partition in a subgraph `M ≤ G`. Cycles lift along the inclusion without changing
edges. Neither input family is repacked: the certificate is for the literal union. -/
theorem withExtra (hMG : M ≤ G) (TM : Finset (Finset (Sym2 V)))
    (hgood : ∀ t ∈ TM, Core.Good M t)
    (hdis : ∀ s ∈ TM, ∀ t ∈ TM, s ≠ t → Disjoint s t)
    (hunion : TM.biUnion id = M.edgeFinset) (hEM : Disjoint E M.edgeFinset)
    (hMU : ∀ e ∈ M.edgeFinset, ∀ x ∈ U, x ∉ e) :
    ReqFamily G (E ∪ M.edgeFinset) (TM ∪ D.parts) (33 * Fintype.card V + TM.card) :=
  D.withExtraOfGood TM (fun t ht ↦ (hgood t ht).mono hMG) hdis hunion hEM hMU

/-- Use a `Core.Bound` directly (for example, the bound on the mutual bipartite graph). -/
theorem withBound (hMG : M ≤ G) {b : ℕ} (hM : Core.Bound M b)
    (hEM : Disjoint E M.edgeFinset) (hMU : ∀ e ∈ M.edgeFinset, ∀ x ∈ U, x ∉ e) :
    ∃ T : Finset (Finset (Sym2 V)), D.parts ⊆ T ∧
      ReqFamily G (E ∪ M.edgeFinset) T (33 * Fintype.card V + b) := by
  obtain ⟨TM, hg, hd, hu, hc⟩ := hM
  -- `Bound` uses classical equality and its own enumeration of `M.edgeSet`.
  have hu' : TM.biUnion id = M.edgeFinset := by
    ext e
    simpa only [mem_biUnion, mem_edgeFinset] using Finset.ext_iff.mp hu e
  have F := D.withExtra hMG TM hg hd hu' hEM hMU
  exact ⟨TM ∪ D.parts, subset_union_right,
    { F with cost := F.cost.trans (Nat.add_le_add_left hc _) }⟩

end PaidFamily
end Erdos184.Highmin
