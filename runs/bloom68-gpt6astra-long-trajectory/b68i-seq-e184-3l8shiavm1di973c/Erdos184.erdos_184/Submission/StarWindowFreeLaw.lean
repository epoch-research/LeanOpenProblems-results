import Submission.StarWindowFreeLawFinite
import Submission.StarWindowParityColorTerminals

/-!
# Unconditional local FREE existence

Evenness is used ONLY to create an abstract token matching. The tokens are
never embedded as ambient edges. Actual reference paths and their full
pre-HP marginals are constructed from the local graph/numeric contract.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowFreeLaw
open SimpleGraph StarWindowRouting StarWindowLocal StarWindowBridge StarWindowInduced
open PhysicalPathCover FiniteLaw
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable {Q : Reservoirs R J T D d g} {e : E ≃ Vertex T} {M : Matching E}

/-- The physical output forgets only its internal HP/history witnesses. -/
def outcome (L : HPLaw (k := k) Q e M) (h : LocalData R J T D N d gamma g k)
    (z : L.Realization h) : FreeOutcome R :=
  finitePaths (weaken (L.paths h z) (show R \ J ≤ R from fun _ _ h => h.1))

lemma outcome_valid (L : HPLaw (k := k) Q e M) (h : LocalData R J T D N d gamma g k)
    (z : L.Realization h) : FreeValid (J := J) T D (outcome L h z) := by
  apply finitePaths_valid
  · exact L.paths_endpoints h z
  · intro i v hv
    exact L.paths_avoid h z i (by simpa only [weaken, Walk.support_mapLe_eq_support] using hv)
  · intro i a b he
    have hh : s(a,b) ∈ ((L.paths h z).path i).walk.edges := by
      simpa only [weaken, Walk.edges_mapLe_eq_edges] using he
    exact (((L.paths h z).path i).walk.adj_of_mem_edges hh).2

lemma outcome_edges (L : HPLaw (k := k) Q e M) (h : LocalData R J T D N d gamma g k)
    (z : L.Realization h) (a b : V) :
    (∃ p ∈ outcome L h z, s(a,b) ∈ p.2.2.val.edges) ↔ (L.connectorGraph z.val).Adj a b := by
  rw [outcome, finitePaths_edges]
  simpa only [weaken, Walk.edges_mapLe_eq_edges, HPLaw.connectorGraph] using L.paths_edges h z a b

/-- This constructor receives NO law, bridge schedule, or geometric solution. -/
def fromMatching (h : LocalData R J T D N d gamma g k) (M : Matching E)
    (e : E ≃ Vertex T) : FreeLawAPI (R := R) (J := J) T D N d g k := by
  let Q := reservoirs h
  let L := hpLaw Q e M h
  refine {
    law := (L.physicalLaw h).map (outcome L h)
    supported := ?_
    marginal := ?_ }
  · intro o ho
    obtain ⟨z, rfl, _⟩ := (L.physicalLaw h).map_pos_iff (outcome L h) o |>.mp ho
    exact outcome_valid L h z
  · intro a b _
    rw [prob_map]
    have he : (fun z => ∃ p ∈ outcome L h z, s(a,b) ∈ p.2.2.val.edges) =
        (fun z => (L.connectorGraph z.val).Adj a b) := funext fun z => propext (outcome_edges L h z a b)
    rw [he]
    exact L.physical_marginal h a b

/-- Empty terminal sets consume nothing, without even invoking the HP theorem. -/
def emptyLaw (hT : T = ∅) : FreeLawAPI (R := R) (J := J) T D N d g k where
  law := Distribution.pointMass ∅
  supported := by
    intro o ho
    have he : o = ∅ := by
      by_contra hn
      simp only [Distribution.pointMass, if_neg hn] at ho
      exact (lt_irrefl _ ho)
    subst o
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [hT]
    · simp
    · simp
  marginal := by
    intro a b _
    simpa only [Distribution.prob_pointMass, Finset.notMem_empty, false_and,
      exists_false, if_false] using edgeRate_nonneg R T N d g k a b

/-- The full FREE kernel, with abstract even tokens erased before output. -/
def freeLaw (h : LocalData R J T D N d gamma g k) (heven : Even T.card) :
    FreeLawAPI (R := R) (J := J) T D N d g k := by
  by_cases ht : T.Nonempty
  · letI : Nonempty (Vertex T) := Finset.nonempty_coe_sort.mpr ht
    let M : Matching (Vertex T) := StarWindowParityColor.tokenMatching (by
      simpa only [Fintype.card_coe] using heven)
    exact fromMatching h M (Equiv.refl (Vertex T))
  · exact emptyLaw (Finset.not_nonempty_iff_eq_empty.mp ht)

/-- Unconditional at the LOCAL contract: only graph/numeric data and even T. -/
theorem exists_free_law (h : LocalData R J T D N d gamma g k) (heven : Even T.card) :
    Nonempty (FreeLawAPI (R := R) (J := J) T D N d g k) := ⟨freeLaw h heven⟩

/-- Expanded finite-law statement for consumers not using the API structure. -/
theorem exists_actual_path_matching_law (h : LocalData R J T D N d gamma g k)
    (heven : Even T.card) :
    ∃ μ : Distribution (FreeOutcome R),
      (∀ o, 0 < μ.weight o → FreeValid (J := J) T D o) ∧
      ∀ a b, R.Adj a b → μ.prob (fun o => ∃ p ∈ o, s(a,b) ∈ p.2.2.val.edges) ≤
        edgeRate R T N d g k a b :=
  ⟨(freeLaw h heven).law, (freeLaw h heven).supported, (freeLaw h heven).marginal⟩

end StarWindowFreeLaw
