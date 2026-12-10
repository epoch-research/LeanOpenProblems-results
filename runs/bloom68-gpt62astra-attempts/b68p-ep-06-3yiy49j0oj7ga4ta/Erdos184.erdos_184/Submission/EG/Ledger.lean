import Submission.EG.Tasks
import Submission.EG.DenseDefs
import Submission.EG.Router
import Submission.EG.LedgerRoute

/-! # Simultaneous execution of a local plan in a coloured reserve

The ledger routes request positions, including repeated requests and coincident
endpoints. Soundness of each task turns its base and connectors into a piece;
the union of all connector edges is the part of the reserve actually spent.
-/
namespace EG
open Filter

namespace Ledger

private def connectors (p : Paths) (t : Task) (i : Fin t.req.length) : List ℕ := p ⟨t, i⟩

private def extra (p : Paths) (t : Task) : Edges ℕ :=
  Finset.univ.biUnion fun i => pathEdges (connectors p t i)

variable {N : ℕ} {D : Finset Task} {U : Finset ℕ} {R : Edges ℕ} {col : ℕ → Fin 3} {p : Paths}

/-- Old and new interiors were separated symmetrically, and every interior,
including an early one, missed the endpoints of *all* requests in the task. -/
private theorem task_apart (hp : Routed N U R col (jobs D) p) {t : Task} (ht : t ∈ D) :
    t.apart (connectors p t) := by
  intro i j hij x hxi hs hd hxj
  have hki (k : Fin t.req.length) : (⟨t, k⟩ : Key) ∈ jobs D := mem_jobs.mpr ht
  have hi : x ∈ inner ⟨t, i⟩ (connectors p t i) := mem_inner.mpr ⟨hxi, hs, hd⟩
  have hends : x ∉ ends t := Finset.disjoint_left.mp (hp.entry _ (hki i)).noEnds hi
  have hs' : x ≠ (t.req.get j).src := fun h => hends (h ▸ src_mem_ends ⟨t, j⟩)
  have hd' : x ≠ (t.req.get j).dst := fun h => hends (h ▸ dst_mem_ends ⟨t, j⟩)
  have hj : x ∈ inner ⟨t, j⟩ (connectors p t j) := mem_inner.mpr ⟨hxj, hs', hd'⟩
  have hne : (⟨t, i⟩ : Key) ≠ ⟨t, j⟩ := fun h => hij (eq_of_heq (Sigma.mk.inj h).2)
  exact Finset.disjoint_left.mp ((hp.pair (hki i) (hki j) hne).2 rfl) hi hj

private theorem finish (hp : Routed N U R col (jobs D) p) (plan : LocalPlan D U col)
    (hBR : Disjoint (bases D) R) : ∃ F ⊆ R, Decomp (bases D ∪ F) D.card := by
  let res (t : Task) := t.result (connectors p t)
  have form (t : Task) : res t = t.base ∪ extra p t := rfl
  have key {t : Task} (ht : t ∈ D) (i : Fin t.req.length) : (⟨t, i⟩ : Key) ∈ jobs D := mem_jobs.mpr ht
  have baseSub {t : Task} (ht : t ∈ D) : t.base ⊆ bases D := Finset.subset_biUnion_of_mem Task.base ht
  have extraSub (t : Task) (ht : t ∈ D) : extra p t ⊆ R :=
    Finset.biUnion_subset_iff_forall_subset.mpr fun i _ => (hp.entry _ (key ht i)).reserve
  have piece (t : Task) (ht : t ∈ D) : Piece (res t) := plan.good t ht (connectors p t)
    (fun i => (hp.entry _ (key ht i)).fits) (task_apart hp ht)
    (fun i => hBR.symm.mono (hp.entry _ (key ht i)).reserve (baseSub ht))
  have dj {s t : Task} (hs : s ∈ D) (ht : t ∈ D) (hne : s ≠ t) : Disjoint (res s) (res t) := by
    rw [form, form, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨plan.dj hs ht hne, hBR.mono (baseSub hs) (extraSub t ht)⟩,
      hBR.symm.mono (extraSub s hs) (baseSub ht), ?_⟩
    apply (Finset.disjoint_biUnion_left ..).mpr
    intro i _
    apply (Finset.disjoint_biUnion_right ..).mpr
    intro j _
    exact (hp.pair (key hs i) (key ht j) (fun h => hne (congrArg Sigma.fst h))).1
  refine ⟨D.biUnion (extra p), Finset.biUnion_subset_iff_forall_subset.mpr extraSub,
    D.image res, ?_, ?_, ?_, Finset.card_image_le⟩
  · intro P hP
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hP
    exact piece t ht
  · intro P hP Q hQ hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hQ
    exact dj hs ht (fun h => hne (congrArg res h))
  · simp only [Finset.image_biUnion, id_eq, form, Finset.biUnion_union, bases]

end Ledger

/-- Execute all requests of an arbitrary local plan. Only edges in the
reserve are added; the resulting decomposition costs at most one piece per task. -/
theorem run_tasks : ∀ᶠ N : ℕ in atTop,
    ∀ (U : Finset ℕ) (R : Edges ℕ) (col : ℕ → Fin 3) (D : Finset Task),
      ColoredRouter N U R col → LocalPlan D U col → Disjoint (bases D) R →
      (calls D : ℝ) ≤ pw N 1570 → (∀ t ∈ D, (t.req.length : ℝ) ≤ pw N 720) →
      (∀ x, (load D x : ℝ) ≤ pw N 860) → (∀ t ∈ D, ∀ a ∈ t.req, (a.avoid.card : ℝ) ≤ pw N 800) →
      ∃ F ⊆ R, Decomp (bases D ∪ F) D.card := by
  filter_upwards [Ledger.eventually_margins] with N hm
  intro U R col D hr plan hd hc hw hl ha
  obtain ⟨p, hp⟩ := Ledger.route_all hm hr plan ⟨hc, hw, hl, ha⟩
  exact Ledger.finish hp plan hd

end EG
