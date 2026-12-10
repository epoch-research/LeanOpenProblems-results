import Submission.ProxyArc
import Submission.ProxyReady
import Submission.ProxyRepr

/-! # Which members of the quotient partition have to be routed -/

namespace EGProxy.Model
open SimpleGraph EGCyclePacking
open scoped Classical
universe u w
variable {V : Type u} {W : Type w} [Fintype V] [Fintype W] (M : Model V W)

noncomputable def blueprint {K : M.Q.Subgraph} (h : Good K) : M.Blueprint K :=
  Classical.choice <| by
    by_cases hv : none ∈ K.verts
    · rcases h with h | h
      · rcases M.arc_of_regular K h.1 (fun v ↦ by convert! h.2 v using 2) hv with ⟨d⟩
        exact ⟨.arc d⟩
      · exact M.blueprint_of_single K h
    · exact M.blueprint_of_avoids K hv h

structure Plan where
  pieces : Finset M.Q.Subgraph
  partition : IsDecomposition M.Q pieces
  bp : ∀ i : pieces, M.Blueprint i.1

lemma plan_of_bounded {a : ℕ} (h : Bounded M.Q a) : ∃ P : M.Plan, P.pieces.card ≤ a := by
  obtain ⟨D,hD,hd,hc⟩ := h
  exact ⟨⟨D,hd,fun i ↦ M.blueprint (hD _ i.2)⟩,hc⟩

def Blueprint.IsArc {K : M.Q.Subgraph} : M.Blueprint K → Prop
  | .done _ _ _ => False
  | .arc _ => True

def Blueprint.getArc {K : M.Q.Subgraph} (p : M.Blueprint K) : p.IsArc → M.Arc K :=
  match p with
  | .done _ _ _ => False.elim
  | .arc d => fun _ ↦ d

namespace Plan
variable {M} (P : M.Plan)
noncomputable def jobs : Finset P.pieces := Finset.univ.filter (fun i ↦ (P.bp i).IsArc)
abbrev Job := ↥P.jobs
lemma arc_mem (j : P.Job) : (P.bp j.1).IsArc := (Finset.mem_filter.mp j.property).2
noncomputable def data (j : P.Job) : M.Arc j.1.1 := Blueprint.getArc M (P.bp j.1) (P.arc_mem j)
noncomputable def src (j : P.Job) : V := M.port (P.data j).b
noncomputable def dst (j : P.Job) : V := M.port (P.data j).a
end Plan
end EGProxy.Model
