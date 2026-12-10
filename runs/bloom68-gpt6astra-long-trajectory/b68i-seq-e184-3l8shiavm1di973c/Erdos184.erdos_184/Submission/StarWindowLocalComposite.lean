import Submission.StarWindowLocalHP

/-!
# Mandatory physical path systems as the existing HP composite input

The terminal matching is computed from the two ends of each original path.
A helper embedding is required to avoid the WHOLE mandatory supports. The
constructed edge-path model contains the literal path or its reverse, never
an ambient edge pretending to be the endpoint matching token.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion PhysicalPathCover
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal.PathSystem
variable {V I U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
variable {G : SimpleGraph V} (P : PathSystem G I)

/-- Two abstract endpoint labels per actual mandatory path. -/
def matching (_P : PathSystem G I) : Matching (I × Bool) where
  mate t := (t.1, !t.2)
  involutive := by rintro ⟨i, b⟩; cases b <;> rfl
  fixedPointFree := by rintro ⟨i, b⟩ h; cases b <;> cases h

variable (helper : U ↪ V)
variable (hhelper : ∀ u i, helper u ∉ (P.path i).walk.support)

/-- The embedding adds real helper labels without identifying any old vertex. -/
def branchEmbedding : Sum (I × Bool) U ↪ V where
  toFun := Sum.elim (fun t => P.endpoint t.1 t.2) helper
  inj' := by
    intro x y h
    cases x with
    | inl t =>
      cases y with
      | inl s => exact congrArg Sum.inl (P.endpoint_injective h)
      | inr u =>
        change P.endpoint t.1 t.2 = helper u at h
        exact (hhelper u t.1 (h ▸ P.endpoint_mem t.1 t.2)).elim
    | inr u =>
      cases y with
      | inl t =>
        change helper u = P.endpoint t.1 t.2 at h
        exact (hhelper u t.1 (h.symm ▸ P.endpoint_mem t.1 t.2)).elim
      | inr v => exact congrArg Sum.inr (helper.injective h)

/-- A terminal chooses only the orientation of its complete original path. -/
def oriented : (t : I × Bool) →
    G.Walk (P.endpoint t.1 t.2) (P.endpoint (P.matching.mate t).1 (P.matching.mate t).2)
  | (i, false) => (P.path i).walk
  | (i, true) => (P.path i).walk.reverse

lemma oriented_simple (t : I × Bool) : (P.oriented t).IsPath := by
  rcases t with ⟨i, b⟩
  cases b
  · exact (P.path i).simple
  · exact (P.path i).simple.reverse

lemma oriented_support (t : I × Bool) (v : V) :
    v ∈ (P.oriented t).support ↔ v ∈ (P.path t.1).walk.support := by
  rcases t with ⟨i, b⟩
  cases b
  · exact Iff.rfl
  · change v ∈ (P.path i).walk.reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]

lemma oriented_edges (t : I × Bool) (e : Sym2 V) :
    e ∈ (P.oriented t).edges ↔ e ∈ (P.path t.1).walk.edges := by
  rcases t with ⟨i, b⟩
  cases b
  · exact Iff.rfl
  · change e ∈ (P.path i).walk.reverse.edges ↔ _
    rw [Walk.edges_reverse, List.mem_reverse]

/-- Construct the pre-existing HP physical model from genuine mandatory paths.
No chain cap, closing paths, cycle, or probability certificate is assumed. -/
def compositeFamily (A : (I × Bool) → U → Prop)
    (hspoke : ∀ t u, A t u → G.Adj (P.endpoint t.1 t.2) (helper u)) :
    CompositeFamily P.matching A G :=
  CompositeFamily.ofComposites (P.branchEmbedding helper hhelper) P.oriented P.oriented_simple
    (by
      rintro ⟨i, b⟩
      cases b
      · change (P.path i).walk.reverse.copy rfl rfl = (P.path i).walk.reverse
        rw [Walk.copy_rfl_rfl]
      · change (P.path i).walk.copy rfl rfl = (P.path i).walk.reverse.reverse
        rw [Walk.copy_rfl_rfl, Walk.reverse_reverse])
    (by
      intro t x hx
      cases x with
      | inl s =>
        have he : s.1 = t.1 := by
          by_contra hn
          exact P.disjoint hn (P.endpoint_mem s.1 s.2) ((P.oriented_support t _).mp hx)
        rcases t with ⟨i, b⟩
        rcases s with ⟨j, c⟩
        dsimp at he
        subst j
        cases b <;> cases c <;> simp [matching]
      | inr u => exact (hhelper u t.1 ((P.oriented_support t _).mp hx)).elim)
    (by
      intro t s hst hsm
      have hindex : t.1 ≠ s.1 := by
        intro he
        rcases t with ⟨i, b⟩
        rcases s with ⟨j, c⟩
        dsimp at he
        subst j
        cases b <;> cases c <;> simp_all [matching]
      exact Set.disjoint_left.mpr fun v hv hw =>
        P.disjoint hindex ((P.oriented_support t v).mp hv.1) ((P.oriented_support s v).mp hw.1))
    hspoke

/-- Exact physical input ownership after the endpoint matching is introduced.
Each undirected mandatory path has two orientations, not two edge copies. -/
theorem compositeFamily_edges (A : (I × Bool) → U → Prop)
    (hspoke : ∀ t u, A t u → G.Adj (P.endpoint t.1 t.2) (helper u)) (e : Sym2 V) :
    (∃ t, e ∈ ((P.compositeFamily helper hhelper A hspoke).composite t).edges) ↔
      ∃ i, e ∈ (P.path i).walk.edges := by
  have he (t : I × Bool) :
      e ∈ ((P.compositeFamily helper hhelper A hspoke).composite t).edges ↔
        e ∈ (P.path t.1).walk.edges := by
    change e ∈ ((P.oriented t).copy rfl rfl).edges ↔ _
    simpa only [Walk.copy_rfl_rfl] using P.oriented_edges t e
  simp_rw [he]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t.1, ht⟩
  · rintro ⟨i, hi⟩; exact ⟨(i, false), hi⟩
end StarWindowLocal.PathSystem
