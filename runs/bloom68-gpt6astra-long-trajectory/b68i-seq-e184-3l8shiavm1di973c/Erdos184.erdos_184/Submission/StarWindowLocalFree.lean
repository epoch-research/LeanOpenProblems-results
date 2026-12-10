import Submission.StarWindowLocalHP

/-!
# FREE erases abstract matching tokens, not ambient edges

The matching M in this file is only the HP input token pairing.  There is
NO assumption that a token is an edge or a path of the ambient graph.  The
output consists of actual two-spoke helper paths and actual closing bridges.
It partitions the terminal endpoints, is vertex-disjoint, and has exactly
those actual edges.  No token is counted as a physical edge or cycle.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalEdgeExpansion PhysicalPathCover
open scoped BigOperators Classical
noncomputable section
namespace StarWindowLocal
variable {V T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]
variable {G : SimpleGraph V} {M : Matching T} {A : T → U → Prop}

/-- Source paths are used solely to certify the distinct exposed labels.
They live in the abstract HP graph, not in the ambient physical graph. -/
def sourcePaths (s : State M A) : PathSystem s.graph s.representatives where
  path i := {
    first := .inl (s.componentLeft i.val)
    last := .inl (s.componentRight i.val)
    walk := s.componentWalk i.val
    simple := (s.componentWalk_spec i.val).1
    distinct := Sum.inl_injective.ne (s.component_ends i.val).1 }
  disjoint := fun _ _ h => s.chosen_component_disjoint h

variable (s : State M A) (f : Sum T U ↪ V)
variable {n : ℕ} (order : Fin (n + 1) ≃ s.representatives)

def leftLabel (i : Fin (n + 1)) : T := s.componentLeft (order i).val
def rightLabel (i : Fin (n + 1)) : T := s.componentRight (order i).val

def exposedEndpoint (i : Fin (n + 1)) (b : Bool) : V :=
  if b then f (.inl (rightLabel s order i)) else f (.inl (leftLabel s order i))

lemma exposedEndpoint_injective : Function.Injective
    (fun ib : Fin (n + 1) × Bool => exposedEndpoint s f order ib.1 ib.2) := by
  intro x y h
  apply ((sourcePaths s).reindex order order.injective).endpoint_injective
  apply f.injective
  change f (((sourcePaths s).reindex order order.injective).endpoint x.1 x.2) =
    f (((sourcePaths s).reindex order order.injective).endpoint y.1 y.2)
  simpa only [PathSystem.endpoint, PathSystem.reindex, sourcePaths, exposedEndpoint,
    leftLabel, rightLabel, apply_ite] using h

lemma exposed_left (i : Fin (n + 1)) : leftLabel s order i ∈ s.endpoints :=
  (s.component_ends _).2.1
lemma exposed_right (i : Fin (n + 1)) : rightLabel s order i ∈ s.endpoints :=
  (s.component_ends _).2.2

lemma exposed_complete (t : T) : t ∈ s.endpoints ↔
    ∃ i, t = leftLabel s order i ∨ t = rightLabel s order i := by
  rw [s.endpoint_iff_component_end]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨order.symm i, ?_⟩
    simpa only [leftLabel, rightLabel, order.apply_symm_apply] using hi
  · rintro ⟨i, hi⟩; exact ⟨order i, hi⟩

/-- Actual closing paths for a token HP state. Every branch label, including
unused helper labels, is excluded from their interiors. -/
structure FreeBridges where
  walk : (i : Fin (n + 1)) → G.Walk (f (.inl (rightLabel s order i)))
    (f (.inl (leftLabel s order (finRotate _ i))))
  simple : ∀ i, (walk i).IsPath
  length : ∀ i, 2 ≤ (walk i).length
  avoids : ∀ i x, f x ∉ PhysicalEdgeExpansion.interior (walk i)
  disjoint : Pairwise fun i j => Disjoint (PhysicalEdgeExpansion.interior (walk i))
    (PhysicalEdgeExpansion.interior (walk j))

namespace FreeBridges
variable {s f order} (B : FreeBridges (G := G) s f order)

lemma endpoints_ne (B : FreeBridges (G := G) s f order) (i : Fin (n + 1)) :
    f (.inl (rightLabel s order i)) ≠ f (.inl (leftLabel s order (finRotate _ i))) := by
  intro h
  have he : (i, true) = (finRotate (n + 1) i, false) := exposedEndpoint_injective s f order h
  exact Bool.noConfusion (congrArg Prod.snd he)

def path (i : Fin (n + 1)) : PositivePath G :=
  ⟨_, _, B.walk i, B.simple i, B.endpoints_ne i⟩

lemma branch_mem (i : Fin (n + 1)) (x : Sum T U) : f x ∈ (B.walk i).support ↔
    x = .inl (rightLabel s order i) ∨ x = .inl (leftLabel s order (finRotate _ i)) := by
  constructor
  · intro hx
    by_contra h
    push Not at h
    exact B.avoids i x ⟨hx, f.injective.ne h.1, f.injective.ne h.2⟩
  · rintro (rfl | rfl)
    · exact (B.walk i).start_mem_support
    · exact (B.walk i).end_mem_support

lemma paths_disjoint {i j : Fin (n + 1)} (hij : i ≠ j) :
    List.Disjoint (B.walk i).support (B.walk j).support := by
  intro v hv hw
  have hn (k l : Fin (n + 1)) (hkl : k ≠ l)
      (ht : v ∈ (B.walk l).support) :
      v ≠ f (.inl (rightLabel s order k)) ∧
        v ≠ f (.inl (leftLabel s order (finRotate _ k))) := by
    constructor
    · intro he
      rw [he] at ht
      rcases (B.branch_mem l (.inl (rightLabel s order k))).mp ht with h | h
      · have he' : (k, true) = (l, true) := exposedEndpoint_injective s f order (congrArg f h)
        exact hkl (congrArg Prod.fst he')
      · have he' : (k, true) = (finRotate (n + 1) l, false) := exposedEndpoint_injective s f order (congrArg f h)
        exact Bool.noConfusion (congrArg Prod.snd he')
    · intro he
      rw [he] at ht
      rcases (B.branch_mem l (.inl (leftLabel s order (finRotate _ k)))).mp ht with h | h
      · have he' : (finRotate (n + 1) k, false) = (l, true) := exposedEndpoint_injective s f order (congrArg f h)
        exact Bool.noConfusion (congrArg Prod.snd he')
      · have he' : (finRotate (n + 1) k, false) = (finRotate (n + 1) l, false) :=
          exposedEndpoint_injective s f order (congrArg f h)
        exact hkl ((finRotate (n + 1)).injective (congrArg Prod.fst he'))
  exact Set.disjoint_left.mp (B.disjoint hij) ⟨hv, (hn i j hij hw).1, (hn i j hij hw).2⟩
    ⟨hw, (hn j i hij.symm hv).1, (hn j i hij.symm hv).2⟩
end FreeBridges

/-- Select the two actual attachments of a used helper. -/
def helperPair (u : s.used) : T × T :=
  (Classical.choose (Finset.card_eq_two.mp (s.pair u.property)),
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp (s.pair u.property))))

lemma helperPair_spec (u : s.used) : (helperPair s u).1 ≠ (helperPair s u).2 ∧
    s.val u.val = {(helperPair s u).1, (helperPair s u).2} :=
  Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp (s.pair u.property)))

variable (spoke : ∀ t u, A t u → G.Adj (f (.inl t)) (f (.inr u)))

lemma helper_left_mem (u : s.used) : (helperPair s u).1 ∈ s.val u.val := by
  rw [(helperPair_spec s u).2]; simp
lemma helper_right_mem (u : s.used) : (helperPair s u).2 ∈ s.val u.val := by
  rw [(helperPair_spec s u).2]; simp

def helperWalk (u : s.used) : G.Walk (f (.inl (helperPair s u).1)) (f (.inl (helperPair s u).2)) :=
  .cons (spoke _ _ (s.property.incidence _ _ (helper_left_mem s u)))
    (.cons (spoke _ _ (s.property.incidence _ _ (helper_right_mem s u))).symm .nil)

lemma helperWalk_simple (u : s.used) : (helperWalk s f spoke u).IsPath := by
  rw [Walk.isPath_def]
  simp only [helperWalk, Walk.support_cons, Walk.support_nil, List.nodup_cons,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true, f.injective.eq_iff, Sum.inl.injEq, reduceCtorEq, false_or]
  simpa only [or_false] using (helperPair_spec s u).1

def helperPath (u : s.used) : PositivePath G := {
  first := f (.inl (helperPair s u).1)
  last := f (.inl (helperPair s u).2)
  walk := helperWalk s f spoke u
  simple := helperWalk_simple s f spoke u
  distinct := f.injective.ne (Sum.inl_injective.ne (helperPair_spec s u).1) }

lemma helperWalk_support (u : s.used) (v : V) : v ∈ (helperWalk s f spoke u).support ↔
    v = f (.inr u.val) ∨ ∃ t ∈ s.val u.val, v = f (.inl t) := by
  simp only [helperWalk, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
    (helperPair_spec s u).2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inr ⟨_, Or.inl rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, Or.inr rfl, h⟩
  · rintro (h | ⟨t, rfl | rfl, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

lemma helperWalk_edges (u : s.used) (e : Sym2 V) : e ∈ (helperWalk s f spoke u).edges ↔
    ∃ t ∈ s.val u.val, e = s(f (.inl t), f (.inr u.val)) := by
  simp only [helperWalk, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
    or_false, (helperPair_spec s u).2, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h.trans Sym2.eq_swap⟩
  · rintro ⟨t, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr (h.trans Sym2.eq_swap)

lemma helperPaths_disjoint {u v : s.used} (huv : u ≠ v) :
    List.Disjoint (helperWalk s f spoke u).support (helperWalk s f spoke v).support := by
  intro z hz hw
  rw [helperWalk_support] at hz hw
  rcases hz with rfl | ⟨t, ht, rfl⟩ <;> rcases hw with h | ⟨t', ht', h⟩
  · exact huv (Subtype.ext (Sum.inr_injective (f.injective h)))
  · cases f.injective h
  · cases f.injective h
  · have he := Sum.inl_injective (f.injective h)
    subst t'
    exact huv (Subtype.ext (s.property.disjoint t u.val v.val ht ht'))

variable (B : FreeBridges (G := G) s f order)

lemma helper_bridge_disjoint (u : s.used) (i : Fin (n + 1)) :
    List.Disjoint (helperWalk s f spoke u).support (B.walk i).support := by
  intro v hv hw
  rcases (helperWalk_support s f spoke u v).mp hv with rfl | ⟨t, ht, rfl⟩
  · rcases (B.branch_mem i (.inr u.val)).mp hw with h | h <;> cases h
  · rcases (B.branch_mem i (.inl t)).mp hw with h | h
    · have he := Sum.inl_injective h
      exact (mem_endpoints.mp (exposed_right s order i) u.val) (he ▸ ht)
    · have he := Sum.inl_injective h
      exact (mem_endpoints.mp (exposed_left s order (finRotate _ i)) u.val) (he ▸ ht)

/-- FREE's actual positive, pairwise vertex-disjoint reference paths. -/
def freeSystem : PathSystem G (s.used ⊕ Fin (n + 1)) where
  path := Sum.elim (helperPath s f spoke) B.path
  disjoint := by
    intro i j hij
    cases i with
    | inl u =>
      cases j with
      | inl v => exact helperPaths_disjoint s f spoke (fun h => hij (congrArg Sum.inl h))
      | inr j => exact helper_bridge_disjoint s f order spoke B u j
    | inr i =>
      cases j with
      | inl v => exact (helper_bridge_disjoint s f order spoke B v i).symm
      | inr j => exact B.paths_disjoint (fun h => hij (congrArg Sum.inr h))

/-- Tokens are absent: exactly selected ACTUAL spokes and closing edges remain. -/
theorem free_edges (e : Sym2 V) :
    (∃ i, e ∈ ((freeSystem s f order spoke B).path i).walk.edges) ↔
      (∃ t u, t ∈ s.val u ∧ e = s(f (.inl t), f (.inr u))) ∨
        ∃ i, e ∈ (B.walk i).edges := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | inl u =>
      obtain ⟨t, ht, he⟩ := (helperWalk_edges s f spoke u e).mp hi
      exact Or.inl ⟨t, u.val, ht, he⟩
    | inr i => exact Or.inr ⟨i, hi⟩
  · rintro (⟨t, u, ht, he⟩ | ⟨i, hi⟩)
    · exact ⟨.inl ⟨u, s.used_of_attachment ht⟩,
        (helperWalk_edges s f spoke _ e).mpr ⟨t, ht, he⟩⟩
    · exact ⟨.inr i, hi⟩

/-- Every original terminal is exactly an endpoint of one FREE path; no
ambient adjacency of an abstract matching token was used. -/
theorem free_terminal_endpoints (t : T) :
    ∃ i, f (.inl t) = ((freeSystem s f order spoke B).path i).first ∨
      f (.inl t) = ((freeSystem s f order spoke B).path i).last := by
  by_cases ht : t ∈ s.endpoints
  · obtain ⟨i, hi | hi⟩ := (exposed_complete s order t).mp ht
    · refine ⟨.inr ((finRotate (n + 1)).symm i), Or.inr ?_⟩
      change f (.inl t) = f (.inl (leftLabel s order (finRotate _ ((finRotate _).symm i))))
      rw [Equiv.apply_symm_apply, hi]
    · exact ⟨.inr i, Or.inl (congrArg (fun t => f (.inl t)) hi)⟩
  · obtain ⟨u, hu, _⟩ := s.nonendpoint_unique ht
    let u' : s.used := ⟨u, hu.1⟩
    have hm : t = (helperPair s u').1 ∨ t = (helperPair s u').2 := by
      have hm0 : t ∈ s.val u'.val := hu.2
      simpa only [(helperPair_spec s u').2, Finset.mem_insert, Finset.mem_singleton] using hm0
    refine ⟨.inl u', ?_⟩
    exact hm.imp (congrArg (fun t => f (.inl t))) (congrArg (fun t => f (.inl t)))

/-- The converse endpoint inclusion is literal, not merely a cardinality bound. -/
theorem free_endpoint_terminal (i : s.used ⊕ Fin (n + 1)) (b : Bool) :
    ∃ t : T, (freeSystem s f order spoke B).endpoint i b = f (.inl t) := by
  cases i <;> cases b <;> exact ⟨_, rfl⟩

/-- Full shadow avoidance follows from branch avoidance and the actual bridge
interior condition. Nothing is permanently deleted from the reference. -/
theorem free_avoids (D : Set V) (hbranch : ∀ x, f x ∉ D)
    (hbridge : ∀ i, Disjoint (PhysicalEdgeExpansion.interior (B.walk i)) D)
    (i : s.used ⊕ Fin (n + 1)) {v : V}
    (hv : v ∈ ((freeSystem s f order spoke B).path i).walk.support) : v ∉ D := by
  cases i with
  | inl u =>
    rcases (helperWalk_support s f spoke u v).mp hv with rfl | ⟨t, _, rfl⟩
    · exact hbranch _
    · exact hbranch _
  | inr i =>
    by_cases hx : v = f (.inl (rightLabel s order i))
    · rw [hx]; exact hbranch _
    by_cases hy : v = f (.inl (leftLabel s order (finRotate _ i)))
    · rw [hy]; exact hbranch _
    exact Set.disjoint_left.mp (hbridge i) ⟨hv, hx, hy⟩

end StarWindowLocal
