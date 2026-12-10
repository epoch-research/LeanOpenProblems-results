import Submission.CoronaFrontierRestoration

/-!
# Actual corona parent reconstruction

This module discharges the one-input assembly certificate from literal target
positions. The input interiors and the selected new core form a disjoint
partition of the parent's nonroots. All other old roots are retained; y alone
is consumed. The source frame retains folded root outputs, not old B witnesses
as parent interiors.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree RootedPacking
variable {A B : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- Parent nonroots partitioned into the selected core K and the old N. -/
def parentVertex (N K : Finset (A ⊕ B)) : C.Root (N ∪ K) ⊕ (K ⊕ N) → C.Root (N ∪ K) ⊕ ↥(N ∪ K : Finset (A ⊕ B))
  | .inl r => .inl r
  | .inr (.inl u) => .inr ⟨u.val, Finset.mem_union_right _ u.property⟩
  | .inr (.inr u) => .inr ⟨u.val, Finset.mem_union_left _ u.property⟩

lemma parentVertex_injective {N K : Finset (A ⊕ B)} (hd : Disjoint N K) :
    Function.Injective (C.parentVertex N K) := by
  rintro (r | u | n) (r' | v | n') he
  · exact congrArg Sum.inl (Sum.inl_injective he)
  · cases he
  · cases he
  · cases he
  · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (congrArg (fun z : (N ∪ K : Finset (A ⊕ B)) => z.val) (Sum.inr_injective he)))
  · have hv := congrArg (fun z : (N ∪ K : Finset (A ⊕ B)) => z.val) (Sum.inr_injective he)
    exact (Finset.disjoint_left.mp hd n'.property (hv ▸ u.property)).elim
  · cases he
  · have hv := congrArg (fun z : (N ∪ K : Finset (A ⊕ B)) => z.val) (Sum.inr_injective he)
    exact (Finset.disjoint_left.mp hd n.property (hv.symm ▸ v.property)).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (congrArg (fun z : (N ∪ K : Finset (A ⊕ B)) => z.val) (Sum.inr_injective he)))

lemma parentVertex_surjective (N K : Finset (A ⊕ B)) : Function.Surjective (C.parentVertex N K) := by
  rintro (r | u)
  · exact ⟨.inl r,rfl⟩
  · rcases Finset.mem_union.mp u.property with hu | hu
    · exact ⟨.inr (.inr ⟨u.val,hu⟩),rfl⟩
    · exact ⟨.inr (.inl ⟨u.val,hu⟩),rfl⟩

def splitPosition (N K : Finset (A ⊕ B)) : C.Root (N ∪ K) ⊕ (K ⊕ N) → C.TargetVertex :=
  C.patternVertex (N ∪ K) ∘ C.parentVertex N K

def splitParent (N K : Finset (A ⊕ B)) : SimpleGraph (C.Root (N ∪ K) ⊕ (K ⊕ N)) :=
  C.target.comap (C.splitPosition N K)

def splitParentIso {N K : Finset (A ⊕ B)} (hd : Disjoint N K) : C.splitParent N K ≃g C.pattern (N ∪ K) where
  toEquiv := Equiv.ofBijective (C.parentVertex N K) ⟨C.parentVertex_injective hd,C.parentVertex_surjective N K⟩
  map_rel_iff' := Iff.rfl

lemma splitPosition_injective {N K : Finset (A ⊕ B)} (hd : Disjoint N K) :
    Function.Injective (C.splitPosition N K) :=
  (C.patternVertex_injective _).comp (C.parentVertex_injective hd)

/-- Keep exactly the old nonport root roles. Other old ports cannot be in K. -/
def retainedRoot {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) : Without (Sum.inl p : C.Root N) → C.Root (N ∪ K) := by
  rintro ⟨q | a,hr⟩
  · have hqp : q ≠ p := fun he => hr (congrArg Sum.inl he)
    have hqM : Sum.inl q.val ∉ N ∪ K := by
      intro hm
      rcases Finset.mem_union.mp hm with hq | hq
      · exact q.property.1 hq
      · exact C.other_port_outside_pendant hN p q hqp (hK hq)
    exact .inl ⟨q.val,C.port_mono Finset.subset_union_left q hqM⟩
  · exact .inr ⟨a.val, Finset.mem_union_left _ a.property⟩

lemma retainedRoot_literal {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (r : Without (Sum.inl p : C.Root N)) :
    C.patternVertex (N ∪ K) (.inl (C.retainedRoot hN p hK r)) = C.patternVertex N (.inl r.val) := by
  rcases r with ⟨q | a,hr⟩ <;> rfl

lemma retainedRoot_injective {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) : Function.Injective (C.retainedRoot hN p hK) := by
  intro r s he
  apply Subtype.ext
  apply Sum.inl_injective
  apply C.patternVertex_injective N
  rw [← C.retainedRoot_literal hN p hK r, ← C.retainedRoot_literal hN p hK s, he]

/-- The newly introduced parent roots, not the whole root set. -/
abbrev NewRoots {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) := {r : C.Root (N ∪ K) // r ∉ Set.range (C.retainedRoot hN p hK)}

noncomputable instance newRootsFintype {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) : Fintype (C.NewRoots hN p hK) := inferInstanceAs (Fintype {r : C.Root (N ∪ K) // r ∉ Set.range (C.retainedRoot hN p hK)})

/-- Exact root ledger: one old root consumed, g new roots introduced. -/
theorem parent_root_count {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) :
    Fintype.card (C.Root (N ∪ K)) + 1 = Fintype.card (C.Root N) + Fintype.card (C.NewRoots hN p hK) := by
  let e : Without (Sum.inl p : C.Root N) ↪ C.Root (N ∪ K) :=
    ⟨C.retainedRoot hN p hK,C.retainedRoot_injective hN p hK⟩
  have hc : Fintype.card (Set.range e) = Fintype.card (Without (Sum.inl p : C.Root N)) := Fintype.card_range e
  have hs := Fintype.sum_subtype_add_sum_subtype (fun r : C.Root (N ∪ K) => r ∈ Set.range e) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
  have ho := card_without_add_one (Sum.inl p : C.Root N)
  simp only [← Nat.card_eq_fintype_card] at hc hs ho ⊢
  change Nat.card (Set.range (C.retainedRoot hN p hK)) + Nat.card (C.NewRoots hN p hK) =
    Nat.card (C.Root (N ∪ K)) at hs
  change Nat.card (Set.range (C.retainedRoot hN p hK)) = Nat.card (Without (Sum.inl p : C.Root N)) at hc
  change Nat.card (Without (Sum.inl p : C.Root N)) + 1 = Nat.card (C.Root N) at ho
  omega

/-- Root attachment in the parent's frame; only y is an interior port. -/
def attach {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) (r : C.Root N) : C.Root (N ∪ K) ⊕ K :=
  if hr : r = Sum.inl p then .inr ⟨.inl p.val,hyK⟩ else .inl (C.retainedRoot hN p hK ⟨r,hr⟩)

lemma attach_literal {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) (r : C.Root N) :
    C.splitPosition N K (OneInput.frameVertex (C.attach hN p hK hyK r)) = C.patternVertex N (.inl r) := by
  unfold attach
  split_ifs with hr
  · subst r
    rfl
  · exact C.retainedRoot_literal hN p hK ⟨r,hr⟩

lemma attach_injective {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) :
    Function.Injective (C.attach hN p hK hyK) := by
  intro r s he
  apply Sum.inl_injective
  apply C.patternVertex_injective N
  rw [← C.attach_literal hN p hK hyK r, ← C.attach_literal hN p hK hyK s, he]

lemma input_literal {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) (v : C.Root N ⊕ N) :
    C.splitPosition N K (OneInput.inputVertex (C.attach hN p hK hyK) v) = C.patternVertex N v := by
  cases v with
  | inl r => exact C.attach_literal hN p hK hyK r
  | inr u => rfl

/-- Any actual target edge incident to N is supplied by the ordinary input pattern. -/
lemma incident_lifts {N : Finset (A ⊕ B)} (hN : C.Admissible N) (u : N)
    (v : C.TargetVertex) (h : C.target.Adj v (.inr u.val)) :
    ∃ w : C.Root N ⊕ N, C.patternVertex N w = v ∧ (C.pattern N).Adj w (.inr u) := by
  cases v with
  | inl a =>
    change u.val = Sum.inl a at h
    exact ⟨.inl (.inr ⟨a,h ▸ u.property⟩),rfl,h⟩
  | inr v =>
    by_cases hv : v ∈ N
    · exact ⟨.inr ⟨v,hv⟩,rfl,h⟩
    · obtain ⟨q,rfl⟩ := Admissible.boundary C hN u.property hv h
      exact ⟨.inl (.inl q),rfl,h⟩

/-- Every parent edge really is a frame edge or an old input edge. In particular,
the restored edge from a NEW B nonroot to y is distinct from the source by edge. -/
theorem parent_edges_covered {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) :
    OneInput.EdgesCovered (C.splitParent N K) (C.pattern N) (C.attach hN p hK hyK) := by
  have hd : Disjoint N K := (C.pendant_disjoint hN p).mono_right hK
  have aux (n : N) (v : C.Root (N ∪ K) ⊕ (K ⊕ N))
      (h : (C.splitParent N K).Adj v (.inr (.inr n))) :
      ∃ w, OneInput.inputVertex (C.attach hN p hK hyK) w = v ∧ (C.pattern N).Adj w (.inr n) := by
    obtain ⟨w,hw,he⟩ := C.incident_lifts hN n (C.splitPosition N K v) h
    refine ⟨w,?_,he⟩
    apply C.splitPosition_injective hd
    exact (C.input_literal hN p hK hyK w).trans hw
  rintro (r | u | n) (r' | v | n') h
  · exact Or.inl ⟨.inl r,.inl r',rfl,rfl⟩
  · exact Or.inl ⟨.inl r,.inr v,rfl,rfl⟩
  · obtain ⟨w,hw,he⟩ := aux n' (.inl r) h
    exact Or.inr ⟨w,.inr n',hw,rfl,he⟩
  · exact Or.inl ⟨.inr u,.inl r',rfl,rfl⟩
  · exact Or.inl ⟨.inr u,.inr v,rfl,rfl⟩
  · obtain ⟨w,hw,he⟩ := aux n' (.inr (.inl u)) h
    exact Or.inr ⟨w,.inr n',hw,rfl,he⟩
  · obtain ⟨w,hw,he⟩ := aux n (.inl r') h.symm
    exact Or.inr ⟨.inr n,w,rfl,hw,he.symm⟩
  · obtain ⟨w,hw,he⟩ := aux n (.inr (.inl v)) h.symm
    exact Or.inr ⟨.inr n,w,rfl,hw,he.symm⟩
  · exact Or.inr ⟨.inr n,.inr n',rfl,rfl,h⟩

/-- The canonical partial parent fold, with no extra private leaf at y. -/
def parentFold {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hyK : Sum.inl p.val ∈ K) : C.Fold (N ∪ K) :=
  C.extendFold hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK)

/-- The actual source frame: parent outputs plus selected K positions. -/
def parentFrame {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) :
    C.Root (N ∪ K) ⊕ K → C.SourceVertex _ (C.fullFold hN f p)
  | .inl r => C.parentCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK)
      (Finset.union_subset_union_right hK) (C.output _ (C.parentFold hN f p hyK) r)
  | .inr u => C.movingCore hN f p ⟨u.val,hK u.property⟩

/-- Old folded outputs are retained at their SAME source positions. -/
lemma retained_output {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) (r : Without (Sum.inl p : C.Root N)) :
    C.outputVertex (N ∪ K) (C.parentFold hN f p hyK) (C.retainedRoot hN p hK r) =
      C.outputVertex N f r.val := by
  rcases r with ⟨q | a,hr⟩
  · rfl
  · have ha : a.val ≠ p.val := fun he => p.property.1 (he ▸ a.property)
    change (match (C.parentFold hN f p hyK).assignment a.val with
      | none => Sum.inl a.val | some b => Sum.inr (Sum.inr b)) = _
    rw [show (C.parentFold hN f p hyK).assignment a.val = f.assignment a.val from
      C.extendFold_ne hN f p _ _ ha]
    rfl

/-- Matching of actual input output positions with the parent source frame. -/
theorem parentFrame_attach {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) (r : C.Root N) :
    C.parentFrame hN f p hK hyK (C.attach hN p hK hyK r) =
      C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))
        (C.output N f r) := by
  apply Subtype.ext
  unfold attach
  split_ifs with hr
  · subst r
    rfl
  · exact C.retained_output hN f p hK hyK ⟨r,hr⟩

/-- The frame is injective: old folded outputs are outside K, new boundary
ports are outside the parent's moving set, and private outputs are distinct. -/
theorem parentFrame_injective {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) :
    Function.Injective (C.parentFrame hN f p hK hyK) := by
  have hroot : Function.Injective (fun r : C.Root (N ∪ K) => C.parentFrame hN f p hK hyK (.inl r)) :=
    (C.parentCopy hN f p _ _ (Finset.union_subset_union_right hK)).injective.comp (C.output_injective _ _)
  have hcore : Function.Injective (fun u : K => C.parentFrame hN f p hK hyK (.inr u)) := by
    intro u v he
    exact Subtype.ext (Sum.inr_injective (congrArg Subtype.val he))
  have hcross (r : C.Root (N ∪ K)) (u : K) :
      C.parentFrame hN f p hK hyK (.inl r) ≠ C.parentFrame hN f p hK hyK (.inr u) := by
    intro he
    have hv := congrArg Subtype.val he
    cases r with
    | inl q =>
      change Sum.inr (Sum.inl q.val) = Sum.inr u.val at hv
      have hmem : Sum.inl q.val ∈ K := (Sum.inr_injective hv).symm ▸ u.property
      exact q.property.1 (Finset.mem_union_right _ hmem)
    | inr a =>
      have hf := C.parent_private_fixed hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK)
        (Finset.union_subset_union_right hK) ∅ a
      change ¬C.Unknown hN f p ∅ (C.parentFrame hN f p hK hyK (.inl (.inr a))) at hf
      apply hf
      rw [he]
      exact ⟨hK u.property, Finset.notMem_empty _⟩
  rintro (r | u) (s | v) he
  · exact congrArg Sum.inl (hroot he)
  · exact (hcross r v he).elim
  · exact (hcross s u he.symm).elim
  · exact congrArg Sum.inr (hcore he)

/-- Every frame edge of the actual parent is a literal edge of the selected source. -/
theorem parentFrame_edges {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K) :
    ∀ a b, (C.splitParent N K).Adj (OneInput.frameVertex a) (OneInput.frameVertex b) →
      (C.source _ (C.fullFold hN f p)).Adj (C.parentFrame hN f p hK hyK a) (C.parentFrame hN f p hK hyK b) := by
  have aux (r : C.Root (N ∪ K)) (u : K)
      (h : (C.splitParent N K).Adj (OneInput.frameVertex (.inl r)) (OneInput.frameVertex (.inr u))) :
      (C.source _ (C.fullFold hN f p)).Adj (C.parentFrame hN f p hK hyK (.inl r))
        (C.parentFrame hN f p hK hyK (.inr u)) := by
    cases r with
    | inl q => exact h
    | inr a =>
      change u.val = Sum.inl a.val at h
      have haD : Sum.inl a.val ∈ C.pendant p := h ▸ hK u.property
      change C.target.Adj (C.outputVertex (N ∪ K) (C.parentFold hN f p hyK) (.inr a)) (.inr u.val)
      rw [h]
      by_cases ha : a.val = p.val
      · have hh : (C.parentFold hN f p hyK).assignment a.val = some (C.anchor p) := by
          simpa only [ha, parentFold] using C.extendFold_at hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK)
        simp only [outputVertex, hh]
        simpa only [target, withLeaves_core_adj, ha] using (C.anchor_adj p).symm
      · have hh : (C.parentFold hN f p hyK).assignment a.val = none :=
          (C.fullFold_private hN f p haD).mpr ha
        simp only [outputVertex, hh]
        rfl
  rintro (r | u) (s | v) h
  · exact (C.pattern_rootsIndependent (N ∪ K) r s h).elim
  · exact aux r v h
  · exact (aux s u h.symm).symm
  · exact h

end Erdos571.CoronaFrontier.Core
