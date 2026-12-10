import Submission.CoronaFrontierTree

/-!
# Fold-preserving literal parent extensions

Consume a boundary port y and output its new private root at its protected B
anchor.  The old source embeds literally, with every old output position
unchanged.  The operation extends the partial matching, never resets it.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree
variable {A B : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- A port is either consumed, or remains the same literal port in an enlargement. -/
lemma port_mono {N M : Finset (A ⊕ B)} (hNM : N ⊆ M) (p : C.Port N)
    (hp : Sum.inl p.val ∉ M) : C.IsPort M p.val :=
  ⟨hp, C.anchor p, hNM (C.anchor_mem p), C.anchor_adj p⟩

lemma carrier_mono {N M : Finset (A ⊕ B)} (hNM : N ⊆ M) {v : A ⊕ B}
    (hv : C.Carrier N v) : C.Carrier M v := by
  rcases hv with hn | ⟨p, rfl⟩
  · exact Or.inl (hNM hn)
  · by_cases hp : Sum.inl p.val ∈ M
    · exact Or.inl hp
    · exact Or.inr ⟨⟨p.val, C.port_mono hNM p hp⟩, rfl⟩

/-- Monotonicity of the literal source, provided no old moving A loses its
retained private leaf. This is a vertex-set statement, not a marginal axiom. -/
lemma sourceSet_mono {N M : Finset (A ⊕ B)} (hNM : N ⊆ M)
    (f : C.Fold N) (g : C.Fold M)
    (hf : ∀ a, Sum.inl a ∈ N → f.assignment a = none → g.assignment a = none) :
    ∀ v, C.SourceSet N f v → C.SourceSet M g v := by
  rintro (a | u) hv
  · exact ⟨hNM hv.1, hf a hv.1 hv.2⟩
  · exact C.carrier_mono hNM hv

/-- The one new fold. The domain element is outside the old N, and the new
image is protected from every old fold by the old port condition. -/
def extendFold {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M) : C.Fold M where
  assignment := Function.update f.assignment p.val (some (C.anchor p))
  valid := by
    intro a b hab
    by_cases ha : a = p.val
    · subst a
      have hb : b = C.anchor p := by simpa only [Function.update_self, Option.some.injEq] using hab.symm
      subst b
      exact ⟨hpM, hNM (C.anchor_mem p), C.anchor_adj p⟩
    · rw [Function.update_of_ne ha] at hab
      have h := f.valid a b hab
      exact ⟨hNM h.1, hNM h.2.1, h.2.2⟩
  injective := by
    intro a a' b ha ha'
    by_cases hay : a = p.val <;> by_cases ha'y : a' = p.val
    · exact hay.trans ha'y.symm
    · subst a
      rw [Function.update_self] at ha
      rw [Function.update_of_ne ha'y] at ha'
      have hb : C.anchor p = b := Option.some.inj ha
      exact (f.avoids a' b ha' p (hb ▸ C.anchor_adj p)).elim
    · subst a'
      rw [Function.update_self] at ha'
      rw [Function.update_of_ne hay] at ha
      have hb : C.anchor p = b := Option.some.inj ha'
      exact (f.avoids a b ha p (hb ▸ C.anchor_adj p)).elim
    · rw [Function.update_of_ne hay] at ha
      rw [Function.update_of_ne ha'y] at ha'
      exact f.injective a a' b ha ha'
  avoids := by
    intro a b hab q hqb
    have hqN : Sum.inl q.val ∉ N := fun h => q.property.1 (hNM h)
    by_cases hay : a = p.val
    · subst a
      rw [Function.update_self] at hab
      have hb : C.anchor p = b := Option.some.inj hab
      have he : q.val = p.val := hN.atB _ (C.anchor_mem p) _ _ hqN p.property.1
        (hb.symm ▸ hqb) (C.anchor_adj p)
      exact q.property.1 (he.symm ▸ hpM)
    · rw [Function.update_of_ne hay] at hab
      have hq : C.IsPort N q.val := ⟨hqN, b, (f.valid a b hab).2.1, hqb⟩
      exact f.avoids a b hab ⟨q.val, hq⟩ hqb

@[simp] lemma extendFold_at {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M) :
    (C.extendFold hN f p hNM hpM).assignment p.val = some (C.anchor p) :=
  by simp only [extendFold, Function.update_self]

lemma extendFold_ne {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M) {a : A} (ha : a ≠ p.val) :
    (C.extendFold hN f p hNM hpM).assignment a = f.assignment a :=
  Function.update_of_ne ha _ _

/-- The previous source really is retained as a connected subtree. -/
def inputCopy {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M) :
    Copy (C.source N f) (C.source M (C.extendFold hN f p hNM hpM)) :=
  C.sourceInclusion f _ (C.sourceSet_mono hNM f _ (by
    intro a ha hf
    rw [C.extendFold_ne hN f p hNM hpM (fun he => p.property.1 (he ▸ ha))]
    exact hf))

@[simp] lemma inputCopy_val {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M) (v : C.SourceVertex N f) :
    (C.inputCopy hN f p hNM hpM v).val = v.val := rfl

/-- The old input event always uses its OLD output map composed with inputCopy.
The consumed output is y, whereas the parent private output is b; they are distinct. -/
theorem consumed_and_new_outputs {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M) :
    (C.inputCopy hN f p hNM hpM (C.output N f (.inl p))).val = .inr (.inl p.val) ∧
    (C.output M (C.extendFold hN f p hNM hpM) (.inr ⟨p.val, hpM⟩)).val =
      .inr (.inr (C.anchor p)) := by
  refine ⟨rfl, ?_⟩
  exact C.output_private_some M _ _ (C.extendFold_at hN f p hNM hpM)

/-- Enlarging the moving set again, with the same old input and consumed port,
retains the canonical smaller parent source literally. Unused boundary-private
leaves need not belong to the smaller source. -/
def parentCopy {N M K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) (hNM : N ⊆ M) (hpM : Sum.inl p.val ∈ M)
    (hMK : M ⊆ K) :
    Copy (C.source M (C.extendFold hN f p hNM hpM))
      (C.source K (C.extendFold hN f p (hNM.trans hMK) (hMK hpM))) :=
  C.sourceInclusion _ _ (C.sourceSet_mono hMK _ _ (fun _ _ h => h))

/-- Every ordinary pattern is connected, because each root is attached to the
connected nonroot core. -/
theorem pattern_connected {N : Finset (A ⊕ B)}
    (hN : (C.graph.induce (N : Set (A ⊕ B))).Connected) : (C.pattern N).Connected := by
  let e : C.graph.induce (N : Set (A ⊕ B)) →g C.pattern N :=
    ⟨Sum.inr, fun {_ _} h => h⟩
  let : Nonempty (C.Root N ⊕ N) := hN.nonempty.map Sum.inr
  have hr (v : C.Root N ⊕ N) : ∃ u : N, (C.pattern N).Reachable v (e u) := by
    rcases v with (p | a) | u
    · exact ⟨⟨.inr (C.anchor p), C.anchor_mem p⟩,
        (show (C.pattern N).Adj (.inl (.inl p)) (e ⟨.inr (C.anchor p), C.anchor_mem p⟩)
          from C.anchor_adj p).reachable⟩
    · exact ⟨⟨.inl a.val, a.property⟩,
        (show (C.pattern N).Adj (.inl (.inr a)) (e ⟨.inl a.val, a.property⟩) from rfl).reachable⟩
    · exact ⟨u, Reachable.refl _⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨u, hu⟩ := hr x
  obtain ⟨v, hv⟩ := hr y
  exact hu.trans (((hN u v).map e).trans hv.symm)

theorem pattern_tree {N : Finset (A ⊕ B)} (hN : C.Admissible N) : (C.pattern N).IsTree :=
  ⟨C.pattern_connected hN.connected,
    C.target_tree.isAcyclic.comap (C.patternCopy N).toHom (C.patternCopy N).injective⟩

/-- A literal pattern copy into a source, from physical position membership.
This is useful for the ordinary Case-K tests; no folded source is identified
with the ordinary pattern. -/
def patternIntoSource {N M : Finset (A ⊕ B)} (g : C.Fold M)
    (h : ∀ v, C.SourceSet M g (C.patternVertex N v)) : Copy (C.pattern N) (C.source M g) where
  toHom := ⟨fun v => ⟨C.patternVertex N v, h v⟩, fun {_ _} he => he⟩
  injective' := by
    intro u v he
    exact C.patternVertex_injective N (congrArg (fun x : C.SourceVertex M g => x.val) he)

/-- The ordinary source has precisely the ordinary pattern's vertices. -/
def ordinaryPatternCopy (N : Finset (A ⊕ B)) :
    Copy (C.pattern N) (C.source N Fold.ordinary) :=
  C.patternIntoSource _ (by
    rintro ((p | a) | u)
    · exact Or.inr ⟨p, rfl⟩
    · exact ⟨a.property, rfl⟩
    · exact Or.inl u.property)

/-- This identity is restricted to the ORDINARY label. -/
@[simp] lemma ordinaryPatternCopy_root (N : Finset (A ⊕ B)) (r : C.Root N) :
    C.ordinaryPatternCopy N (.inl r) = C.output N Fold.ordinary r := by
  cases r <;> rfl

/-- Specialization to the complete pendant parent. -/
def fullFold {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    C.Fold (N ∪ C.pendant p) :=
  C.extendFold hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))

/-- Exactly y's private leaf is deleted among all private leaves of the new pendant. -/
theorem fullFold_private {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N)
    (p : C.Port N) {a : A} (ha : Sum.inl a ∈ C.pendant p) :
    (C.fullFold hN f p).assignment a = none ↔ a ≠ p.val := by
  have haN : Sum.inl a ∉ N := fun h => Finset.disjoint_left.mp (C.pendant_disjoint hN p) h ha
  by_cases he : a = p.val
  · subst a
    simp [fullFold]
  · rw [show (C.fullFold hN f p).assignment a = f.assignment a from
      C.extendFold_ne hN f p _ _ he, f.none_of_outside haN]
    simp [he]

end Erdos571.CoronaFrontier.Core
