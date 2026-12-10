import Submission.CoronaFrontierRank
import Submission.TreeCutTelescoping

/-!
# Exact analytic interfaces for the literal frontier sources

The source trees, inclusion maps, colours, and incident-edge/vertex counts are
proved geometry. Bad selected sectors are first bounded by an injective event
on a restriction, THEN exactly marginalized; full-source injectivity is never
asserted to marginalize as an equality. Selected predicates may explicitly
include homomorphism and orientation without changing oriented probability.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree TreeCut RootedPacking
variable {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] (C : Core A B)

/-- Inherited nominal colouring; it is not resampled or chosen after restriction. -/
def sourceColor (N : Finset (A ⊕ B)) (f : C.Fold N) : C.SourceVertex N f → Bool :=
  C.color ∘ Subtype.val

lemma sourceColor_proper (N : Finset (A ⊕ B)) (f : C.Fold N) :
    ProperColor (C.source N f) (C.sourceColor N f) := fun {_ _} h => C.color_proper h

/-- The full extended source is a tree even when the full parent would be the
entire target. No properness of that parent is needed for this source fact. -/
theorem full_source_tree {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    (C.source _ (C.fullFold hN f p)).IsTree := by
  refine ⟨C.source_connected ?_ _, C.target_tree.isAcyclic.induce _⟩
  rw [Finset.coe_union]
  exact connected_induce_union hN.connected.preconnected (C.pendant_connected p).preconnected
    (C.anchor_mem p) (C.pendant_self p) (C.anchor_adj p).symm

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The registered unconditioned injective-heavy tail, with exact factor-two
orientation normalization supplied by `orientedProb`. -/
def tail (N : Finset (A ⊕ B)) (f : C.Fold N) (side : V → Bool) (q : ℕ) : ℝ :=
  orientedProb G (C.source N f) side (C.sourceColor N f)
    (fun φ => Function.Injective φ ∧ Ample (C.pattern N) G (φ ∘ C.output N f) q)

lemma tail_nonneg (N : Finset (A ⊕ B)) (f : C.Fold N) (side : V → Bool) (q : ℕ) :
    0 ≤ C.tail G N f side q := orientedProb_nonneg _ _ _ _ _

/-- General literal-source marginal. The identity of physical coordinates is
explicit, and is `rfl` for all canonical input/parent/Case-K copies. -/
theorem source_marginal (hG : ∀ v, 0 < G.degree v)
    {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (g : C.Fold M)
    (hM : (C.source M g).IsTree) (e : Copy (C.source N f) (C.source M g))
    (he : ∀ v, (e v).val = v.val)
    (side : V → Bool) (hside : ProperColor G side) (E : (C.SourceVertex N f → V) → Prop) :
    orientedProb G (C.source M g) side (C.sourceColor M g) (fun φ => E (φ ∘ e)) =
      orientedProb G (C.source N f) side (C.sourceColor N f) E := by
  have hc : C.sourceColor M g ∘ e = C.sourceColor N f := by
    funext v
    exact congrArg C.color (he v)
  rw [orientedProb_subtree G hG hM (C.source_connected hN.connected f) e side
    (C.sourceColor M g) hside (C.sourceColor_proper M g), hc]

/-- Drop any selection payload and weaken injectivity BEFORE taking the exact
marginal. This inequality is deliberately not stated as an equality. -/
theorem source_tail_le (hG : ∀ v, 0 < G.degree v)
    {N M : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (g : C.Fold M)
    (hM : (C.source M g).IsTree) (e : Copy (C.source N f) (C.source M g))
    (he : ∀ v, (e v).val = v.val) (side : V → Bool) (hside : ProperColor G side)
    (payload : (C.SourceVertex M g → V) → Prop) (q : ℕ) :
    orientedProb G (C.source M g) side (C.sourceColor M g)
      (fun φ => Function.Injective φ ∧ payload φ ∧
        Ample (C.pattern N) G ((φ ∘ e) ∘ C.output N f) q) ≤ C.tail G N f side q := by
  unfold tail
  rw [← C.source_marginal G hG hN f g hM e he side hside]
  apply orientedProb_mono
  intro φ hφ
  exact ⟨hφ.1.comp e.injective, hφ.2.2⟩

/-- The old input has its exact own marginal in the full new source. -/
theorem input_marginal (hG : ∀ v, 0 < G.degree v) {N : Finset (A ⊕ B)}
    (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (side : V → Bool) (hside : ProperColor G side) (E : (C.SourceVertex N f → V) → Prop) :
    orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p))
      (fun φ => E (φ ∘ C.inputCopy hN f p Finset.subset_union_left
        (Finset.mem_union_right _ (C.pendant_self p)))) =
      orientedProb G (C.source N f) side (C.sourceColor N f) E :=
  C.source_marginal G hG hN f _ (C.full_source_tree hN f p) _ (fun _ => rfl) side hside E

/-- Exact Case-U marginal, with its source admissibility discharged by the
geometric no-P2 theorem. Unused private leaves at new boundaries are absent. -/
theorem caseU_marginal (hG : ∀ v, 0 < G.degree v) {N : Finset (A ⊕ B)}
    (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) {W K : Finset (A ⊕ B)}
    (hWD : W ⊆ C.pendant p) (hW : W.Nonempty) (hn : C.NoFixedFork hN f p W)
    (hK : UnknownComponent C.graph (C.pendant p) W K) (hyK : Sum.inl p.val ∈ K)
    (side : V → Bool) (hside : ProperColor G side)
    (E : (C.SourceVertex (N ∪ K) (C.extendFold hN f p Finset.subset_union_left
      (Finset.mem_union_right _ hyK)) → V) → Prop) :
    orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p))
      (fun φ => E (φ ∘ C.caseUCopy hN f p hK hyK)) =
    orientedProb G (C.source _ (C.extendFold hN f p Finset.subset_union_left
      (Finset.mem_union_right _ hyK))) side
      (C.sourceColor _ (C.extendFold hN f p Finset.subset_union_left (Finset.mem_union_right _ hyK))) E :=
  C.source_marginal G hG (C.caseU_admissible hN f p hWD hW hn hK hyK) _ _
    (C.full_source_tree hN f p) _ (fun _ => rfl) side hside E

/-- Exact Case-K ORDINARY marginal. Ordinaryness is justified by the literal
private-leaf inclusion, not by discarding the old input mark alone. -/
theorem caseK_marginal (hG : ∀ v, 0 < G.degree v) {N : Finset (A ⊕ B)}
    (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) {W K : Finset (A ⊕ B)}
    (hyW : Sum.inl p.val ∈ W) (hn : C.NoFixedFork hN f p W)
    (hK : UnknownComponent C.graph (C.pendant p) W K)
    (side : V → Bool) (hside : ProperColor G side)
    (E : (C.SourceVertex K Fold.ordinary → V) → Prop) :
    orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p))
      (fun φ => E (φ ∘ C.caseKCopy hN f p hyW hK)) =
      orientedProb G (C.source K Fold.ordinary) side (C.sourceColor K Fold.ordinary) E :=
  C.source_marginal G hG (C.caseK_admissible hN f p hyW hn hK) _ _
    (C.full_source_tree hN f p) _ (fun _ => rfl) side hside E

/-- Count only supported homomorphisms in the prescribed orientation. These
extra conditions cost no oriented mass, but are essential for physical copies. -/
theorem supported_event_eq {W : Type*} [Fintype W] (T : SimpleGraph W)
    (side : V → Bool) (σ : W → Bool) (E : (W → V) → Prop) :
    orientedProb G T side σ (fun φ => IsHom G T φ ∧ (∀ w, side (φ w) = σ w) ∧ E φ) =
      orientedProb G T side σ E := by
  rw [orientedProb_eq_two, orientedProb_eq_two]
  congr 1
  apply prob_congr_on_hom
  intro φ hh
  simp only [hh, true_and, and_self_left]

variable [Nonempty V]

/-- The actual whole-pendant cut bound. All source facts and both numerical
counts are discharged. The only remaining inputs are the explicitly stated
physical full-packing and proper-state tests on supported selected families. -/
theorem selected_pendant_cut (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (side : V → Bool) (E : (C.SourceVertex _ (C.fullFold hN f p) → V) → Prop) (t q : ℕ)
    (hno : ∀ ψ : Exterior (C.Moving hN f p) → V,
      ¬HasPacking (fun c : cutFibre (C.Moving hN f p) E ψ =>
        Set.range (movingArray (C.Moving hN f p) c.val)) t)
    (htest : CutFibreTests (C.Moving hN f p) E q) :
    orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p)) E ≤
      2 * (fibreConstant (C.pendant p).card t q : ℝ) *
        (Fintype.card V : ℝ)^(C.mass (C.pendant p) - (C.pendant p).card) /
          d^(C.mass (C.pendant p)) := by
  have hh := oriented_selected_cut G hG hd hmin (C.full_source_tree hN f p)
    side (C.sourceColor _ (C.fullFold hN f p)) (C.Moving hN f p)
    (C.cut_exterior_nonempty hN f p) E t q hno htest
  simpa only [C.exact_cut_mass hN f p, C.exact_cut_size hN f p] using hh

/-- Extending the old injective input event loses only ONE full-source
collision term. It does not condition or renormalize the source law. -/
theorem input_tail_extension (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (side : V → Bool) (hside : ProperColor G side) (q : ℕ) :
    C.tail G N f side q ≤
      orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p))
        (fun φ => Function.Injective φ ∧ Ample (C.pattern N) G
          ((φ ∘ C.inputCopy hN f p Finset.subset_union_left
            (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f) q) +
      (Nat.choose (Fintype.card (C.SourceVertex _ (C.fullFold hN f p))) 2 : ℝ) / d := by
  let e := C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))
  have hh := oriented_injective_subtree_lower G hG (C.full_source_tree hN f p)
    (C.source_connected hN.connected f) e side (C.sourceColor _ (C.fullFold hN f p)) hside
    (C.sourceColor_proper _ _) (fun φ => Ample (C.pattern N) G (φ ∘ C.output N f) q)
  have hc := oriented_collision_le_choose G hG hd hmin (C.full_source_tree hN f p)
    side (C.sourceColor _ (C.fullFold hN f p)) hside (C.sourceColor_proper _ _)
  exact hh.trans (add_le_add le_rfl hc)

end Erdos571.CoronaFrontier.Core
