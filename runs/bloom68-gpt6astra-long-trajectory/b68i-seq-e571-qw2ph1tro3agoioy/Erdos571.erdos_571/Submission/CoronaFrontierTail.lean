import Submission.CoronaFrontierCover

/-!
# Universal actual-source frontier tail inequality

The finite error catalogue is symbolic: all admissible connected parents,
all admissible ordinary subcomponents avoiding y, and literal ordinary P2
copies in the source.  The selected cover, physical restoration, and exact
source marginals yield the one-step scalar inequality. No source/cover facts
are left as assumptions; only the explicitly displayed numerical budget is
abstracted here and is discharged by the ranked specialization.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree RootedPacking TreeCut
variable {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] (C : Core A B)

/-- All geometrically possible connected proper parents, not just a chosen run. -/
abbrev ParentIndex {N : Finset (A ⊕ B)} (p : C.Port N) :=
  {K : Finset (A ⊕ B) // K ⊆ C.pendant p ∧ Sum.inl p.val ∈ K ∧ C.Admissible (N ∪ K)}

/-- All ordinary lower components permitted by Case K. -/
abbrev OrdinaryIndex {N : Finset (A ⊕ B)} (p : C.Port N) :=
  {K : Finset (A ⊕ B) // K ⊆ C.pendant p ∧ Sum.inl p.val ∉ K ∧ C.Admissible K}

instance parentIndexFintype {N : Finset (A ⊕ B)} (p : C.Port N) : Fintype (C.ParentIndex p) := by
  unfold ParentIndex
  infer_instance
instance ordinaryIndexFintype {N : Finset (A ⊕ B)} (p : C.Port N) : Fintype (C.OrdinaryIndex p) := by
  unfold OrdinaryIndex
  infer_instance

def parentLabel {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (j : C.ParentIndex p) : C.Label :=
  ⟨⟨N ∪ j.val,j.property.2.2⟩,C.parentFold hN f p j.property.2.1⟩

def ordinaryLabel {N : Finset (A ⊕ B)} (p : C.Port N) (j : C.OrdinaryIndex p) : C.Label :=
  ⟨⟨j.val,j.property.2.2⟩,Fold.ordinary⟩

abbrev PathIndex {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :=
  Copy CommonNeighbor.P2 (C.source _ (C.fullFold hN f p))

abbrev ErrorIndex {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :=
  (C.ParentIndex p ⊕ C.OrdinaryIndex p) ⊕ C.PathIndex hN f p

instance pathIndexFintype {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N) :
    Fintype (C.PathIndex hN f p) := inferInstanceAs (Fintype (Copy _ _))

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Tails are indexed by actual labelled occurrences, including their folds. -/
def labelTail (side : V → Bool) (v : C.Label) (q : ℕ) : ℝ := C.tail G v.1.val v.2 side q

lemma labelTail_antitone (side : V → Bool) (v : C.Label) {s t : ℕ} (hst : s ≤ t) :
    C.labelTail G side v t ≤ C.labelTail G side v s := by
  apply orientedProb_mono
  intro φ hφ
  exact ⟨hφ.1,hφ.2.mono hst⟩

/-- Every bad test is evaluated on the full source via its literal inclusion. -/
def errorEvent {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (u ℓ : ℕ) : C.ErrorIndex hN f p → (C.SourceVertex _ (C.fullFold hN f p) → V) → Prop
  | .inl (.inl j), φ => Ample (C.pattern (N ∪ j.val)) G
      (fun r => φ (C.parentFrame hN f p j.property.1 j.property.2.1 (.inl r))) u
  | .inl (.inr j), φ => Ample (C.pattern j.val) G
      ((φ ∘ C.ordinaryInsideCopy hN f p j.property.1 j.property.2.1) ∘ C.output j.val Fold.ordinary) u
  | .inr e, φ => CommonNeighbor.Heavy G ℓ (φ (e (some false))) (φ (e (some true)))

/-- Exact canonical source-tail cost; P2 receives the inherited middle colour. -/
def errorCost {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (side : V → Bool) (u ℓ : ℕ) : C.ErrorIndex hN f p → ℝ
  | .inl (.inl j) => C.labelTail G side (C.parentLabel hN f p j) u
  | .inl (.inr j) => C.labelTail G side (C.ordinaryLabel p j) u
  | .inr e => CommonNeighbor.P2Tail G side (C.sourceColor _ (C.fullFold hN f p) (e none)) ℓ

lemma selected_of_no_errors {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (q u ℓ : ℕ) (φ : C.SourceVertex _ (C.fullFold hN f p) → V)
    (hh : IsHom G (C.source _ (C.fullFold hN f p)) φ) (hi : Function.Injective φ)
    (ha : Ample (C.pattern N) G
      ((φ ∘ C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f) q)
    (he : ∀ j, ¬C.errorEvent G hN f p u ℓ j φ) : C.Selected G hN f p q u ℓ φ := by
  refine ⟨hh,hi,ha,?_,?_,?_⟩
  · intro K hK hyK hM
    exact he (.inl (.inl ⟨K,hK,hyK,hM⟩))
  · intro K hK hyK hKa
    exact he (.inl (.inr ⟨K,hK,hyK,hKa⟩))
  · intro e
    exact he (.inr e)

/-- The orientation of every P2 occurrence is inherited exactly from the full source. -/
lemma path_color {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (e : C.PathIndex hN f p) :
    C.sourceColor _ (C.fullFold hN f p) ∘ e =
      CommonNeighbor.P2Color (C.sourceColor _ (C.fullFold hN f p) (e none)) := by
  funext v
  cases v with
  | none => rfl
  | some b =>
    have hn := C.sourceColor_proper _ (C.fullFold hN f p)
      (e.toHom.map_rel (show CommonNeighbor.P2.Adj none (some b) by simp [CommonNeighbor.P2]))
    change C.sourceColor _ (C.fullFold hN f p) (e (some b)) =
      !(C.sourceColor _ (C.fullFold hN f p) (e none))
    cases h₁ : C.sourceColor _ (C.fullFold hN f p) (e none) <;>
      cases h₂ : C.sourceColor _ (C.fullFold hN f p) (e (some b)) <;> simp_all

/-- Inequality-before-marginal, for every registered actual test. -/
theorem error_mass_le (hG : ∀ v, 0 < G.degree v)
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (side : V → Bool) (hside : ProperColor G side) (u ℓ : ℕ) (j : C.ErrorIndex hN f p) :
    orientedProb G (C.source _ (C.fullFold hN f p)) side (C.sourceColor _ (C.fullFold hN f p))
      (fun φ => Function.Injective φ ∧ C.errorEvent G hN f p u ℓ j φ) ≤ C.errorCost G hN f p side u ℓ j := by
  rcases j with (j | j) | e
  · have hh := C.source_tail_le G hG j.property.2.2 (C.parentFold hN f p j.property.2.1)
      (C.fullFold hN f p) (C.full_source_tree hN f p)
      (C.parentCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ j.property.2.1)
        (Finset.union_subset_union_right j.property.1)) (fun _ => rfl) side hside (fun _ => True) u
    simp only [true_and, errorEvent, errorCost, labelTail, parentLabel, parentFrame, Function.comp_def] at hh ⊢
    convert hh using 1
    apply orientedProb_congr
    intro φ
    apply and_congr Iff.rfl
    apply Iff.of_eq
    congr 1

  · have hh := C.source_tail_le G hG j.property.2.2 Fold.ordinary
      (C.fullFold hN f p) (C.full_source_tree hN f p)
      (C.ordinaryInsideCopy hN f p j.property.1 j.property.2.1) (fun _ => rfl) side hside (fun _ => True) u
    simpa only [true_and, errorEvent, errorCost, labelTail, ordinaryLabel, Function.comp_def] using hh
  · have hh := oriented_injective_subtree_event_le G hG (C.full_source_tree hN f p)
      CommonNeighbor.P2_isTree.connected e side (C.sourceColor _ (C.fullFold hN f p)) hside
      (C.sourceColor_proper _ _) (fun φ => CommonNeighbor.Heavy G ℓ (φ (some false)) (φ (some true)))
    rw [C.path_color hN f p e] at hh
    apply hh.trans
    apply orientedProb_mono
    intro φ hφ
    exact ⟨hφ.1,hφ.2.2⟩

/-- Both prescribed P2 tails are retained; no orientation is silently dropped. -/
def p2Error (_C : Core A B) (side : V → Bool) (ℓ : ℕ) : ℝ :=
  CommonNeighbor.P2Tail G side false ℓ + CommonNeighbor.P2Tail G side true ℓ

lemma error_sum_le {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (side : V → Bool) (u ℓ : ℕ) :
    (∑ j, C.errorCost G hN f p side u ℓ j) ≤
      (∑ j : C.ParentIndex p, C.labelTail G side (C.parentLabel hN f p j) u) +
      (∑ j : C.OrdinaryIndex p, C.labelTail G side (C.ordinaryLabel p j) u) +
      Fintype.card (C.PathIndex hN f p) * C.p2Error G side ℓ := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply add_le_add le_rfl
  have hb (e : C.PathIndex hN f p) : C.errorCost G hN f p side u ℓ (.inr e) ≤ C.p2Error G side ℓ := by
    dsimp [errorCost,p2Error]
    cases C.sourceColor _ (C.fullFold hN f p) (e none)
    · exact le_add_of_nonneg_right (CommonNeighbor.P2Tail_nonneg G side true ℓ)
    · exact le_add_of_nonneg_left (CommonNeighbor.P2Tail_nonneg G side false ℓ)
  calc
    _ ≤ ∑ _e : C.PathIndex hN f p, C.p2Error G side ℓ := Finset.sum_le_sum (fun e _ => hb e)
    _ = _ := by simp

/-- The scalar whole-pendant cut term, with its exact literal density mass. -/
def cleanTerm {N : Finset (A ⊕ B)} (p : C.Port N) (d : ℝ) (u ℓ : ℕ) : ℝ :=
  2 * (fibreConstant (C.pendant p).card u (max u ℓ) : ℝ) *
    (Fintype.card V : ℝ)^(C.mass (C.pendant p) - (C.pendant p).card) / d^(C.mass (C.pendant p))

/-- The complete universal one-step tail inequality (E). Geometric source,
physical restoration, proper-state cover, and marginal facts are all proved.
The P2 coefficient is finite and independent of the cutoff ℓ. -/
theorem tail_step [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hM : C.Admissible (N ∪ C.pendant p)) (q u ℓ : ℕ) (hu : 0 < u) (hℓ : 0 < ℓ)
    (hbudget : ∀ K (hK : K ⊆ C.pendant p) (_hyK : Sum.inl p.val ∈ K),
      C.Admissible (N ∪ K) → C.restorationQ hN p hK u ≤ q)
    (side : V → Bool) (hside : ProperColor G side) :
    C.tail G N f side q ≤
      (Nat.choose (Fintype.card (C.SourceVertex _ (C.fullFold hN f p))) 2 : ℝ)/d +
      C.cleanTerm (V := V) p d u ℓ +
      (∑ j : C.ParentIndex p, C.labelTail G side (C.parentLabel hN f p j) u) +
      (∑ j : C.OrdinaryIndex p, C.labelTail G side (C.ordinaryLabel p j) u) +
      Fintype.card (C.PathIndex hN f p) * C.p2Error G side ℓ := by
  let : DecidableEq (C.SourceVertex _ (C.fullFold hN f p)) := Classical.decEq _
  let T := C.source _ (C.fullFold hN f p)
  let σ := C.sourceColor _ (C.fullFold hN f p)
  let Input (φ : C.SourceVertex _ (C.fullFold hN f p) → V) :=
    Ample (C.pattern N) G ((φ ∘ C.inputCopy hN f p Finset.subset_union_left
      (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f) q
  let Cut := C.Selected G hN f p q u ℓ
  let Bad := C.errorEvent G hN f p u ℓ
  have hext := C.input_tail_extension G hG hd hmin hN f p side hside q
  have hcut := C.selected_cut_closed G hG hd hmin hN f p hM q u ℓ hu hℓ hbudget side Cut (fun _ h => h)
  have hbad : orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∃ j, Bad j φ) ≤
      ∑ j, C.errorCost G hN f p side u ℓ j := by
    calc
      _ = orientedProb G T side σ (fun φ => ∃ j, Function.Injective φ ∧ Bad j φ) := by
        apply orientedProb_congr
        intro φ
        exact exists_and_left.symm
      _ ≤ ∑ j, orientedProb G T side σ (fun φ => Function.Injective φ ∧ Bad j φ) :=
        by
          simpa only [orientedProb] using
            eventMass_union_le (orientedWeight_nonneg G T side σ)
              (fun j : C.ErrorIndex hN f p => fun φ => Function.Injective φ ∧ Bad j φ)
      _ ≤ _ := Finset.sum_le_sum (fun j _ => C.error_mass_le G hG hN f p side hside u ℓ j)
  have hsplit : orientedProb G T side σ (fun φ => Function.Injective φ ∧ Input φ) ≤
      orientedProb G T side σ Cut + orientedProb G T side σ (fun φ => Function.Injective φ ∧ ∃ j, Bad j φ) := by
    rw [← supported_event_eq G T side σ (fun φ => Function.Injective φ ∧ Input φ)]
    calc
      _ ≤ orientedProb G T side σ (fun φ => Cut φ ∨ (Function.Injective φ ∧ ∃ j, Bad j φ)) := by
        apply orientedProb_mono
        intro φ hφ
        by_cases hb : ∃ j, Bad j φ
        · exact Or.inr ⟨hφ.2.2.1,hb⟩
        · exact Or.inl (C.selected_of_no_errors G hN f p q u ℓ φ hφ.1 hφ.2.2.1 hφ.2.2.2 (not_exists.mp hb))
      _ ≤ _ := eventMass_or_le (orientedWeight_nonneg G T side σ) _ _
  have hsum := C.error_sum_le G hN f p side u ℓ
  change C.tail G N f side q ≤ orientedProb G T side σ (fun φ => Function.Injective φ ∧ Input φ) + _ at hext
  change orientedProb G T side σ Cut ≤ C.cleanTerm (V := V) p d u ℓ at hcut
  linarith

end Erdos571.CoronaFrontier.Core
