import Submission.CoronaUpperCleaning

/-!
# Whole-target mass ledger and finite elimination to retained one-port tails

The entire initial inequality is proved here from selected physical counts.
Every occurrence has its actual source marginal. The finite substitution
coefficient and the P2 coefficient are independent of the P2 cutoff.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree RootedGraph RootedPacking TreeCut
variable {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] (C : Core A B)
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Whole-target term, with the actual target edge count. -/
def wholeCleanTerm (d : ℝ) (t q ℓ : ℕ) : ℝ :=
  2 * (fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) : ℝ) *
    (Fintype.card V : ℝ)^(Fintype.card A-1) / d^C.target.edgeFinset.card

lemma whole_selected_count (side : V → Bool) (q ℓ t : ℕ) (ht : 0 < t) (hq : 0 < q) (hℓ : 0 < ℓ)
    (hfree : ¬C.OrientedPower G side t) :
    homEventCount G C.target (C.WholeSelected G side q ℓ) ≤
      fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) * (Fintype.card V)^Fintype.card A := by
  let F := univ.filter (C.WholeSelected G side q ℓ)
  have hb : F.card ≤ fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) *
      (univ : Finset (A → V)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to
      (f := fun φ : C.TargetVertex → V => fun a : A => φ (.inl a)) (s := F)
      (fun _ _ => mem_univ _) (fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ))
    intro w _
    apply C.whole_family_bound G side q ℓ t ht hq hℓ hfree
    · intro φ hφ
      exact (mem_filter.mp (mem_filter.mp hφ).1).2
    · intro φ hφ ψ hψ a
      exact (congrFun (mem_filter.mp hφ).2 a).trans (congrFun (mem_filter.mp hψ).2 a).symm
  have he : homEventCount G C.target (C.WholeSelected G side q ℓ) = F.card := by
    unfold homEventCount
    congr 1
    ext φ
    simp only [F,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h.hom,h⟩⟩
  rw [he]
  simpa using hb

/-- The stationary whole-target bound follows from the physical fibre counts. -/
theorem whole_selected_mass [Nonempty V] [Nonempty A]
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (side : V → Bool) (q ℓ t : ℕ) (ht : 0 < t) (hq : 0 < q) (hℓ : 0 < ℓ)
    (hfree : ¬C.OrientedPower G side t) :
    orientedProb G C.target side C.color (C.WholeSelected G side q ℓ) ≤
      C.wholeCleanTerm (V := V) d t q ℓ := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn1 : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : 1 ≤ C.target.edgeFinset.card := by
    have hc := C.target_tree.card_edgeFinset
    have ha : 0 < Fintype.card A := Fintype.card_pos
    simp only [TargetVertex,Fintype.card_sum] at hc
    omega
  have hc : (homEventCount G C.target (C.WholeSelected G side q ℓ) : ℝ) ≤
      fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) * (Fintype.card V : ℝ)^Fintype.card A := by
    exact_mod_cast C.whole_selected_count G side q ℓ t ht hq hℓ hfree
  calc
    _ ≤ 2 * prob G C.target (C.WholeSelected G side q ℓ) := orientedProb_le_two _ _ _ _ _
    _ ≤ 2 * ((homEventCount G C.target (C.WholeSelected G side q ℓ) : ℝ) /
        ((Fintype.card V : ℝ)*d^C.target.edgeFinset.card)) :=
      mul_le_mul_of_nonneg_left (prob_le_homEventCount_div G hd hmin C.target_tree he _) (by norm_num)
    _ ≤ 2 * ((fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) *
        (Fintype.card V : ℝ)^Fintype.card A) / ((Fintype.card V : ℝ)*d^C.target.edgeFinset.card)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by positivity)) (by norm_num)
    _ ≤ 2 * ((fibreConstant (Fintype.card (A ⊕ B)) t (max q ℓ) *
        ((Fintype.card V : ℝ)*(Fintype.card V : ℝ)^(Fintype.card A-1))) /
          ((Fintype.card V : ℝ)*d^C.target.edgeFinset.card)) := by
      gcongr
      exact pow_le_mul_pred hn1 _
    _ = _ := by unfold wholeCleanTerm; field_simp

abbrev WholeError := C.WholeOrdinary ⊕ Copy CommonNeighbor.P2 C.target

def wholeErrorEvent (q ℓ : ℕ) : C.WholeError → (C.TargetVertex → V) → Prop
  | .inl j, φ => Ample (C.pattern j.val) G (fun r => φ (C.patternVertex j.val (.inl r))) q
  | .inr e, φ => CommonNeighbor.Heavy G ℓ (φ (e (some false))) (φ (e (some true)))

def wholeErrorCost (side : V → Bool) (q ℓ : ℕ) : C.WholeError → ℝ
  | .inl j => C.labelTail G side (C.wholeLabel j) q
  | .inr e => CommonNeighbor.P2Tail G side (C.color (e none)) ℓ

lemma ordinary_output_target (N : Finset (A ⊕ B)) (r : C.Root N) :
    (C.output N Fold.ordinary r).val = C.patternVertex N (.inl r) := by
  cases r <;> rfl

/-- Drop full-source injectivity before using the exact connected marginal. -/
theorem whole_error_mass_le (hG : ∀ v, 0 < G.degree v) (side : V → Bool)
    (hside : ProperColor G side) (q ℓ : ℕ) (j : C.WholeError) :
    orientedProb G C.target side C.color
      (fun φ => Function.Injective φ ∧ C.wholeErrorEvent G q ℓ j φ) ≤
        C.wholeErrorCost G side q ℓ j := by
  cases j with
  | inl j =>
    have hh := oriented_injective_subtree_event_le G hG C.target_tree
      (C.source_connected j.property.connected Fold.ordinary) (C.sourceCopy j.val Fold.ordinary)
      side C.color hside C.color_proper
      (fun ψ => Ample (C.pattern j.val) G (ψ ∘ C.output j.val Fold.ordinary) q)
    change orientedProb G C.target side C.color
      (fun φ => Function.Injective φ ∧ Ample (C.pattern j.val) G
        (fun r => φ (C.output j.val Fold.ordinary r).val) q) ≤
        C.labelTail G side (C.wholeLabel j) q at hh
    simpa only [wholeErrorEvent,wholeErrorCost,ordinary_output_target] using hh
  | inr e =>
    have hh := oriented_injective_subtree_event_le G hG C.target_tree CommonNeighbor.P2_isTree.connected
      e side C.color hside C.color_proper
      (fun ψ => CommonNeighbor.Heavy G ℓ (ψ (some false)) (ψ (some true)))
    rw [CoronaUpper.p2_color C.color C.color_proper e] at hh
    exact hh.trans (orientedProb_mono _ _ _ _ (fun _ h => ⟨h.1,h.2.2⟩))

/-- The initial scalar inequality in each prescribed orientation. -/
theorem whole_target_alternative [Nonempty V] [Nonempty A]
    (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (side : V → Bool) (hside : ProperColor G side) (q ℓ t : ℕ)
    (ht : 0 < t) (hq : 0 < q) (hℓ : 0 < ℓ) (hfree : ¬C.OrientedPower G side t) :
    1 ≤ (Nat.choose (Fintype.card C.TargetVertex) 2 : ℝ)/d +
      C.wholeCleanTerm (V := V) d t q ℓ +
      (∑ j : C.WholeOrdinary, C.labelTail G side (C.wholeLabel j) q) +
      Fintype.card (Copy CommonNeighbor.P2 C.target) * C.p2Error G side ℓ := by
  let : DecidableEq C.TargetVertex := Classical.decEq _
  let Bad := C.wholeErrorEvent G q ℓ
  let Clean := C.WholeSelected G side q ℓ
  have ht' := (eventMass_add_compl (orientedWeight G C.target side C.color) Function.Injective).trans
    (sum_orientedWeight G hG C.target_tree side C.color hside C.color_proper)
  have hcollision := oriented_collision_le_choose G hG hd hmin C.target_tree side C.color hside C.color_proper
  have hcut := C.whole_selected_mass G hd hmin side q ℓ t ht hq hℓ hfree
  have hbad : orientedProb G C.target side C.color (fun φ => Function.Injective φ ∧ ∃ j, Bad j φ) ≤
      ∑ j, C.wholeErrorCost G side q ℓ j := by
    calc
      _ = orientedProb G C.target side C.color (fun φ => ∃ j, Function.Injective φ ∧ Bad j φ) :=
        orientedProb_congr _ _ _ _ (fun _ => exists_and_left.symm)
      _ ≤ ∑ j, orientedProb G C.target side C.color (fun φ => Function.Injective φ ∧ Bad j φ) :=
        eventMass_union_le (orientedWeight_nonneg _ _ _ _) _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => C.whole_error_mass_le G hG side hside q ℓ j)
  have hsplit : orientedProb G C.target side C.color Function.Injective ≤
      orientedProb G C.target side C.color Clean +
        orientedProb G C.target side C.color (fun φ => Function.Injective φ ∧ ∃ j, Bad j φ) := by
    rw [← supported_event_eq G C.target side C.color Function.Injective]
    apply le_trans (orientedProb_mono G C.target side C.color (F := fun φ =>
      Clean φ ∨ (Function.Injective φ ∧ ∃ j, Bad j φ)) ?_)
      (eventMass_or_le (orientedWeight_nonneg _ _ _ _) _ _)
    intro φ hφ
    by_cases hb : ∃ j, Bad j φ
    · exact Or.inr ⟨hφ.2.2,hb⟩
    · exact Or.inl ⟨hφ.1,hφ.2.2,hφ.2.1,
        fun j => fun hj => hb ⟨.inl j,hj⟩,fun e => fun he => hb ⟨.inr e,he⟩⟩
  have hsum : (∑ j, C.wholeErrorCost G side q ℓ j) ≤
      (∑ j : C.WholeOrdinary, C.labelTail G side (C.wholeLabel j) q) +
        Fintype.card (Copy CommonNeighbor.P2 C.target) * C.p2Error G side ℓ := by
    rw [Fintype.sum_sum_type]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ _e : Copy CommonNeighbor.P2 C.target, C.p2Error G side ℓ := by
        apply Finset.sum_le_sum
        intro e _
        dsimp [wholeErrorCost,p2Error]
        cases C.color (e none)
        · exact le_add_of_nonneg_right (CommonNeighbor.P2Tail_nonneg G side true ℓ)
        · exact le_add_of_nonneg_left (CommonNeighbor.P2Tail_nonneg G side false ℓ)
      _ = _ := by simp
  change orientedProb G C.target side C.color Function.Injective +
    orientedProb G C.target side C.color (fun φ => ¬Function.Injective φ) = 1 at ht'
  change orientedProb G C.target side C.color Clean ≤ _ at hcut
  calc
    1 = orientedProb G C.target side C.color Function.Injective +
        orientedProb G C.target side C.color (fun φ => ¬Function.Injective φ) := ht'.symm
    _ ≤ (orientedProb G C.target side C.color Clean +
        orientedProb G C.target side C.color (fun φ => Function.Injective φ ∧ ∃ j, Bad j φ)) +
        (Nat.choose (Fintype.card C.TargetVertex) 2 : ℝ)/d := add_le_add hsplit hcollision
    _ ≤ (C.wholeCleanTerm (V := V) d t q ℓ + ∑ j, C.wholeErrorCost G side q ℓ j) +
        (Nat.choose (Fintype.card C.TargetVertex) 2 : ℝ)/d := add_le_add (add_le_add hcut hbad) le_rfl
    _ ≤ (C.wholeCleanTerm (V := V) d t q ℓ +
        ((∑ j : C.WholeOrdinary, C.labelTail G side (C.wholeLabel j) q) +
          Fintype.card (Copy CommonNeighbor.P2 C.target) * C.p2Error G side ℓ)) +
        (Nat.choose (Fintype.card C.TargetVertex) 2 : ℝ)/d := add_le_add (add_le_add le_rfl hsum) le_rfl
    _ = _ := by simp only [← Nat.card_eq_fintype_card]; ring

/-- All thresholds precede the P2 cutoff. -/
def wholeThreshold (r : A ⊕ B) (Q : ℕ) : ℕ := univ.sup (C.threshold r Q) + 1

lemma threshold_le_whole (r : A ⊕ B) (Q : ℕ) (v : C.Label) :
    C.threshold r Q v ≤ C.wholeThreshold r Q :=
  (Finset.le_sup (f := C.threshold r Q) (mem_univ v)).trans (Nat.le_succ _)

def wholeWeight (r : A ⊕ B) : ℝ :=
  ∑ j : C.WholeOrdinary, (C.dagScale r : ℝ)^(C.labelRank r (C.wholeLabel j)+1)

lemma wholeWeight_nonneg (r : A ⊕ B) : 0 ≤ C.wholeWeight r := by
  unfold wholeWeight
  exact Finset.sum_nonneg (fun _ _ => by positivity)

def retainedMass (side : V → Bool) (Q : ℕ) : ℝ :=
  ∑ v ∈ univ.filter C.Retained, C.labelTail G side v Q

/-- Complete substitution into the initial experiment, retaining actual
folded one-port sources rather than replacing them by ordinary sources. -/
theorem whole_frontier_bound [Nonempty V] [Nonempty A]
    (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (side : V → Bool) (hside : ProperColor G side) (r : A ⊕ B) (Q ℓ t : ℕ)
    (ht : 0 < t) (hℓ : 0 < ℓ) (hfree : ¬C.OrientedPower G side t) :
    1 ≤ (Nat.choose (Fintype.card C.TargetVertex) 2 : ℝ)/d +
      C.wholeCleanTerm (V := V) d t (C.wholeThreshold r Q) ℓ +
      C.wholeWeight r * ((∑ v, C.localError G r Q ℓ d side v) + C.retainedMass G side Q) +
      Fintype.card (Copy CommonNeighbor.P2 C.target) * C.p2Error G side ℓ := by
  have hq : 0 < C.wholeThreshold r Q := by unfold wholeThreshold; omega
  have hh := C.whole_target_alternative G hG hd hmin side hside (C.wholeThreshold r Q) ℓ t ht hq hℓ hfree
  apply hh.trans
  gcongr
  calc
    _ ≤ ∑ j : C.WholeOrdinary, (C.dagScale r : ℝ)^(C.labelRank r (C.wholeLabel j)+1) *
        ((∑ v, C.localError G r Q ℓ d side v) + C.retainedMass G side Q) := by
      apply Finset.sum_le_sum
      intro j _
      exact (C.labelTail_antitone G side _ (C.threshold_le_whole r Q _)).trans
        (C.frontier_elimination G hG r Q ℓ hℓ hd hmin side hside _)
    _ = _ := by rw [← Finset.sum_mul]; rfl

end Erdos571.CoronaFrontier.Core
