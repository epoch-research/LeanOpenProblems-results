import Submission.CoronaFrontierDensity

/-!
# Finite substitution down the actual frontier DAG

A universal finite-DAG lemma is instantiated with the proved corona selector,
actual lower labels, and ranked tail inequalities. The substitution constant
is purely geometric and is chosen before all P2 cutoffs and tolerances.
This closes the nonterminal source alphabet onto the retained one-port tails.
It is not yet the smaller-corona reservoir induction for the extremal upper.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier
open SimpleGraph Finset StationaryTree TreeCut

/-- Finite structural substitution. Repeated children are allowed and are
counted with multiplicity. No smallness of intermediate errors is inferred. -/
theorem finite_dag_bound {L : Type*} [Fintype L]
    (rank : L → ℕ) (retained : L → Prop) (Child : L → Type*) [∀ v, Fintype (Child v)]
    (next : ∀ v, Child v → L) (hnext : ∀ v, ¬retained v → ∀ c, rank (next v c) < rank v)
    (M : ℕ) (hM : 1 ≤ M) (hcard : ∀ v, Fintype.card (Child v) + 1 ≤ M)
    (a x : L → ℝ) (ha : ∀ v, 0 ≤ a v) (hx : ∀ v, 0 ≤ x v)
    (hstep : ∀ v, ¬retained v → x v ≤ a v + ∑ c : Child v, x (next v c)) :
    ∀ v, x v ≤ (M : ℝ)^(rank v+1) *
      ((∑ w, a w) + ∑ w ∈ univ.filter retained, x w) := by
  let S := (∑ w, a w) + ∑ w ∈ univ.filter retained, x w
  have hS : 0 ≤ S := add_nonneg (Finset.sum_nonneg (fun w _ => ha w))
    (Finset.sum_nonneg (fun w _ => hx w))
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have haS (v : L) : a v ≤ S := by
    have hh : a v ≤ ∑ w, a w := Finset.single_le_sum (fun w _ => ha w) (mem_univ v)
    have hn : 0 ≤ ∑ w ∈ univ.filter retained, x w := Finset.sum_nonneg (fun w _ => hx w)
    dsimp [S]
    linarith
  have hxS (v : L) (hv : retained v) : x v ≤ S := by
    have hh : x v ≤ ∑ w ∈ univ.filter retained, x w :=
      Finset.single_le_sum (fun w _ => hx w) (by simp [hv])
    have hn : 0 ≤ ∑ w, a w := Finset.sum_nonneg (fun w _ => ha w)
    dsimp [S]
    linarith
  have hSP (n : ℕ) : S ≤ (M : ℝ)^n*S := by
    have hh := one_le_pow₀ hMr (n := n)
    nlinarith
  suffices ∀ n v, rank v = n → x v ≤ (M : ℝ)^(n+1)*S from fun v => this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hrv
    by_cases hv : retained v
    · exact (hxS v hv).trans (hSP _)
    · have hchild (c : Child v) : x (next v c) ≤ (M : ℝ)^n*S := by
        have hr : rank (next v c) < n := hrv ▸ hnext v hv c
        have hh := ih _ hr (next v c) rfl
        have hp := pow_le_pow_right₀ hMr (Nat.succ_le_iff.mpr hr)
        exact hh.trans (mul_le_mul_of_nonneg_right hp hS)
      have hsum : (∑ c : Child v, x (next v c)) ≤ Fintype.card (Child v) * ((M : ℝ)^n*S) := by
        calc
          _ ≤ ∑ _c : Child v, (M : ℝ)^n*S := Finset.sum_le_sum (fun c _ => hchild c)
          _ = _ := by simp
      have hc : (Fintype.card (Child v) : ℝ) + 1 ≤ M := by exact_mod_cast hcard v
      have hP : 0 ≤ (M : ℝ)^n*S := mul_nonneg (pow_nonneg (by positivity) _) hS
      have hb := mul_le_mul_of_nonneg_right hc hP
      have hs := hSP n
      have hv' := hstep v hv
      have he : (M : ℝ)^(n+1)*S = M*((M : ℝ)^n*S) := by rw [pow_succ]; ring
      rw [he]
      nlinarith [haS v]

namespace Core
universe uA uB uL
variable {A : Type uA} {B : Type uB} [Fintype A] [Fintype B] (C : Core A B)

instance labelFintype : Fintype C.Label := Fintype.ofFinite _

def Retained (v : C.Label) : Prop := Fintype.card (C.Port v.1.val) = 1

/-- A finite child type bundled with its actual label map. Bundling keeps the
nonterminal branch definitionally aligned, without heterogeneous casts. -/
structure ChildCatalogue (L : Type uL) where
  Index : Type uL
  fintype : Fintype Index
  next : Index → L

/-- Terminal labels have no children; all other children are actual registered
parents or ordinary components of the chosen downward pendant. -/
def childCatalogue (r : A ⊕ B) (v : C.Label) : ChildCatalogue C.Label :=
  if hv : C.Retained v then
    ⟨PEmpty, inferInstance, PEmpty.elim⟩
  else
    ⟨C.ParentIndex (C.frontier r v hv) ⊕ C.OrdinaryIndex (C.frontier r v hv),
      inferInstance, Sum.elim (C.parentLabel v.1.property v.2 (C.frontier r v hv))
        (C.ordinaryLabel (C.frontier r v hv))⟩

def Children (r : A ⊕ B) (v : C.Label) : Type (max uA uB) :=
  (C.childCatalogue r v).Index

instance childrenFintype (r : A ⊕ B) (v : C.Label) : Fintype (C.Children r v) :=
  (C.childCatalogue r v).fintype

def nextLabel (r : A ⊕ B) (v : C.Label) : C.Children r v → C.Label :=
  (C.childCatalogue r v).next

lemma nextLabel_lower (r : A ⊕ B) (v : C.Label) (hv : ¬C.Retained v) (c : C.Children r v) :
    C.labelRank r (C.nextLabel r v c) < C.labelRank r v := by
  revert c
  simp only [Children, nextLabel, childCatalogue]
  rw [dif_neg hv]
  intro c
  rcases c with c | c
  · exact (C.catalogue_closure r v hv).2.1 c
  · exact (C.catalogue_closure r v hv).2.2 c

/-- Purely geometric finite substitution coefficient. -/
def dagScale (r : A ⊕ B) : ℕ := (univ.sup (fun v : C.Label => Fintype.card (C.Children r v))) + 1

lemma dagScale_pos (r : A ⊕ B) : 1 ≤ C.dagScale r := by unfold dagScale; omega

lemma children_card_le (r : A ⊕ B) (v : C.Label) : Fintype.card (C.Children r v)+1 ≤ C.dagScale r := by
  unfold dagScale
  exact Nat.add_le_add_right
    (Finset.le_sup (f := fun w : C.Label => Fintype.card (C.Children r w)) (mem_univ v)) 1

lemma children_sum (r : A ⊕ B) (v : C.Label) (hv : ¬C.Retained v) (F : C.Label → ℝ) :
    (∑ c : C.Children r v, F (C.nextLabel r v c)) =
      (∑ j : C.ParentIndex (C.frontier r v hv), F (C.parentLabel v.1.property v.2 (C.frontier r v hv) j)) +
      (∑ j : C.OrdinaryIndex (C.frontier r v hv), F (C.ordinaryLabel (C.frontier r v hv) j)) := by
  unfold nextLabel Children childrenFintype childCatalogue
  rw [dif_neg hv]
  exact Fintype.sum_sum_type _

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The only errors retained after finite substitution: one-source collision,
actual P2 tails, and the exact complete-pendant clean term. -/
def localError (r : A ⊕ B) (Q ℓ : ℕ) (d : ℝ) (side : V → Bool) (v : C.Label) : ℝ :=
  if hv : C.Retained v then 0 else
    (Nat.choose (Fintype.card (C.SourceVertex _ (C.fullFold v.1.property v.2 (C.frontier r v hv)))) 2 : ℝ)/d +
    C.cleanTerm (V := V) (C.frontier r v hv) d (C.lowerThreshold r Q v.1.val) ℓ +
    Fintype.card (C.PathIndex v.1.property v.2 (C.frontier r v hv)) * C.p2Error G side ℓ

lemma localError_nonneg (r : A ⊕ B) (Q ℓ : ℕ) {d : ℝ} (hd : 0 < d) (side : V → Bool) (v : C.Label) :
    0 ≤ C.localError G r Q ℓ d side v := by
  unfold localError
  split_ifs with hv
  · exact le_rfl
  · have hp : 0 ≤ C.p2Error G side ℓ := add_nonneg
      (CommonNeighbor.P2Tail_nonneg G side false ℓ) (CommonNeighbor.P2Tail_nonneg G side true ℓ)
    have hc : 0 ≤ C.cleanTerm (V := V) (C.frontier r v hv) d (C.lowerThreshold r Q v.1.val) ℓ := by
      unfold cleanTerm
      positivity
    positivity

lemma local_tail_recurrence [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    (r : A ⊕ B) (Q ℓ : ℕ) (hℓ : 0 < ℓ) {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (side : V → Bool) (hside : ProperColor G side) (v : C.Label) (hv : ¬C.Retained v) :
    C.labelTail G side v (C.threshold r Q v) ≤ C.localError G r Q ℓ d side v +
      ∑ c : C.Children r v, C.labelTail G side (C.nextLabel r v c) (C.threshold r Q (C.nextLabel r v c)) := by
  have hh := C.ranked_tail_step G hG hd hmin v.1.property v.2 (C.frontier r v hv)
    (C.frontier_parent_admissible r v hv) r (C.frontier_down r v hv) hv Q ℓ hℓ side hside
  rw [C.children_sum r v hv (fun w => C.labelTail G side w (C.threshold r Q w))]
  unfold localError
  rw [dif_neg hv]
  convert hh using 1; ring

/-- Universal finite source-alphabet elimination. The multiplier depends only
on labelled finite geometry and the chosen global root. All surviving tails
are one-port labels at the SAME prescribed Q; all cut errors are actual whole
pendants. This theorem is not conditional on an unproved cover or source fact. -/
theorem frontier_elimination [Nonempty V] (hG : ∀ v, 0 < G.degree v)
    (r : A ⊕ B) (Q ℓ : ℕ) (hℓ : 0 < ℓ) {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    (side : V → Bool) (hside : ProperColor G side) (v : C.Label) :
    C.labelTail G side v (C.threshold r Q v) ≤ (C.dagScale r : ℝ)^(C.labelRank r v+1) *
      ((∑ w, C.localError G r Q ℓ d side w) +
        ∑ w ∈ univ.filter C.Retained, C.labelTail G side w Q) := by
  have hh := finite_dag_bound (C.labelRank r) C.Retained (C.Children r) (C.nextLabel r)
    (C.nextLabel_lower r) (C.dagScale r) (C.dagScale_pos r) (C.children_card_le r)
    (C.localError G r Q ℓ d side) (fun v => C.labelTail G side v (C.threshold r Q v))
    (C.localError_nonneg G r Q ℓ hd side) (fun v => C.tail_nonneg G v.1.val v.2 side _)
    (C.local_tail_recurrence G hG r Q ℓ hℓ hd hmin side hside) v
  have he : (∑ w ∈ univ.filter C.Retained, C.labelTail G side w (C.threshold r Q w)) =
      ∑ w ∈ univ.filter C.Retained, C.labelTail G side w Q := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : Fintype.card (C.Port w.1.val) = 1 := (Finset.mem_filter.mp hw).2
    rw [threshold, if_pos hw']
  rwa [he] at hh

end Core
end Erdos571.CoronaFrontier
