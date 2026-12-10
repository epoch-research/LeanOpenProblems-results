import Submission.StarWindowColorMasks
import Submission.StarWindowMaskAdapted

/-! # Full whole-color masks and their omission-monotone diets

The sets here are frozen from the entire original returned color, not from
only the cycles touched by a later host visit. Whole-atom restriction is the
only later operation considered in this module.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowDiet
open StarWindow StarWindowAtom StarWindowReturn StarWindowColor
variable {W : Type*} [Fintype W] [DecidableEq W]

def endpointColumn (R : SimpleGraph W) [DecidableRel R.Adj] (T : Finset W) (u : W) : ℝ :=
  ∑ t ∈ T, if R.Adj t u then 1 / (R.degree t : ℝ) else 0

structure Control (R : SimpleGraph W) [DecidableRel R.Adj] (T D : Finset W) : Prop where
  disjoint : Disjoint T D
  column : ∀ u, endpointColumn R T u ≤ 1/256
  row : ∀ u, maskDegree R (T ∪ D) u ≤ (1/64 : ℝ) * (R.degree u : ℝ)
  spectral : ∀ f, smoothedMask R (T ∪ D) f ≤ (1/64 : ℝ) * energy R f

lemma column_mono (R : SimpleGraph W) [DecidableRel R.Adj] {S T : Finset W} (h : S ⊆ T) (u : W) :
    endpointColumn R S u ≤ endpointColumn R T u := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro t _ _
  split_ifs <;> positivity
lemma row_mono (R : SimpleGraph W) [DecidableRel R.Adj] {S T : Finset W} (h : S ⊆ T) (u : W) :
    maskDegree R S u ≤ maskDegree R T u := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro t _ _
  split_ifs <;> norm_num
lemma spectral_mono (R : SimpleGraph W) [DecidableRel R.Adj] {S T : Finset W} (h : S ⊆ T) (f : W → ℝ) :
    smoothedMask R S f ≤ smoothedMask R T f :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun v _ _ => starEnergy_nonneg R (average R f) v)

/-- Whole-atom deletions can never spoil any of the three diets. -/
theorem Control.mono {R : SimpleGraph W} [DecidableRel R.Adj] {T D T' D' : Finset W}
    (hc : Control R T D) (hT : T' ⊆ T) (hD : D' ⊆ D) : Control R T' D' where
  disjoint := hc.disjoint.mono hT hD
  column u := (column_mono R hT u).trans (hc.column u)
  row u := (row_mono R (Finset.union_subset_union hT hD) u).trans (hc.row u)
  spectral f := (spectral_mono R (Finset.union_subset_union hT hD) f).trans (hc.spectral f)

variable {V I H C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [DecidableEq H] [DecidableEq C]
variable {G : SimpleGraph V} {S : Finset V} {home : V → Option H} {P : Partition G S}
variable (F : Frozen P home I) (e : W ↪ V)

def atomTerminals (i : I) : Finset W := Finset.univ.filter fun v => e v ∈ (F.paths i).endpoints
def atomShadows (i : I) : Finset W := Finset.univ.filter fun v => e v ∈ F.oldInteriors i
def atomMask (i : I) : Finset W := atomTerminals F e i ∪ atomShadows F e i

def terminals (J : Finset I) (color : I → C) (c : C) : Finset W :=
  (J.filter fun i => color i = c).biUnion (atomTerminals F e)
def shadows (J : Finset I) (color : I → C) (c : C) : Finset W :=
  (J.filter fun i => color i = c).biUnion (atomShadows F e)

def fullMask (J : Finset I) (color : I → C) (c : C) : Finset W :=
  terminals F e J color c ∪ shadows F e J color c

@[simp] lemma mem_atomTerminals (i : I) (v : W) : v ∈ atomTerminals F e i ↔ e v ∈ (F.paths i).endpoints := by
  simp [atomTerminals]
@[simp] lemma mem_atomShadows (i : I) (v : W) : v ∈ atomShadows F e i ↔ e v ∈ F.oldInteriors i := by
  simp [atomShadows]
@[simp] lemma mem_atomMask (i : I) (v : W) : v ∈ atomMask F e i ↔
    e v ∈ (F.paths i).endpoints ∨ e v ∈ F.oldInteriors i := by simp [atomMask]

lemma mask_card (i : I) : (atomMask F e i).card ≤ 4 := by
  have hs : ∀ v ∈ atomMask F e i, e v ∈ F.fullMask Finset.univ i := by
    intro v hv
    simpa [Frozen.fullMask, Frozen.terminalMask, Frozen.shadowMask] using (mem_atomMask F e i v).mp hv
  exact (Finset.card_le_card_of_injOn e hs (fun _ _ _ _ he => e.injective he)).trans
    (F.fullMask_card Finset.univ i)

lemma fullMask_eq_union (J : Finset I) (color : I → C) (c : C) :
    fullMask F e J color c = (J.filter fun i => color i = c).biUnion (atomMask F e) := by
  ext v
  simp [fullMask, terminals, shadows, atomMask]
  aesop

lemma terminals_mono {J K : Finset I} (h : J ⊆ K) (color : I → C) (c : C) :
    terminals F e J color c ⊆ terminals F e K color c :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset_filter _ h)
lemma shadows_mono {J K : Finset I} (h : J ⊆ K) (color : I → C) (c : C) :
    shadows F e J color c ⊆ shadows F e K color c :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset_filter _ h)
lemma fullMask_mono {J K : Finset I} (h : J ⊆ K) (color : I → C) (c : C) :
    fullMask F e J color c ⊆ fullMask F e K color c :=
  Finset.union_subset_union (terminals_mono F e h color c) (shadows_mono F e h color c)

lemma proper_disjoint (J : Finset I) (color : I → C) (hc : Proper F.paths color) (c : C) :
    Disjoint (terminals F e J color c) (shadows F e J color c) := by
  apply Finset.disjoint_left.mpr
  intro v hvT hvD
  obtain ⟨i,hi,hvi⟩ := Finset.mem_biUnion.mp hvT
  obtain ⟨j,hj,hvj⟩ := Finset.mem_biUnion.mp hvD
  have hvi' := (mem_atomTerminals F e i v).mp hvi
  have hvj' := (mem_atomShadows F e j v).mp hvj
  by_cases hij : i=j
  · subst j
    exact Finset.disjoint_left.mp (F.oldInteriors_disjoint_endpoints i) hvj' hvi'
  · exact Finset.disjoint_left.mp (hc i j hij ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm))
      ((F.paths i).endpoints_subset hvi') (F.oldInteriors_subset_support j hvj')

/-- Adapter used AFTER any whole-atom parity omission. It keeps the whole
retained color, including later shadow-only untouched cycles. -/
theorem whole_atom_omission {R : SimpleGraph W} [DecidableRel R.Adj]
    {J K : Finset I} (h : J ⊆ K) (color : I → C) (c : C)
    (hc : Control R (terminals F e K color c) (shadows F e K color c)) :
    Control R (terminals F e J color c) (shadows F e J color c) :=
  hc.mono (terminals_mono F e h color c) (shadows_mono F e h color c)

lemma endpoint_occurrence_mono {J K : Finset I} (h : J ⊆ K) (v : V) :
    F.endpointCount J v ≤ F.endpointCount K v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)
end StarWindowDiet
