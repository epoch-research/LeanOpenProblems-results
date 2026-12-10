import Submission.Suspension24

/-! Actual finite clipped rosters on the unit suspension. The slope and marks
remain unchanged. The physical intercept, unlike a scalar mark, incorporates the
bounded residual phase. No assertion of convergence of a weak process is used. -/
noncomputable section
namespace E101SuspRoster24
open Set Function Filter MeasureTheory E101Susp24
open scoped ENNReal Topology
variable {I X : Type*}

def static {A : Type*} (a : X → I → A) (z : Phase × X) := a z.2
def intercept (m b : X → I → ℝ) (z : Phase × X) (i : I) := b z.2 i + m z.2 i * (point z.1).1 - (point z.1).2

theorem static_cov {T : Site → X → X} {idx : Site → X → I → I} {A : Type*} {a : X → I → A}
    (h : ∀ n x i, a (T n x) i = a x (idx n x i)) (t : Plane) (z : Phase × X) (i : I) :
    static a (step T t z) i = static a z (lifted idx t z i) := h ..

/-- General transported mark, including a subspace, scale-free vector, or
permutation-valued label reindexing. -/
theorem lifted_comp {T : Site → X → X} {A : Type*} {a : Site → X → A} (f : A → A → A)
    (h : ∀ n u x, f (a n (T u x)) (a u x) = a (n+u) x) (t u : Plane) (z : Phase × X) :
    f (lifted a t (step T u z)) (lifted a u z) = lifted a (t+u) z := by dsimp only [lifted,step]; rw [h,jump_add]

theorem intercept_cov {T : Site → X → X} {idx : Site → X → I → I} {m b : X → I → ℝ}
    (hm : ∀ n x i, m (T n x) i = m x (idx n x i))
    (hb : ∀ n x i, b (T n x) i = b x (idx n x i) + m x (idx n x i) * (emb n).1 - (emb n).2)
    (t : Plane) (z : Phase × X) (i : I) :
    intercept m b (step T t z) i = intercept m b z (lifted idx t z i) + static m z (lifted idx t z i) * t.1 - t.2 := by
  dsimp only [intercept,step,lifted,static]
  rw [hm,hb,point_rot]
  dsimp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]; ring

def eventPos {J : Type*} (a : X → J → Plane) (z : Phase × X) (j : J) := a z.2 j - point z.1

theorem eventPos_cov {T : Site → X → X} {J : Type*} {idx : Site → X → J → J} {a : X → J → Plane}
    (h : ∀ n x j, a (T n x) j = a x (idx n x j) - emb n) (t : Plane) (z : Phase × X) (j : J) :
    eventPos a (step T t z) j = eventPos a z (lifted idx t z j) - t := by
  dsimp only [eventPos,step,lifted]; rw [h,point_rot]; abel

theorem event_incidence {J : Type*} (m b : X → I → ℝ) (a : X → J → Plane) (z : Phase × X) (i : I) (j : J) :
    (eventPos a z j).2 = static m z i * (eventPos a z j).1 + intercept m b z i ↔ (a z.2 j).2 = m z.2 i * (a z.2 j).1 + b z.2 i := by
  dsimp only [eventPos, intercept, static, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith only [h]

lemma abs_phase (p : UnitAddCircle) : |cell p| ≤ 1 := by have h:= cell_mem p; exact (abs_of_nonneg h.1).trans_le h.2.le
lemma intercept_sub_bound {m b : X → I → ℝ} {B : ℝ} (hm : ∀ x i, |m x i| ≤ B) (z : Phase × X) (i : I) :
    |intercept m b z i - b z.2 i| ≤ B+1 := by
  change |b z.2 i + m z.2 i * cell z.1.1 - cell z.1.2 - b z.2 i| ≤ B+1
  rw [show b z.2 i + m z.2 i * cell z.1.1 - cell z.1.2 - b z.2 i = m z.2 i * cell z.1.1 - cell z.1.2 by ring]
  refine (abs_sub ..).trans (add_le_add ?_ (abs_phase _))
  rw [abs_mul]; exact ((mul_le_mul_of_nonneg_left (abs_phase _) (abs_nonneg _)).trans (by simpa using hm z.2 i))

/-! `ids R x` is the FINITE roster of active original labels in `[-R,R]`.
For arbitrary masks, not every label is active; no renumbering is needed. -/
def ids (m b : X → I → ℝ) (B : ℝ) (old : ℝ → X → Finset I) (R : ℝ) (z : Phase × X) : Finset I :=
    (old (R+(B+1)) z.2).filter (fun i => |intercept m b z i| ≤ R)

variable {m b : X → I → ℝ} {B : ℝ} {old : ℝ → X → Finset I} {active : X → I → Prop}
variable (hm : ∀ x i, |m x i| ≤ B) (hids : ∀ R x i, i ∈ old R x ↔ active x i ∧ |b x i| ≤ R)
include hm hids
lemma mem_ids (R : ℝ) (z : Phase × X) (i : I) : i ∈ ids m b B old R z ↔ active z.2 i ∧ |intercept m b z i| ≤ R := by
  rw [ids,Finset.mem_filter,hids]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  calc |b z.2 i| = |intercept m b z i - (intercept m b z i - b z.2 i)| := by congr 1; ring
       _ ≤ |intercept m b z i| + |intercept m b z i - b z.2 i| := abs_sub ..
       _ ≤ _ := add_le_add h.2 (intercept_sub_bound hm _ _)
lemma old_subset (R : ℝ) (z : Phase × X) : old R z.2 ⊆ ids m b B old (R+(B+1)) z := by
  intro i hi
  obtain ⟨ha,hr⟩ := (hids ..).mp hi
  apply (mem_ids hm hids ..).mpr
  refine ⟨ha,?_⟩
  calc |intercept m b z i| = |b z.2 i + (intercept m b z i - b z.2 i)| := by congr 1; ring
       _ ≤ _ := (abs_add_le ..).trans (add_le_add hr (intercept_sub_bound hm _ _))
omit hm hids in
lemma ids_subset (R : ℝ) (z : Phase × X) : ids m b B old R z ⊆ old (R+(B+1)) z.2 := Finset.filter_subset ..

variable [MeasurableSpace X]
omit hm hids in
lemma intercept_measurable (hm : ∀ i, Measurable (m · i)) (hb : ∀ i, Measurable (b · i)) (i : I) : Measurable (intercept m b · i) :=
  ((hb i).comp measurable_snd |>.add (((hm i).comp measurable_snd).mul ((measurable_fst.comp point_measurable).comp measurable_fst))).sub
    ((measurable_snd.comp point_measurable).comp measurable_fst)

omit hm hids in
lemma ids_measurable (hm : ∀ i, Measurable (m · i)) (hb : ∀ i, Measurable (b · i)) (ho : ∀ R, Measurable (old R)) (R : ℝ) : Measurable (ids m b B old R) := by
  apply measurable_finset_iff.mpr; intro i
  apply measurableSet_setOfPred.mp
  simp only [ids, Finset.mem_filter]
  exact ((ho _).comp measurable_snd (measurableSet_mem_finset i)).inter (measurableSet_le (intercept_measurable hm hb i).norm measurable_const)

omit hm hids in
lemma integrable_count [Countable I] {μ : Measure X} [SFinite μ] (hm : ∀ i, Measurable (m · i)) (hb : ∀ i, Measurable (b · i))
    (ho : ∀ R, Measurable (old R)) (R : ℝ) (h : Integrable (fun x => ((old (R+(B+1)) x).card : ℝ)) μ) :
    Integrable (fun z => ((ids m b B old R z).card : ℝ)) (phase.prod μ) := by
  apply ((measurePreserving_snd (μ := phase)).integrable_comp_of_integrable h).mono'
  · exact ((measurable_of_countable (fun a : Finset I => (a.card : ℝ))).comp (ids_measurable hm hb ho R)).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    simp only [Real.norm_eq_abs,Nat.abs_cast,comp_apply]; exact_mod_cast Finset.card_le_card (ids_subset R z)

section Transfer
variable {F : Type*} {μ : Measure X} [IsProbabilityMeasure μ]

/-- The null phase is not a legitimate sample of a suspended conull event. Instead,
any large witness on the old slab persists on a slightly enlarged slab for EVERY phase. -/
theorem transfer_bad {P : X → Finset I → Prop} (hP : ∀ x A A', A ⊆ A' → P x A → P x A')
    (R : ℝ) (hB : MeasurableSet {x | P x (old R x)}) :
    μ {x | P x (old R x)} ≤ (phase.prod μ) {z | P z.2 (ids m b B old (R+(B+1)) z)} := by
  rw [← (measurePreserving_snd (μ := phase)).measure_preimage hB.nullMeasurableSet]
  exact measure_mono fun z hz => hP z.2 _ _ (old_subset hm hids R z) hz

/-- With finite multiplicities, concentration at `R` implies suspended concentration
at `R+C` with half the slope threshold. Any choice of an exceptional subspace is
permitted; no choice/measurability in all subspaces is needed for the implication. -/
theorem lattice_dust {F : Type*} (test : X → F → I → Prop) [∀ x w i, Decidable (test x w i)]
    (susdust : ∀ δ > (0:ℝ), Tendsto (fun R : ℝ => (phase.prod μ).real {z | ∃ w,
      δ*R ≤ (((ids m b B old R z).filter (test z.2 w)).card : ℝ)}) atTop (𝓝 0))
    (hbad : ∀ ε R : ℝ, MeasurableSet {x | ∃ w, ε*R ≤ (((old R x).filter (test x w)).card : ℝ)})
    {ε : ℝ} (hε : 0 < ε) : Tendsto (fun R : ℝ => μ.real {x | ∃ w, ε*R ≤ (((old R x).filter (test x w)).card : ℝ)}) atTop (𝓝 0) := by
  let C := B+1
  have hh := (susdust (ε/2) (half_pos hε)).comp (tendsto_atTop_add_const_right atTop C tendsto_id)
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hh
  filter_upwards [eventually_ge_atTop C] with R hR
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  calc μ {x | ∃ w, ε*R ≤ (((old R x).filter (test x w)).card : ℝ)}
      ≤ (phase.prod μ) {z | ∃ w, ε*R ≤ (((ids m b B old (R+C) z).filter (test z.2 w)).card : ℝ)} := by
        apply transfer_bad hm hids (P := fun x s => ∃ w, ε*R ≤ ((s.filter (test x w)).card : ℝ)) _ _ (hbad ε R)
        rintro x s s' hs ⟨w,hw⟩
        exact ⟨w,hw.trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_left _ hs)))⟩
     _ ≤ _ := by
        apply measure_mono
        rintro z ⟨w,hw⟩
        refine ⟨w,le_trans ?_ hw⟩
        dsimp only [id_eq]; nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hR)]

end Transfer

#print axioms intercept_cov
#print axioms mem_ids
#print axioms integrable_count
end E101SuspRoster24
