import FormalConjecturesUtil

/-! # Independent cell states: product laws, disjoint projections, and matching tests -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open MeasureTheory ProbabilityTheory MeasureTheory.Measure

namespace E66

variable {κ ι : Type*}

section Products

variable {X : κ → Type*} [∀ k, MeasurableSpace (X k)]
variable (μ : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)]

/-- Splitting off disjoint finite sets of coordinates yields the product of their separate
coordinate laws. The ambient product need not be finite. -/
lemma infinitePi_map_split {L R : Type*} [Fintype L] [Fintype R] (l : L ↪ κ) (r : R ↪ κ)
    (hd : Disjoint (Set.range l) (Set.range r)) :
    (infinitePi μ).map (fun ω ↦ ((fun i ↦ ω (l i)), (fun j ↦ ω (r j)))) =
        (infinitePi (fun i ↦ μ (l i))).prod (infinitePi (fun j ↦ μ (r j))) := by
  let idx : L ⊕ R → κ := Sum.elim l r
  have hinj : idx.Injective := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (l.injective h)
    · exact False.elim (Set.disjoint_left.mp hd ⟨x,rfl⟩ ⟨y,h.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hd ⟨y,rfl⟩ ⟨x,h⟩)
    · exact congrArg Sum.inr (r.injective h)
  let e := MeasurableEquiv.sumPiEquivProdPi (fun v : L ⊕ R ↦ X (idx v))
  change (infinitePi μ).map (e ∘ (fun ω j ↦ ω (idx j))) = _
  rw [← Measure.map_map e.measurable (by fun_prop), Measure.map_infinitePi_infinitePi_of_inj hinj]
  simp only [Measure.infinitePi_eq_pi]
  exact (measurePreserving_sumPiEquivProdPi (fun v ↦ μ (idx v))).map_eq

private lemma infinitePi_rows {idx : ι → Bool → κ}
    (hinj : Function.Injective (fun u : (_i:ι) × Bool ↦ idx u.1 u.2)) :
    iIndepFun (fun i (ω : ∀k, X k) b ↦ ω (idx i b)) (infinitePi μ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have col (i : ι) : Function.Injective (idx i) :=
    fun b d h ↦ by simpa using (Sigma.ext_iff.mp (hinj (a₁:=⟨i,b⟩) (a₂:=⟨i,d⟩) h)).2
  simp_rw [Measure.map_infinitePi_infinitePi_of_inj (col _)]
  let e := MeasurableEquiv.piCurry (fun i b ↦ X (idx i b))
  change (infinitePi μ).map (e ∘ (fun ω (v : (_i:ι) × Bool) ↦ ω (idx v.1 v.2))) = _
  rw [← Measure.map_map e.measurable (by fun_prop), Measure.map_infinitePi_infinitePi_of_inj hinj]
  exact Measure.infinitePi_map_piCurry (fun i b ↦ μ (idx i b))

/-- Any family of measurable tests on the edges of a loopless matching is independent under
an independent product law on the vertices. -/
lemma iIndepFun_matching (l r : ι → κ) (hn : ∀ i, l i ≠ r i)
    (hd : Pairwise fun i j ↦ Disjoint ({l i,r i} : Set κ) {l j,r j})
    {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (f : ∀ i, X (l i) × X (r i) → Y i) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω ↦ f i (ω (l i),ω (r i))) (infinitePi μ) := by
  let idx (i : ι) (b : Bool) := if b then r i else l i
  have hmem (i : ι) (b : Bool) : idx i b ∈ ({l i,r i} : Set κ) := by cases b <;> simp [idx]
  have hinj : Function.Injective (fun v : (_i:ι) × Bool ↦ idx v.1 v.2) := by
    rintro ⟨i,b⟩ ⟨j,d⟩ eq
    have hij : i = j := by
      by_contra hh
      exact Set.disjoint_left.mp (hd hh) (hmem i b) (by change idx i b = idx j d at eq; rw [eq]; exact hmem j d)
    subst j
    cases b <;> cases d <;> first | rfl | exact False.elim (hn i eq) | exact False.elim (hn i eq.symm)
  let g (i : ι) (v : ∀ b, X (idx i b)) := f i (v false,v true)
  exact (infinitePi_rows μ hinj).comp g fun i ↦
    (hf i).comp ((measurable_pi_apply false).prodMk (measurable_pi_apply true))

end Products

section Cell

/-- The discrete sigma-algebra on the option of a cell state. -/
scoped instance instCellMeasurableSpace (S : Type*) : MeasurableSpace (Option S) := ⊤

open scoped E66

variable (S : Type*) [Fintype S] [Nonempty S] (p : Set.Icc (0 : ℝ) 1)

/-- Each enabled state has probability `p / card`; the disabled state has probability `1 - p`. -/
noncomputable def cellMass : Option S → ℝ
  | none => 1 - p
  | some _ => (p : ℝ) / Fintype.card S

lemma cellMass_nonneg (s : Option S) : 0 ≤ cellMass S p s := by
  cases s with
  | none => exact sub_nonneg.mpr p.2.2
  | some s => exact div_nonneg p.2.1 (by positivity)

private lemma cellMass_sum : ∑ s, cellMass S p s = 1 := by
  rw [Fintype.sum_option]
  simp only [cellMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- Categorical distribution of a cell. -/
noncomputable def cellMeasure : Measure (Option S) :=
  (PMF.ofFintype (fun s ↦ ENNReal.ofReal (cellMass S p s)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ cellMass_nonneg S p s, cellMass_sum, ENNReal.ofReal_one]).toMeasure

instance : IsProbabilityMeasure (cellMeasure S p) := by unfold cellMeasure; infer_instance

@[simp] lemma cellMeasure_apply_singleton (s : Option S) :
    cellMeasure S p {s} = ENNReal.ofReal (cellMass S p s) := by
  unfold cellMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

@[simp] lemma cellMeasure_real_singleton (s : Option S) :
    (cellMeasure S p).real {s} = cellMass S p s := by
  simp [measureReal_def, ENNReal.toReal_ofReal (cellMass_nonneg S p s)]

@[simp] lemma cellMeasure_real_some (s : S) :
    (cellMeasure S p).real {some s} = (p : ℝ) / Fintype.card S := cellMeasure_real_singleton S p _

@[simp] lemma cellMeasure_real_none : (cellMeasure S p).real {none} = 1 - p :=
  cellMeasure_real_singleton S p _

lemma integral_cellMeasure (f : Option S → ℝ) :
    ∫ s, f s ∂cellMeasure S p = (1-p) * f none + ((p:ℝ)/Fintype.card S) * ∑ t, f (some t) := by
  rw [integral_fintype .of_finite, Fintype.sum_option, Finset.mul_sum]
  simp [cellMass]

end Cell

section State

open scoped E66

variable (S : κ → Type*) [∀ k,Fintype (S k)] [∀ k, Nonempty (S k)]
variable (p : κ → Set.Icc (0 : ℝ) 1)

/-- Independent product of enabled/uniform cell laws. -/
noncomputable def stateLaw : Measure (∀ k, Option (S k)) := infinitePi (fun k ↦ cellMeasure (S k) (p k))

instance : IsProbabilityMeasure (stateLaw S p) := by unfold stateLaw; infer_instance

lemma stateEval_hasLaw (k : κ) : HasLaw (fun ω : ∀ k, Option (S k) ↦ ω k)
    (cellMeasure (S k) (p k)) (stateLaw S p) :=
  (measurePreserving_eval_infinitePi (fun k ↦ cellMeasure (S k) (p k)) k).hasLaw

lemma stateLaw_map_split {L R : Type*} [Fintype L] [Fintype R] (l : L ↪ κ) (r : R ↪ κ)
    (hd : Disjoint (Set.range l) (Set.range r)) :
    (stateLaw S p).map (fun ω ↦ ((fun i ↦ ω (l i)), (fun j ↦ ω (r j)))) =
        (stateLaw (fun i ↦ S (l i)) (fun i ↦ p (l i))).prod
          (stateLaw (fun j ↦ S (r j)) (fun j ↦ p (r j))) :=
  infinitePi_map_split (fun k ↦ cellMeasure (S k) (p k)) l r hd

/-- Indicator that the exposed cell `k` selected exactly state `s`. -/
noncomputable def stateBit (k : κ) (s : S k) (ω : ∀ k, Option (S k)) : ℝ := by
  classical exact if ω k = some s then 1 else 0

omit [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] in
@[simp] lemma stateBit_nonneg (k : κ) (s : S k) (ω : ∀ k, Option (S k)) :
    0 ≤ stateBit S k s ω := by classical simp only [stateBit]; split <;> norm_num

omit [∀ k, Fintype (S k)] [∀ k, Nonempty (S k)] in
@[simp] lemma stateBit_le_one (k : κ) (s : S k) (ω : ∀ k, Option (S k)) :
    stateBit S k s ω ≤ 1 := by classical simp only [stateBit]; split <;> norm_num

omit [∀ k, Nonempty (S k)] in
@[fun_prop] lemma measurable_stateBit (k : κ) (s : S k) : Measurable (stateBit S k s) := by
  classical
  exact (measurable_of_countable (fun b : Option (S k) ↦ if b = some s then (1:ℝ) else 0)).comp
    (measurable_pi_apply k)

lemma stateLaw_real_singleton (k : κ) (u : Option (S k)) :
    (stateLaw S p).real {ω | ω k = u} = cellMass (S k) (p k) u := by
  have eq := (stateEval_hasLaw S p k).measure_eq (p := fun t ↦ t = u) (measurableSet_singleton _)
  exact (congrArg ENNReal.toReal eq).trans (cellMeasure_real_singleton _ _ _)

@[simp] lemma integral_stateBit (k : κ) (s : S k) :
    ∫ ω, stateBit S k s ω ∂stateLaw S p = (p k:ℝ) / Fintype.card (S k) := by
  classical
  calc
    _ = (stateLaw S p).real {ω | ω k = some s} := by
      rw [← integral_indicator_one (show MeasurableSet {ω : ∀ k, Option (S k) | ω k = some s} from
        (measurable_pi_apply k) (measurableSet_singleton _))]
      congr 1
      ext ω
      simp [stateBit, Set.indicator_apply]
    _ = _ := stateLaw_real_singleton S p k (some s)

lemma iIndepFun_stateBit (s : ∀ k, S k) : iIndepFun (fun k ↦ stateBit S k (s k)) (stateLaw S p) := by
  classical
  exact iIndepFun_infinitePi (X := fun k (v : Option (S k)) ↦ if v = some (s k) then (1:ℝ) else 0)
    fun _ ↦ measurable_of_countable _

@[simp] lemma integral_stateBit_mul {k l : κ} (h : k ≠ l) (s : S k) (t : S l) :
    ∫ ω, stateBit S k s ω * stateBit S l t ω ∂stateLaw S p =
      ((p k:ℝ)/Fintype.card (S k)) * ((p l:ℝ)/Fintype.card (S l)) := by
  classical
  have HI : iIndepFun (fun k (ω : ∀ k, Option (S k)) ↦ ω k) (stateLaw S p) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have HH : IndepFun (stateBit S k s) (stateBit S l t) (stateLaw S p) :=
    (HI.indepFun h).comp (measurable_of_countable (fun u ↦ if u = some s then (1:ℝ) else 0))
      (measurable_of_countable (fun v ↦ if v = some t then (1:ℝ) else 0))
  rw [HH.integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)]
  simp

lemma iIndepFun_matching_stateBits (l r : ι → κ) (hn : ∀ i, l i ≠ r i)
    (hd : Pairwise fun i j ↦ Disjoint ({l i,r i} : Set κ) {l j,r j})
    (s : ∀ i, S (l i)) (t : ∀ i, S (r i)) :
    iIndepFun (fun i ω ↦ stateBit S (l i) (s i) ω * stateBit S (r i) (t i) ω) (stateLaw S p) := by
  classical
  exact iIndepFun_matching (fun k ↦ cellMeasure (S k) (p k)) l r hn hd
    (fun i v ↦ (if v.1 = some (s i) then (1:ℝ) else 0) * (if v.2 = some (t i) then 1 else 0))
    (fun _ ↦ measurable_of_countable _)

/-- Expected value of an arbitrary test of two distinct cells, as a finite matrix sum.
There is no matching/disjointness requirement on a *family* when evaluating just its mean. -/
lemma integral_stateLaw_pair {k l : κ} (h : k ≠ l) (f : Option (S k) × Option (S l) → ℝ) :
    ∫ ω, f (ω k, ω l) ∂stateLaw S p =
      ∑ s, cellMass (S k) (p k) s * ∑ t, cellMass (S l) (p l) t * f (s,t) := by
  let μ (i : κ) := cellMeasure (S i) (p i)
  have H : HasLaw (fun ω : ∀ k, Option (S k) ↦ (ω k,ω l)) ((μ k).prod (μ l)) (stateLaw S p) :=
    ⟨by fun_prop, Measure.infinitePi_map_eval_prod h⟩
  change ∫ ω, (f ∘ (fun v : ∀ k, Option (S k) ↦ (v k,v l))) ω ∂stateLaw S p = _
  rw [H.integral_comp (measurable_of_countable f).aestronglyMeasurable,
    integral_prod f .of_finite, integral_fintype .of_finite]
  simp only [μ, integral_fintype .of_finite, cellMeasure_real_singleton, smul_eq_mul]

end State

end E66
