import Submission.E101.Model.NormalizeTest

/-! # The unit strip observer and the number of observing lattice origins -/
namespace E101.Model.Normalize
open Process Stationary Radial MeasureTheory Set Finset Filter
open scoped Classical ENNReal
noncomputable section

def inUnit (x : Code) : Set Flag := {i | isRep x i ∧ x.off i ∈ Ico (0:ℝ) 1}

def unitList (x : Code) : Finset Flag := if h : (inUnit x).Finite then h.toFinset else ∅

theorem mem_unitList {x : Code} (h : (inUnit x).Finite) (i : Flag) : i ∈ unitList x ↔ i ∈ inUnit x := by
  simp [unitList,h]

theorem measurable_unitList : Measurable unitList := by
  have mem (i : Flag) : Measurable fun x => i ∈ inUnit x :=
    (measurable_isRep i).and (measurableSet_Ico.mem.comp (Code.measurable_off i))
  have m : MeasurableSet {x | (inUnit x).Finite} := by
    have e (x : Code) : (inUnit x).Finite ↔ ∃ s : Finset Flag, ∀ i, i ∈ inUnit x ↔ i ∈ s :=
      ⟨fun h => ⟨h.toFinset,fun _ => h.mem_toFinset.symm⟩, fun ⟨s,h⟩ => s.finite_toSet.subset fun a ha => (h a).mp ha⟩
    simp only [e]; exact (Measurable.exists fun s => Measurable.forall fun i => (mem i).iff measurable_const).setOf
  apply measurable_finset_iff.mpr; intro i
  have eqn (x : Code) : i ∈ unitList x ↔ (inUnit x).Finite ∧ i ∈ inUnit x := by
    by_cases h : (inUnit x).Finite <;> simp [unitList,h]
  simp only [eqn]; exact (measurableSet_setOfPred.mp m).and (mem i)

theorem list_card {x : Code} (hf : Core.bin 0 x < ∞) : ((unitList x).card : ℝ) ≤ (Core.bin 0 x).toReal := by
  apply le_trans _ (ENNReal.toReal_mono hf.ne (a := ((unitList x).card : ℝ≥0∞)) ?_)
  · simp
  · rw [Core.bin,unitStrip,wireStrip,wireSum_eq_tsum]
    apply le_trans _ (ENNReal.sum_le_tsum (unitList x))
    calc _ = ∑ _ ∈ unitList x, (1:ℝ≥0∞) := by simp
         _ ≤ _ := by
           apply sum_le_sum; intro i hi
           by_cases h : (inUnit x).Finite
           · obtain ⟨h₁,h₂⟩ := (mem_unitList h i).mp hi
             simpa only [Int.cast_zero,zero_add,if_pos h₁,if_pos h₂] using (le_refl (1:ℝ≥0∞))
           · simp [unitList,h] at hi

variable {Ω : Type*} {X : Ω → Code} {w : Ω → Flag → ℝ}

/-- On a locally infinite bad base point the list is empty. In particular
this is everywhere continuous in the compactified scalar. -/
def observer (M : ℕ) (X : Ω → Code) (w : Ω → Flag → ℝ) (z : Ω) : C(Fiber ℝ,ℝ) :=
  ∑ i ∈ unitList (X z), weight M (w z i)

theorem observer_apply (M : ℕ) (z : Ω) (x : Fiber ℝ) : observer M X w z x = ∑ i ∈ unitList (X z), weight M (w z i) x := by
  simp [observer,ContinuousMap.sum_apply]

theorem observer_mem (M : ℕ) (z : Ω) (x : Fiber ℝ) : observer M X w z x ∈ Icc (0:ℝ) ((unitList (X z)).card:ℝ) := by
  rw [observer_apply]
  refine ⟨sum_nonneg fun i _ => (weight_mem M (w z i) x).1,?_⟩
  simpa using sum_le_sum (s := unitList (X z)) (fun i _ => (weight_mem M (w z i) x).2)

@[simp] theorem observer_origin (M : ℕ) (z : Ω) : observer M X w z (finite 0) = 0 := by simp [observer_apply]
@[simp] theorem observer_boundary (M : ℕ) (z : Ω) (e : Direction ℝ) : observer M X w z (boundary e) = 0 := by simp [observer_apply]

variable [MeasurableSpace Ω]

theorem integrable_observer [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} (D : IsDrawing μ gap X)
    (mw : ∀ i, Measurable fun z => w z i) (M : ℕ) : Integrable (observer M X w) μ := by
  apply (Core.bin_moment D 0).2.mono'
  · apply (stronglyMeasurable_fiberMap _).aestronglyMeasurable
    intro x; simp only [observer_apply]
    let f (s : Finset Flag) z := ∑ i ∈ s, weight M (w z i) x
    have h : Measurable (Function.uncurry f) := measurable_from_prod_countable_right fun s =>
      Finset.measurable_fun_sum _ fun i _ => (measurable_weight M x).comp (mw i)
    exact h.comp ((measurable_unitList.comp D.measurable).prodMk measurable_id)
  · filter_upwards [(Core.bin_moment D 0).1] with z hz
    apply ((observer M X w z).norm_le ENNReal.toReal_nonneg).mpr; intro x
    rw [Real.norm_of_nonneg (observer_mem M z x).1]; exact (observer_mem M z x).2.trans (list_card hz)

theorem ae_unit_finite [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} (D : IsDrawing μ gap X) :
    ∀ᵐ z ∂μ, (inUnit (X z)).Finite := D.locallyFinite.mono fun z h => (h 1).subset fun i ⟨hi,hl,hr⟩ =>
      ⟨hi,by rwa [abs_of_nonneg hl]⟩

/-- Each old wire has a *distinct root for each time* `0,...,n-1`. The
receiving heights are floors, also when an intercept lies on the grid. -/
theorem tubes {n : ℕ} (x : Code) (J : Finset Flag) (bound : ∀ i ∈ J, |x.off i| ≤ 2*(n:ℝ)) :
    n*J.card ≤ ∑ g ∈ rootWindow (3*n), (J.filter (fun i => ⌊x.off i + x.vel i*(g.1:ℝ)⌋ = g.2)).card := by
  let hit (i : Flag) (g : Cell) := ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2
  have one (i : Flag) (hi : i ∈ J) : n ≤ ((rootWindow (3*n)).filter (hit i)).card := by
    let f (t : ℕ) : Cell := (t,⌊x.off i + x.vel i*(t:ℝ)⌋)
    have sz : ((range n).image f).card = n := (card_image_of_injective _ (fun a b e => Nat.cast_injective (congrArg Prod.fst (e : f a = f b)))).trans (card_range n)
    apply sz.ge.trans
    apply Finset.card_le_card; intro g hg; obtain ⟨t,ht,rfl⟩ := mem_image.mp hg
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ?_,mem_Icc.mpr ?_⟩,rfl⟩
    · have := mem_range.mp ht; dsimp [f]; constructor <;> omega
    · have ht' : (t:ℝ) ≤ n := by exact_mod_cast (mem_range.mp ht).le
      have ha : |x.off i + x.vel i*(t:ℝ)| ≤ 3*(n:ℝ) := calc
        _ ≤ |x.off i| + |x.vel i*(t:ℝ)| := abs_add_le ..
        _ ≤ 2*(n:ℝ) + 1*(n:ℝ) := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)]; gcongr; exacts [bound i hi,Core.speed_bound x i]
        _ = _ := by ring
      obtain ⟨lo,up⟩ := abs_le.mp ha
      have lo' : -(3*(n:ℤ)) ≤ (f t).2 := Int.le_floor.mpr (by push_cast; exact lo)
      have up' : (f t).2 ≤ 3*(n:ℤ) := by
        apply (Int.cast_le (R := ℝ)).mp; exact (Int.floor_le _).trans (by push_cast; exact up)
      push_cast; omega
  calc n*J.card = ∑ _ ∈ J, n := by simp [mul_comm]
       _ ≤ ∑ i ∈ J, ((rootWindow (3*n)).filter (hit i)).card := sum_le_sum one
       _ = _ := by
         have cnt {α : Type} (S : Finset α) (P : α → Prop) [DecidablePred P] :
             (S.filter P).card = ∑ a ∈ S, if P a then (1:ℕ) else 0 := by simp
         simp only [cnt,hit]; rw [sum_comm]

end
end E101.Model.Normalize
