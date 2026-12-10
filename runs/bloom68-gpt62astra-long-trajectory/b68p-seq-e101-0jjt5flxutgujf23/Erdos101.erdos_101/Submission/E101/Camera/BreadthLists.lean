import Submission.E101.Camera.BreadthBase
import Submission.E101.Model.NormalizeStrip

/-! # The maximum on the entire offset list

Use existential finite witnesses: no canonical representative of a used name
is required to be near the spatial crop. By local finiteness these are the
usual threshold events for the maximum. A single strip constant suffices and
the tests may equivalently be made separately on the four banks. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Filter Function Finset Set
open E101.Model.Normalize (unitList inUnit mem_unitList measurable_unitList list_card)
open scoped Classical Topology
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m d : ℕ} (M : Model k m μ gap X)

/-- Threshold on the intercepts in the present lab. The existential flat can
vary with both sample and scale. The rank ceiling is inclusive. -/
def Witness (z : Ω) (J : Finset Role) (W : ℝ) (d : ℕ) (U : Flat k m × Finset Flag) :=
  finrank k U.1 ≤ d ∧ ∀ i ∈ U.2, isRep (X z) i ∧ |(X z).off i| < W ∧ i.2 ∈ J ∧ M.q z i ∈ U.1

def Heavy (J : Finset Role) (W L : ℝ) (d : ℕ) : Set Ω := {z | ∃ U, Witness M z J W d U ∧ L ≤ (U.2.card : ℝ)}

theorem measurable_witness (J W d U) : Measurable fun z => Witness M z J W d U := measurable_const.and
  (.forall fun i => measurable_const.imp (((measurable_isRep i).comp M.drawing.measurable).and
    (((((Code.measurable_off i).comp M.drawing.measurable).abs.lt measurable_const).and (measurable_const.and
      ((measurable_of_countable (fun v : V k m => v ∈ U.1)).comp (M.read i)))))))

theorem measurableSet_heavy (J W L d) : MeasurableSet (Heavy M J W L d) :=
  (Measurable.exists fun U => (measurable_witness M J W d U).and measurable_const).setOf

theorem choose_witness (J W L d) : ∃ u : Ω → Flat k m × Finset Flag, Measurable u ∧
    ∀ z, Witness M z J W d (u z) ∧ (z ∈ Heavy M J W L d → L ≤ ((u z).2.card : ℝ)) := by
  let P z U := Witness M z J W d U ∧ (z ∈ Heavy M J W L d → L ≤ (U.2.card : ℝ))
  obtain ⟨u,mu,hu⟩ := countable_choice P fun U => (measurable_witness M J W d U).and
    ((measurableSet_heavy M J W L d).mem.imp measurable_const)
  refine ⟨u,mu,fun z => hu z ?_⟩
  by_cases h : z ∈ Heavy M J W L d
  · obtain ⟨U,hW,hL⟩ := h; exact ⟨U,hW,fun _ => hL⟩
  · exact ⟨(⊥,∅),⟨by simp,by simp⟩,fun hp => (h hp).elim⟩

/-- `o(R)` in probability, uniformly over all moving proper subspaces of a
rank-`r` name span (take `d=r-1`, `0<r`). -/
def Broad (d : ℕ) : Prop := ∀ A ε η : ℝ, 0 < A → 0 < ε → 0 < η → ∀ᶠ n : ℕ in atTop,
  μ.real (Heavy M univ (A*n) (ε*n) d) < η

omit [Countable k] in
/-- A convenient single-width per-bank finite-list test. -/
theorem broad_iff_banks [IsFiniteMeasure μ] : Broad M d ↔ ∀ (a : Role) (ε η : ℝ), 0 < ε → 0 < η →
    ∀ᶠ n : ℕ in atTop, μ.real (Heavy M {a} (2*n) (ε*n) d) < η := by
  constructor
  · intro h a ε η hε hη; filter_upwards [h 2 ε η (by norm_num) hε hη] with n hn
    apply lt_of_le_of_lt (measureReal_mono ?_) hn
    rintro z ⟨U,⟨hU,hi⟩,hL⟩; exact ⟨U,⟨hU,fun i h => ⟨(hi i h).1,(hi i h).2.1,mem_univ _,(hi i h).2.2.2⟩⟩,hL⟩
  · intro h A ε η _ hε hη
    obtain ⟨C,hC⟩ := exists_nat_gt (max A 0)
    have c : 0 < (C:ℝ) := lt_of_le_of_lt (le_max_right ..) hC
    let δ := ε/(4*C)
    have hd : 0 < δ := div_pos hε (by positivity)
    have grow : Tendsto (fun n : ℕ => C*n) atTop atTop := tendsto_atTop_mono (fun n =>
      Nat.le_mul_of_pos_left n (Nat.cast_pos.mp c)) tendsto_id
    filter_upwards [eventually_all.mpr (fun a : Role => grow.eventually (h a δ (η/4) hd (by positivity)))] with n hn
    let E a := Heavy M {a} (2*(C*n:ℕ)) (δ*(C*n:ℕ)) d
    have sub : Heavy M univ (A*n) (ε*n) d ⊆ ⋃ a, E a := by
      rintro z ⟨U,⟨hU,hi⟩,hL⟩
      let f (a : Role) := U.2.filter fun i => i.2 = a
      have tot : U.2.card = ∑ a : Role, (f a).card := card_eq_sum_card_fiberwise fun i _ => mem_univ i.2
      have ex : ∃ a, ε*n/4 ≤ ((f a).card:ℝ) := by
        by_contra! hh
        have sum := sum_lt_sum_of_nonempty (s := (univ : Finset Role)) univ_nonempty (fun i _ => hh i)
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
        rw [tot,Nat.cast_sum] at hL; linarith
      obtain ⟨a,ha⟩ := ex; apply mem_iUnion.mpr; refine ⟨a,(U.1,f a),⟨hU,?_⟩,?_⟩
      · intro i h'; obtain ⟨hm,ea⟩ := mem_filter.mp h'
        have upper := mul_le_mul_of_nonneg_right ((le_max_left A 0).trans hC.le) (Nat.cast_nonneg n (α := ℝ))
        refine ⟨(hi i hm).1,(hi i hm).2.1.trans_le ?_,by simpa only [Finset.mem_singleton] using ea,(hi i hm).2.2.2⟩
        push_cast; linarith [mul_nonneg c.le (Nat.cast_nonneg n (α := ℝ))]
      · convert ha using 1; dsimp [δ]; push_cast; field_simp
    calc _ ≤ μ.real (⋃ a, E a) := measureReal_mono sub
         _ ≤ ∑ a, μ.real (E a) := measureReal_iUnion_fintype_le E
         _ < ∑ _ : Role, η/4 := sum_lt_sum_of_nonempty univ_nonempty fun a _ => hn a
         _ = η := by simp; ring

/-- Finite, continuous unit-strip test on incidence bits. -/
def listTest (s : Finset Flag) : C(Keep.Bits,ℝ) := ∑ i ∈ s,
  (⟨fun b => Keep.score (Keep.shift i.1 b),Keep.continuous_score.comp (Keep.continuous_shift _)⟩ : C(Keep.Bits,ℝ))

theorem listTest_apply (s : Finset Flag) (b : Keep.Bits) : listTest s b = ((s.filter fun i => b i.1 = true).card : ℝ) := by
  simp [listTest,ContinuousMap.sum_apply,Keep.score,Keep.shift]

def stripTest (X : Ω → Code) (z : Ω) := listTest (unitList (X z))

theorem integrable_stripTest (D : IsDrawing μ gap X) : Integrable (stripTest X) μ := by
  borelize C(Keep.Bits,ℝ)
  apply (Core.bin_moment D 0).2.mono'
  · exact ((measurable_of_countable listTest).comp (measurable_unitList.comp D.measurable)).aestronglyMeasurable
  · filter_upwards [(Core.bin_moment D 0).1] with z hz
    apply ((stripTest X z).norm_le ENNReal.toReal_nonneg).mpr; intro b
    rw [stripTest,listTest_apply,Real.norm_natCast]
    exact (Nat.cast_le.mpr (card_filter_le ..)).trans (list_card hz)

omit [Countable k] in
/-- Canonicalize again in the receiving lab. The old and new representatives
can be at completely different sites. -/
theorem received {x : Code} (h : NameLaw x) {q : Flag → V k m} (S : Flat k m) (a : Role)
    (named : ∀ i j, x.same i j = true → (q i ∈ S ↔ q j ∈ S)) (role : ∀ i j, x.same i j = true → i.2 = j.2)
    (b : Keep.Bits) (keep : ∀ p, x.live p = true → q (p,a) ∈ S → b p = true)
    (g : Cell) (hf : (inUnit (Code.shift g x)).Finite) (U : Finset Flag)
    (hu : ∀ i ∈ U, isRep x i ∧ i.2 = a ∧ q i ∈ S) :
    ((U.filter (fun i => ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2)).card : ℝ) ≤
    listTest (unitList (Code.shift g x)) (Keep.shift g b) := by
  rw [listTest_apply]; apply Nat.cast_le.mpr
  let H := U.filter fun i => ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2
  let re i := repOf (Code.shift g x) (Code.moveFlag (-g) i)
  let e := h.shiftRepEquiv g
  have rep {i : Flag} (hi : i ∈ H) := (hu i (mem_filter.mp hi).1).1
  have same (i : Rep x) : x.same (Code.moveFlag g (re i)) i = true := by
    change x.same (Code.moveFlag g (e.symm i)) i = true
    simpa only [← show e = h.shiftRepEquiv g from rfl,Equiv.apply_symm_apply] using h.shiftRepEquiv_same g (e.symm i)
  apply card_le_card_of_injOn re
  · intro i hi; let j : Rep x := ⟨i,rep hi⟩
    have bit := same j
    have ho := h.shiftRepEquiv_off g (e.symm j)
    simp only [← show e = h.shiftRepEquiv g from rfl,Equiv.apply_symm_apply] at ho
    have er : (Code.moveFlag g (re i)).2 = a := (role _ _ bit).trans (hu i (mem_filter.mp hi).1).2.1
    refine mem_filter.mpr ⟨(mem_unitList hf _).mpr ⟨(e.symm j).property,?_⟩,keep _ (h.same_data bit).1 ?_⟩
    · change (Code.shift g x).off (e.symm j) ∈ Set.Ico _ _; rw [ho]
      obtain ⟨lo,up⟩ := Int.floor_eq_iff.mp (mem_filter.mp hi).2; constructor <;> dsimp [j] <;> linarith
    · have v := (named _ _ bit).mpr (hu i (mem_filter.mp hi).1).2.2
      simpa only [Code.moveFlag,← er] using v
  · intro i hi j hj hij
    exact congrArg Subtype.val (e.symm.injective (show e.symm ⟨i,rep hi⟩ = e.symm ⟨j,rep hj⟩ from Subtype.ext hij))

end
end E101.Camera.Breadth
