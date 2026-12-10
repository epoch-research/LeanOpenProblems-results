import Submission.E184.PlanDef

/-! # Joining a dense retirement to its child plan

The retired bank keeps the parent rank; all vertices in the remaining domain
keep their child phases. The two plans spend disjoint edges, and each protects
the other one's pending spokes and reserve. A terminal domain can instead pay
all of its edges as singletons.
-/

namespace Erdos184.EG

open scoped Classical

/-- Every edge on `U` is the image of an ordered pair in `U ×ˢ U`. -/
theorem On.card_le_sq {V : Type*} {E : ESet V} {U : Finset V} (hEU : On E U) :
    E.card ≤ U.card ^ 2 := by
  calc
    E.card ≤ U.sym2.card := Finset.card_le_card fun _ he ↦ Finset.mem_sym2_iff.mpr (hEU _ he).2
    _ ≤ (U ×ˢ U).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = U.card ^ 2 := by rw [Finset.card_product, pow_two]

namespace PlanData

private lemma card_add_le_of_disjoint {V : Type*} {X R U : Finset V}
    (hd : Disjoint X R) (hX : X ⊆ U) (hR : R ⊆ U) : X.card + R.card ≤ U.card := by
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset hX hR)

variable {V : Type*} [DecidableEq V] {E : ESet V} {U : Finset V} {C K H : ℕ}

/-- Both ends of a reserve edge, and at least the gate end of a spoke, lie in
this bank's zone. Thus neither kind of edge can be wholly in the child. -/
private lemma within_disjoint_bank (b : Bank V) {R : Finset V} (hd : Disjoint b.zone R)
    (hon : On b.reserve b.zone) : Disjoint (within E R) (b.spokes ∪ b.reserve) := by
  refine Finset.disjoint_left.mpr fun e he hb ↦ ?_
  have hR := (mem_within.mp he).2
  rcases Finset.mem_union.mp hb with h | h
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact Finset.disjoint_left.mp hd (b.enter r hr) (hR _ (Sym2.mem_mk_left ..))
  · exact Finset.disjoint_left.mp hd ((hon e h).2 _ e.out_fst_mem) (hR _ e.out_fst_mem)

/-- The new bill uses only the linear allowance for the retired zone. For the
exception bound, add the local cleanup charge to the child's shrink inequality. -/
private lemma dense_budgets {level floor : ℕ} (s : DenseOut E U level floor C H)
    (hCK : C ≤ K) (hXR : s.b.zone.card + s.R.card ≤ U.card)
    (child : PlanData (within E s.R) s.R K H) :
    ((C * s.b.zone.card + child.bill : ℕ) : ℝ) ≤ (K : ℝ) * U.card + Scales.P U.card ∧
      2 * ((s.Z ∪ child.Z).card : ℝ) ≤ Scales.P U.card +
        2 * (H : ℝ) * (U.card - (s.Z ∪ child.Z).card : ℝ) := by
  have hR := Finset.card_le_card s.r_sub
  have hP := Scales.P_mono hR
  constructor
  · have hK : (K : ℝ) * (s.b.zone.card + s.R.card : ℝ) ≤ (K : ℝ) * U.card :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hXR) (Nat.cast_nonneg _)
    have hC := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hCK)
      (Nat.cast_nonneg (α := ℝ) s.b.zone.card)
    simp only [Nat.cast_add, Nat.cast_mul]
    linarith only [hK, hC, child.bill_le, hP]
  · have hZR := card_add_le_of_disjoint s.sep_zr s.z_sub s.r_sub
    have hz : s.Z.card ≤ U.card - s.R.card := by omega
    have hc := (Nat.cast_le (α := ℝ)).mpr s.cleanup
    rw [Nat.cast_mul, Nat.cast_sub hz, Nat.cast_sub hR] at hc
    rw [Finset.card_union_of_disjoint (s.sep_zr.mono_right child.z_sub), Nat.cast_add]
    linarith only [hc, child.shrink, hP]

/-- Join a dense step to its plan on `R`. The resulting plan pays the union
of the two paid sets, keeps both exception sets, and inserts the retired bank. -/
noncomputable def ofDense
    (s : DenseOut E U (Scales.rankNat U.card) (Scales.retireMin U.card) C H)
    (ht : Scales.cutoff ≤ U.card) (hCK : C ≤ K) (child : PlanData (within E s.R) s.R K H) :
    PlanData E U K H := by
  classical
  have hXR := card_add_le_of_disjoint s.sep_xr s.x_sub s.r_sub
  have hstep := Scales.dense_step ht s.floor_le
    (show s.R.card ≤ U.card - s.b.zone.card by omega)
  have hfresh : s.b ∉ child.banks := by
    intro hb
    obtain ⟨v, hv⟩ := Finset.card_pos.mp ((Scales.retireMin_pos _).trans_le s.floor_le)
    exact Finset.disjoint_left.mp s.sep_xr hv (child.zone_sub s.b hb hv)
  have subE : within E s.R ⊆ E := fun _ he ↦ (mem_within.mp he).1
  have hbudgets := dense_budgets s hCK hXR child
  exact {
    banks := insert s.b child.banks
    phase := fun v ↦ if v ∈ s.R then child.phase v else Scales.rankNat U.card
    Z := s.Z ∪ child.Z
    paid := s.paid ∪ child.paid
    bill := C * s.b.zone.card + child.bill
    phase_le := by
      intro v _
      by_cases hv : v ∈ s.R
      · rw [if_pos hv]
        exact (child.phase_le v hv).trans hstep.2.le
      · simp [hv]
    zone := by
      rw [Finset.coe_insert]
      exact child.zone.insert fun b hb _ ↦ s.sep_xr.mono_right (child.zone_sub b hb)
    zone_level := by
      intro b hb v hv
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rw [if_neg (Finset.disjoint_left.mp s.sep_xr hv), s.level_eq]
      · rw [if_pos (child.zone_sub b hb hv)]
        exact child.zone_level b hb v hv
    row_level := by
      intro b hb r hr
      rcases Finset.mem_insert.mp hb with rfl | hb
      · have hR := s.rows_sub hr
        rw [if_pos hR, s.level_eq]
        exact (child.phase_le r hR).trans_lt hstep.2
      · rw [if_pos (child.rows_sub b hb hr)]
        exact child.row_level b hb r hr
    zone_sub := (Finset.forall_mem_insert ..).mpr
      ⟨s.x_sub, fun b hb ↦ (child.zone_sub b hb).trans s.r_sub⟩
    rows_sub := (Finset.forall_mem_insert ..).mpr
      ⟨s.rows_sub.trans s.r_sub, fun b hb ↦ (child.rows_sub b hb).trans s.r_sub⟩
    reserve_on := (Finset.forall_mem_insert ..).mpr ⟨s.reserve_on, child.reserve_on⟩
    available := (Finset.forall_mem_insert ..).mpr
      ⟨s.available, fun b hb ↦ (child.available b hb).trans subE⟩
    z_sub := Finset.union_subset s.z_sub (child.z_sub.trans s.r_sub)
    paid_sub := Finset.union_subset s.paid_sub (child.paid_sub.trans subE)
    no_reserved := by
      intro b hb
      apply Finset.disjoint_union_left.mpr
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨s.no_reserved,
          (within_disjoint_bank s.b s.sep_xr s.reserve_on).mono_left child.paid_sub⟩
      · exact ⟨s.no_child.mono_right (child.available b hb), child.no_reserved b hb⟩
    cost := s.cost.union child.cost (s.no_child.mono_right child.paid_sub)
    cover := by
      intro e he hnp hns
      by_cases hc : e ∈ within E s.R
      · obtain ⟨v, hve, hv⟩ := child.cover e hc (fun h ↦ hnp (Finset.mem_union_right _ h))
          (fun b hb ↦ hns b (Finset.mem_insert_of_mem hb))
        exact ⟨v, hve, Finset.mem_union_right _ hv⟩
      · obtain ⟨v, hve, hv⟩ := s.cover e he (fun h ↦ hnp (Finset.mem_union_left _ h))
          (hns s.b (Finset.mem_insert_self ..)) hc
        exact ⟨v, hve, Finset.mem_union_left _ hv⟩
    bill_le := hbudgets.1
    level_sum := by
      rw [Finset.sum_insert hfresh, s.level_eq]
      exact (Nat.add_le_add hstep.1 child.level_sum).trans hXR
    shrink := hbudgets.2 }

/-- Terminal plan: pay for each loopless edge as its own singleton piece. -/
def ofSmall (hEU : On E U) (hbudget : E.card ≤ K * U.card) : PlanData E U K H where
  banks := ∅
  phase := fun _ ↦ 0
  Z := ∅
  paid := E
  bill := E.card
  phase_le := by simp
  zone := by simp
  zone_level := by simp
  row_level := by simp
  zone_sub := by simp
  rows_sub := by simp
  reserve_on := by simp
  available := by simp
  z_sub := Finset.empty_subset _
  paid_sub := Finset.Subset.refl _
  no_reserved := by simp
  cost := Cost.of_loopless fun e he ↦ (hEU e he).1
  cover := fun _ he hnp _ ↦ (hnp he).elim
  bill_le := calc
    (E.card : ℝ) ≤ (K : ℝ) * U.card := by exact_mod_cast hbudget
    _ ≤ _ := le_add_of_nonneg_right (Scales.P_nonneg _)
  level_sum := by simp
  shrink := by
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
    exact add_nonneg (Scales.P_nonneg _) (by positivity)

end PlanData
end Erdos184.EG
