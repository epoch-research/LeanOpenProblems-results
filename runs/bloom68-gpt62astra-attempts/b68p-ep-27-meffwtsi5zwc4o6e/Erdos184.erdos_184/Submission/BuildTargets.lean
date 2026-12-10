import Submission.Stage
import Submission.BuildTargetsRetire

/-! # Targets from a paid stage

The thinning remainder is already paid. The only new charge is for body edges
incident to the selected middles. For any later choice `U ⊆ R` we keep the body
and `U` together and charge the uniform repair bill on exactly `R \ U`.
-/

namespace EG.TargetsProof

variable {S : VS} {E : ES} {q A : ℝ} {W : Window S E q}

/-- Partition into the initial body with reserve, the upper child, and the paid
thinning remainder. No monotonicity of partition cost is used. -/
private lemma initial_accounts (st : Stage W A) :
    initial st ⊆ E ∧ Disjoint (initial st) st.R ∧
      cost E ≤ cost (initial st ∪ st.R) + cost W.upper + cost (W.work \ (st.R ∪ st.J)) := by
  have hwork : st.R ∪ st.J ⊆ W.work := Finset.union_subset st.subR (st.subJ.trans Finset.sdiff_subset)
  have hlow : W.lower ∪ W.cross ⊆ W.upper ∪ W.lower ∪ W.cross :=
    Finset.union_subset_union Finset.subset_union_right Finset.Subset.rfl
  have du : Disjoint W.upper (st.R ∪ st.J) := W.dis3.mono
    (Finset.subset_union_left.trans Finset.subset_union_left) hwork
  have db : Disjoint (initial st) st.R := by
    rw [initial, exposed, ← Finset.union_assoc, Finset.disjoint_union_left]
    exact ⟨W.dis3.mono hlow st.subR, Finset.disjoint_sdiff.symm.mono_left st.subJ⟩
  have dk : Disjoint (initial st ∪ st.R) W.upper := by
    rw [show initial st ∪ st.R = (W.lower ∪ W.cross) ∪ (st.R ∪ st.J) by dsimp [initial, exposed]; ac_rfl,
      Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨W.dis1.symm, (W.dis2.mono_left Finset.subset_union_left).symm⟩, du.symm⟩
  have he : initial st ∪ st.R ∪ W.upper = W.upper ∪ W.lower ∪ W.cross ∪ (st.R ∪ st.J) := by
    dsimp [initial, exposed]; ac_rfl
  have dp : Disjoint (initial st ∪ st.R ∪ W.upper) (W.work \ (st.R ∪ st.J)) := by
    rw [he]; exact Finset.disjoint_union_left.mpr ⟨W.dis3.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  have cover : initial st ∪ st.R ∪ W.upper ∪ (W.work \ (st.R ∪ st.J)) = E := by
    rw [he, Finset.union_assoc (W.upper ∪ W.lower ∪ W.cross), Finset.union_sdiff_of_subset hwork, W.cover]
  refine ⟨?_, db, ?_⟩
  · conv_rhs => rw [← cover]
    exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · exact (congrArg cost cover.symm).le.trans ((cost_union dp).trans (Nat.add_le_add_right (cost_union dk) _))

/-- Regroup the first account, keeping the later child edge set intact. -/
private lemma regroup {K R C U : ES} (hd : Disjoint K R) (hC : C ⊆ K) (hU : U ⊆ R) :
    cost (K ∪ R) ≤ cost ((K \ C) ∪ U) + cost C + cost (R \ U) := by
  have he : (K \ C) ∪ U ∪ C ∪ (R \ U) = K ∪ R := calc
    _ = ((K \ C) ∪ C) ∪ (U ∪ (R \ U)) := by ac_rfl
    _ = _ := by rw [Finset.sdiff_union_of_subset hC, Finset.union_sdiff_of_subset hU]
  have d₁ : Disjoint ((K \ C) ∪ U) C := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_sdiff.symm, hd.symm.mono hU hC⟩
  have d₂ : Disjoint ((K \ C) ∪ U ∪ C) (R \ U) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hd.mono Finset.sdiff_subset Finset.sdiff_subset, Finset.disjoint_sdiff⟩,
      hd.mono hC Finset.sdiff_subset⟩
  rw [← he]; exact (cost_union d₂).trans (Nat.add_le_add_right (cost_union d₁) _)

private lemma clearing_bill (st : Stage W A) {Z : VS} (hZ : Z ⊆ W.T) (hq : 1 ≤ q)
    (bill : (∑ z ∈ Z, weight (exposed st) z) * q^2 ≤ W.T.card) :
    (cost (Thin.atV (initial st) Z) : ℝ) ≤ W.T.card := by
  have hc : cost (Thin.atV (initial st) Z) ≤ ∑ z ∈ Z, deg (exposed st) z :=
    (cost_le_card _).trans ((Thin.card_atV_le ..).trans (Finset.sum_le_sum fun z hz ↦ initial_degree st (hZ hz)))
  have hw : (cost (Thin.atV (initial st) Z) : ℝ) ≤ ∑ z ∈ Z, weight (exposed st) z := by
    rw [weight_sum]; exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  exact (hw.trans (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hw) (one_le_pow₀ hq))).trans bill

/-- Explicit scale and cost coefficients for the construction. -/
theorem at_scale (st : Stage W A) (hq : 1000 ≤ q) (hqB : 12*bandC ≤ q) :
    Nonempty (Targets W (2*A + 1)) := by
  obtain ⟨Z, hZ, hit, bill⟩ := choose_middles st hq
  obtain ⟨hsub, hd, paid⟩ := initial_accounts st
  refine ⟨{
    body := body st Z, reserve := st.R, Z := Z, X := terminals st Z
    sub := Finset.sdiff_subset.trans hsub
    dis := hd.mono_left Finset.sdiff_subset
    clear := body_clear st Z
    eligible := fun _ hx ↦ (terminal_spec hx).1
    missed := terminal_missed st hq hqB bill
    bounded := fun _ hx ↦ terminal_bounded hx
    neighbors := local_neighbors hq hit
    pay := ?_
  }⟩
  intro U hU
  have hout : (cost E : ℝ) ≤ (cost (initial st ∪ st.R) : ℝ) + cost W.upper + cost (W.work \ (st.R ∪ st.J)) := by
    exact_mod_cast paid
  have hin : (cost (initial st ∪ st.R) : ℝ) ≤ (cost (body st Z ∪ U) : ℝ) + cost (Thin.atV (initial st) Z) + cost (st.R \ U) := by
    exact_mod_cast regroup hd (show Thin.atV (initial st) Z ⊆ initial st from Finset.filter_subset ..) hU
  have hc := clearing_bill st hZ ((by norm_num : (1 : ℝ) ≤ 1000).trans hq) bill
  linarith only [hout, hin, hc, st.paid, st.repair (st.R \ U) Finset.sdiff_subset]

end EG.TargetsProof

namespace EG

/-- Uniformly in the window and the stage, build targets with cleared middles
and a comparison valid for every later choice of used reserve edges. -/
theorem buildTargets (A : ℝ) (hA : 0 ≤ A) : ∃ A' Q : ℝ, 0 ≤ A' ∧ ∀ {S E q}, Q ≤ q →
    ∀ (W : Window S E q), Stage W A → Nonempty (Targets W A') := by
  refine ⟨2*A + 1, max 1000 (12*bandC), by positivity, ?_⟩
  intro S E q hq W st
  exact TargetsProof.at_scale st ((le_max_left ..).trans hq) ((le_max_right ..).trans hq)

end EG
