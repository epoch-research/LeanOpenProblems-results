import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Generic markers for bounded-degree polynomial walls

Each edge index has its own nonempty open patch of parameter space. The markers are
chosen *before* the wall polynomials. Counts are of indices, not of distinct points.

* `MarkerGeneric10` selects markers for a finite index type; `MarkerGenericFinset10`
  works on a finset in any index type and also gives independence of evaluations.
* `MarkerWallBound10 D pts s` bounds the number of indices in `s` hit by a single wall
  by `MarkerWallBudget10 H D = finrank ℝ (MarkerSpace10 H D) - 1`.
* `MarkerWallUnion10` bounds the number hit by at least one wall from a later finite family.
-/

noncomputable section

open MvPolynomial

variable {α : Type*} {H D : ℕ}


theorem MarkerAvoid10 {U : Set (Fin H → ℝ)} (ho : IsOpen U) (hne : U.Nonempty)
    {p : MvPolynomial (Fin H) ℝ} (hp : p ≠ 0) : ∃ x ∈ U, eval x p ≠ 0 := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho c hc
  rw [ball_pi c hr] at hball
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun i => Metric.ball (c i) r)
  · intro i
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))
  · intro x hx
    simpa only [map_zero] using h x (hball hx)


theorem MarkerAvoidFamily10 {ι : Type*} [Finite ι] {U : Set (Fin H → ℝ)}
    (ho : IsOpen U) (hne : U.Nonempty) (p : ι → MvPolynomial (Fin H) ℝ) (hp : ∀ i, p i ≠ 0) :
    ∃ x ∈ U, ∀ i, eval x (p i) ≠ 0 := by
  let := Fintype.ofFinite ι
  have hprod : (∏ i, p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  obtain ⟨x, hx, hv⟩ := MarkerAvoid10 ho hne hprod
  rw [map_prod, Finset.prod_ne_zero_iff] at hv
  exact ⟨x, hx, fun i => hv i (Finset.mem_univ _)⟩


abbrev MarkerSpace10 (H D : ℕ) := ↥(restrictTotalDegree (Fin H) ℝ D)


def MarkerEval10 (D : ℕ) (x : Fin H → ℝ) : Module.Dual ℝ (MarkerSpace10 H D) :=
  (aeval x).toLinearMap.comp (restrictTotalDegree (Fin H) ℝ D).subtype






def MarkerWallBudget10 (H D : ℕ) : ℕ := Module.finrank ℝ (MarkerSpace10 H D) - 1


private def MarkerKernel10 (D : ℕ) (pts : α → Fin H → ℝ) (t : Finset α) :
    Submodule ℝ (MarkerSpace10 H D) where
  carrier := {q | ∀ i ∈ t, MarkerEval10 D (pts i) q = 0}
  zero_mem' i _ := map_zero _
  add_mem' hp hq i hi := by rw [map_add, hp i hi, hq i hi, add_zero]
  smul_mem' c _ hp i hi := by rw [map_smul, hp i hi, smul_zero]

private theorem MarkerKernelCongr10 {x y : α → Fin H → ℝ} {t : Finset α}
    (h : ∀ i ∈ t, x i = y i) : MarkerKernel10 D x t = MarkerKernel10 D y t := by
  ext q
  exact ⟨fun hq i hi => h i hi ▸ hq i hi, fun hq i hi => (h i hi).symm ▸ hq i hi⟩



private theorem MarkerCut10 (D : ℕ) (pts : α → Fin H → ℝ) (s : Finset α)
    {U : Set (Fin H → ℝ)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ t ⊆ s, MarkerKernel10 D pts t ≠ ⊥ →
      ∃ q ∈ MarkerKernel10 D pts t, MarkerEval10 D x q ≠ 0 := by
  classical
  let C := s.powerset.filter fun t => MarkerKernel10 D pts t ≠ ⊥
  have hrep (t : C) : ∃ q ∈ MarkerKernel10 D pts t.val, q ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Finset.mem_filter.mp t.property).2
  choose rep hmem hnz using hrep
  obtain ⟨x, hx, havoids⟩ := MarkerAvoidFamily10 ho hne (fun t : C => (rep t).val)
    (fun t h => hnz t (Subtype.ext h))
  refine ⟨x, hx, fun t hts hK => ?_⟩
  let u : C := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, hK⟩⟩
  exact ⟨rep u, hmem u, havoids u⟩



private theorem MarkerChoose10 (D : ℕ) (s : Finset α) (U : α → Set (Fin H → ℝ))
    (ho : ∀ i ∈ s, IsOpen (U i)) (hne : ∀ i ∈ s, (U i).Nonempty) :
    ∃ pts : α → Fin H → ℝ, (∀ i ∈ s, pts i ∈ U i) ∧
      ∀ t ⊆ s, MarkerKernel10 D pts t ≠ ⊥ →
        t.card + Module.finrank ℝ (MarkerKernel10 D pts t) ≤
          Module.finrank ℝ (MarkerSpace10 H D) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro t ht _
    obtain rfl := Finset.subset_empty.mp ht
    simpa only [Finset.card_empty, zero_add] using
      (MarkerKernel10 D (fun _ : α => (0 : Fin H → ℝ)) ∅).finrank_le
  | insert a s ha ih =>
    obtain ⟨pts, hpts, hdim⟩ := ih (fun i hi => ho i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    obtain ⟨x, hx, hcut⟩ := MarkerCut10 D pts s (ho a (Finset.mem_insert_self ..))
      (hne a (Finset.mem_insert_self ..))
    let pts' := Function.update pts a x
    have hnew : pts' a = x := Function.update_self ..
    have hold (i : α) (hi : i ≠ a) : pts' i = pts i := Function.update_of_ne hi ..
    refine ⟨pts', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · rwa [hnew]
      · rw [hold i (fun e => ha (e ▸ his))]
        exact hpts i his
    · intro t ht hK
      by_cases hat : a ∈ t
      · have hus : t.erase a ⊆ s := Finset.subset_insert_iff.mp ht
        have hle : MarkerKernel10 D pts' t ≤ MarkerKernel10 D pts (t.erase a) := by
          intro q hq i hi
          obtain ⟨hia, hit⟩ := Finset.mem_erase.mp hi
          rw [← hold i hia]
          exact hq i hit
        have hprev := ne_bot_of_le_ne_bot hK hle
        obtain ⟨q, hq, hqx⟩ := hcut _ hus hprev
        have hlt : MarkerKernel10 D pts' t < MarkerKernel10 D pts (t.erase a) := by
          refine lt_of_le_not_ge hle fun hge => hqx ?_
          rw [← hnew]
          exact hge hq a hat
        have hdrop := Submodule.finrank_lt_finrank_of_lt hlt
        have hcard := Finset.card_erase_add_one hat
        have hbound := hdim _ hus hprev
        omega
      · have heq : MarkerKernel10 D pts' t = MarkerKernel10 D pts t :=
          MarkerKernelCongr10 fun i hi => hold i (fun e => hat (e ▸ hi))
        rw [heq] at hK ⊢
        exact hdim t ((Finset.subset_insert_iff_of_notMem hat).mp ht) hK

private theorem MarkerIndependent10 (pts : α → Fin H → ℝ) (t : Finset α)
    (hdim : MarkerKernel10 D pts t ≠ ⊥ →
      t.card + Module.finrank ℝ (MarkerKernel10 D pts t) ≤ Module.finrank ℝ (MarkerSpace10 H D))
    (hcard : t.card ≤ Module.finrank ℝ (MarkerSpace10 H D)) :
    LinearIndependent ℝ (fun i : t => MarkerEval10 D (pts i)) := by
  let fs := fun i : t => MarkerEval10 D (pts i)
  let W := Submodule.span ℝ (Set.range fs)
  have heq : W.dualCoannihilator = MarkerKernel10 D pts t := by
    apply SetLike.coe_injective
    dsimp only [W]
    rw [Submodule.coe_dualCoannihilator_span]
    ext q
    simp [MarkerKernel10, fs]
  have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [heq] at hsum
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Fintype.card_coe]
  change t.card ≤ Module.finrank ℝ W
  by_cases hbot : MarkerKernel10 D pts t = ⊥
  · rw [hbot, finrank_bot, add_zero] at hsum
    rwa [hsum]
  · have := hdim hbot
    omega

open scoped Classical



def MarkerWallBound10 (D : ℕ) (pts : α → Fin H → ℝ) (s : Finset α) : Prop :=
  ∀ p : MvPolynomial (Fin H) ℝ, p ≠ 0 → p.totalDegree ≤ D →
    (s.filter fun i => eval (pts i) p = 0).card ≤ MarkerWallBudget10 H D









theorem MarkerGenericFinset10 (D : ℕ) (s : Finset α) (U : α → Set (Fin H → ℝ))
    (ho : ∀ i ∈ s, IsOpen (U i)) (hne : ∀ i ∈ s, (U i).Nonempty) :
    ∃ pts : α → Fin H → ℝ, (∀ i ∈ s, pts i ∈ U i) ∧ MarkerWallBound10 D pts s ∧
      ∀ t ⊆ s, t.card ≤ Module.finrank ℝ (MarkerSpace10 H D) →
        LinearIndependent ℝ (fun i : t => MarkerEval10 D (pts i)) := by
  obtain ⟨pts, hpts, hdim⟩ := MarkerChoose10 D s U ho hne
  refine ⟨pts, hpts, ?_, fun t ht => MarkerIndependent10 pts t (hdim t ht)⟩
  intro p hp hdeg
  let t := s.filter fun i => eval (pts i) p = 0
  let q : MarkerSpace10 H D := ⟨p, (mem_restrictTotalDegree _ _ _).mpr hdeg⟩
  have hq : q ∈ MarkerKernel10 D pts t := fun i hi => (Finset.mem_filter.mp hi).2
  have hK : MarkerKernel10 D pts t ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨q, hq, fun eq => hp (congrArg Subtype.val eq)⟩
  have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hK)
  rw [finrank_bot] at hpos
  have h := hdim t (Finset.filter_subset ..) hK
  change t.card ≤ Module.finrank ℝ (MarkerSpace10 H D) - 1
  omega























end
