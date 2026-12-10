import Submission.OrdinaryRosterAPI29
import Submission.Scratch7Core.ComponentBound
import Submission.Scratch7Birkhoff.API

/-!
# Almost sure finiteness of ordinary incidence components

Count distinct *event names* on each ordinary line in a physical forward time window.
The lower rate is common, but the threshold is allowed to depend on the sample and the
line. The upper bound for intercept slabs comes from the two vertical orbits of the
integrable unit-slab count; it need not be constant across samples.
-/

open Set Filter MeasureTheory Erdos101.ComponentSelection
open scoped BigOperators Topology

namespace Erdos101.Ordinary29.OrdinaryModel

variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω]
  {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] (D : OrdinaryModel v P)

private theorem live_of_incident {w : Ω} {e i : ℕ} (he : e ∈ D.layout.event w)
    (hi : i ∈ range (D.layout.edge w e)) : i ∈ D.layout.line w := by
  obtain ⟨k, rfl⟩ := hi
  exact D.layout.live w e he k

private theorem draw_of_incident {w : Ω} {e i : ℕ} (he : e ∈ D.layout.event w)
    (hi : i ∈ range (D.layout.edge w e)) :
    D.layout.m w i * (D.layout.pos w e).1 + D.layout.b w i = (D.layout.pos w e).2 := by
  obtain ⟨k, rfl⟩ := hi
  exact D.meet w e he k

/-- All ordinary event IDs on `i` at times in `[0,n]`. The box is only a finite
search domain: the incidence equation bounds the height of *every* such event. -/
noncomputable def forwardMarks (w : Ω) (i n : ℕ) : Finset ℕ := by
  classical
  exact (D.layout.box w (max (n : ℝ) (|D.layout.m w i| * n + |D.layout.b w i|))).filter
    (fun e => i ∈ range (D.layout.edge w e) ∧ (D.layout.pos w e).1 ∈ Icc 0 (n : ℝ))

@[simp] theorem mem_forwardMarks {w : Ω} {i n e : ℕ} :
    e ∈ D.forwardMarks w i n ↔ e ∈ D.layout.event w ∧ i ∈ range (D.layout.edge w e) ∧
      (D.layout.pos w e).1 ∈ Icc 0 (n : ℝ) := by
  classical
  simp only [forwardMarks, Finset.mem_filter, Layout.mem_box]
  constructor
  · rintro ⟨⟨he, _, _⟩, hi, ht⟩
    exact ⟨he, hi, ht⟩
  · rintro ⟨he, hi, ht⟩
    have hx : |(D.layout.pos w e).1| ≤ n := (abs_of_nonneg ht.1).trans_le ht.2
    refine ⟨⟨he, hx.trans (le_max_left ..), ?_⟩, hi, ht⟩
    rw [← D.draw_of_incident he hi]
    apply (abs_add_le _ _).trans
    apply le_trans _ (le_max_right ..)
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) le_rfl

/-- A true pair of line names occurs together at most once. At a common site,
equal slopes would give equal intercepts and hence equal names by simplicity.
Unequal slopes determine a unique site, and sites determine the ordinary IDs. -/
private theorem eq_event_of_pair {w : Ω} {e f : ℕ} (he : e ∈ D.layout.event w)
    (hf : f ∈ D.layout.event w) {i j : ℕ} (hie : i ∈ range (D.layout.edge w e))
    (hif : i ∈ range (D.layout.edge w f)) (hje : j ∈ range (D.layout.edge w e))
    (hjf : j ∈ range (D.layout.edge w f)) (hij : i ≠ j) : e = f := by
  have a := D.draw_of_incident he hie
  have b := D.draw_of_incident he hje
  have a' := D.draw_of_incident hf hif
  have b' := D.draw_of_incident hf hjf
  have hsl : D.layout.m w i ≠ D.layout.m w j := by
    intro h
    rw [h] at a
    apply hij (D.simple w (D.live_of_incident he hie) (D.live_of_incident he hje) (Prod.ext h ?_))
    exact add_left_cancel (a.trans b.symm)
  have hprod : (D.layout.m w i - D.layout.m w j) *
      ((D.layout.pos w e).1 - (D.layout.pos w f).1) = 0 := by linear_combination a - b - a' + b'
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hsl))
  rw [hx] at a
  exact D.distinct_sites w he hf (Prod.ext hx (a.symm.trans a'))

private theorem first_slots_ne {w : Ω} {e : ℕ} (he : e ∈ D.layout.event w) :
    D.layout.edge w e 0 ≠ D.layout.edge w e 1 := by
  have hgap := D.gap w _ (D.layout.live w e he 0) _ (D.layout.live w e he 1)
    (by rw [D.types w e he 0, D.types w e he 1]; decide)
  intro h
  rw [h, sub_self] at hgap
  exact D.gap_pos.not_ge hgap

/-- Cover a centered slab by the pullbacks of the unit slabs at the nonnegative
and nonpositive integer heights. Pulling back uses the inverse permutation of
names, since the observer's intercept is the old intercept *minus* its height. -/
private theorem slab_card_le_unit_sums (g : Γ) (hg : v g = (0, 1)) (w : Ω)
    {r : ℝ} {N : ℕ} (hr : r < N) :
    (D.layout.slab w r).card ≤ (∑ k ∈ Finset.range N, (D.layout.slab (k • g +ᵥ w) 1).card) +
      ∑ k ∈ Finset.range N, (D.layout.slab (k • (-g) +ᵥ w) 1).card := by
  classical
  let S (h : Γ) := (D.layout.slab (h +ᵥ w) 1).map (D.lineMove.perm h w).symm.toEmbedding
  have mem (h : Γ) (z : ℝ) (hv : v h = (0, z)) {i : ℕ} (hi : i ∈ D.layout.line w)
      (hb : |D.layout.b w i - z| ≤ 1) : i ∈ S h := by
    simpa only [S, Finset.mem_map_equiv, Equiv.symm_symm, Layout.mem_slab,
      D.b_cov h w i hi, hv, mul_zero, add_zero] using And.intro ((D.lineMove.live h w i).mpr hi) hb
  have cover : D.layout.slab w r ⊆ (Finset.range N).biUnion (fun k => S (k • g) ∪ S (k • (-g))) := by
    intro i hi
    obtain ⟨hi, hb⟩ := (D.layout.mem_slab).mp hi
    let k := ⌊|D.layout.b w i|⌋₊
    have hk : k < N := (Nat.floor_lt (abs_nonneg _)).mpr (hb.trans_lt hr)
    have lo : (k : ℝ) ≤ |D.layout.b w i| := Nat.floor_le (abs_nonneg _)
    have up : |D.layout.b w i| < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, ?_⟩
    by_cases hsign : 0 ≤ D.layout.b w i
    · apply Finset.mem_union_left
      refine mem (k • g) k ?_ hi ?_
      · simp [map_nsmul, hg, Prod.smul_mk, nsmul_eq_mul]
      · rw [abs_of_nonneg hsign] at lo up
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · apply Finset.mem_union_right
      refine mem (k • (-g)) (-(k : ℝ)) ?_ hi ?_
      · simp [map_nsmul, hg, Prod.smul_mk, nsmul_eq_mul]
      · rw [abs_of_neg (lt_of_not_ge hsign)] at lo up
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range N, ((S (k • g)).card + (S (k • (-g))).card) :=
      Finset.sum_le_sum fun _ _ => Finset.card_union_le ..
    _ = _ := by simp [S, Finset.sum_add_distrib]

/-- Birkhoff for the integrable (not necessarily bounded) unit-slab count.
Convergence to a finite real bounds the entire sequence of averages at a.e. sample. -/
private theorem ae_unit_sum_le (h : Γ) :
    ∀ᵐ w ∂P, ∃ C : ℝ, ∀ n : ℕ,
      (∑ k ∈ Finset.range n, ((D.layout.slab (k • h +ᵥ w) 1).card : ℝ)) ≤ C * n := by
  have hf : Integrable (fun w => ((D.layout.slab w 1).card : ℝ)) P := by
    simpa using D.finite_first 1
  filter_upwards [LeanPool.PointwiseBirkhoff.birkhoffErgodicTheorem' P (D.preserving h) hf] with w hw
  obtain ⟨C, hC⟩ := hw.bddAbove_range
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  have ha := hC (mem_range_self n)
  rw [Scratch7Birkhoff.birkhoffAverage_eq_sum_div] at ha
  simpa only [vadd_iterate_apply] using
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn) : (0 : ℝ) < n)).mp ha

/-- For any deterministic slab scale `a`, a.e. sample has its own eventual linear
upper bound. Neither ergodicity nor a deterministic upper bound is needed. -/
theorem ae_slab_linear (g : Γ) (hg : v g = (0, 1)) (a : ℝ) :
    ∀ᵐ w ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ((D.layout.slab w (a * n)).card : ℝ) ≤ C * n := by
  obtain ⟨K, hK⟩ := exists_nat_gt a
  filter_upwards [D.ae_unit_sum_le g, D.ae_unit_sum_le (-g)] with w hp hm
  obtain ⟨A, hA⟩ := hp
  obtain ⟨B, hB⟩ := hm
  refine ⟨(A + B) * K, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hr : a * n < ((K * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_lt_mul_of_pos_right hK (Nat.cast_pos.mpr hn)
  calc
    _ ≤ (∑ k ∈ Finset.range (K*n), ((D.layout.slab (k • g +ᵥ w) 1).card : ℝ)) +
        ∑ k ∈ Finset.range (K*n), ((D.layout.slab (k • (-g) +ᵥ w) 1).card : ℝ) := by
      exact_mod_cast D.slab_card_le_unit_sums g hg w hr
    _ ≤ _ := add_le_add (hA _) (hB _)
    _ = _ := by rw [Nat.cast_mul]; ring

/-- A uniform positive *ordinary* time rate on every fixed live line implies
almost sure finiteness of the representative fiber. The exceptional set may
depend on `i`, and the eventual threshold on both `w` and `i`. An eventless
sample has empty representative fiber, not a dummy component. -/
theorem ae_finite_reps (g : Γ) (hg : v g = (0, 1)) {c : ℝ} (hc : 0 < c)
    (hrate : ∀ i : ℕ, ∀ᵐ w ∂P, i ∈ D.layout.line w → ∀ᶠ n : ℕ in atTop,
      c * n ≤ ((D.forwardMarks w i n).card : ℝ)) :
    ∀ᵐ w ∂P, ((Connectivity.rowGraph (fun x e => e ∈ D.layout.event x) D.layout.edge
      D.layout.hevent D.layout.hedge).reps.fiber w).Finite := by
  let R := Connectivity.rowGraph (fun x e => e ∈ D.layout.event x) D.layout.edge
    D.layout.hevent D.layout.hedge
  filter_upwards [ae_all_iff.mpr hrate, D.ae_slab_linear g hg (1 + 2 * D.M)] with w hw hs
  have inc {i : ℕ} (hi : i ∈ R.active w) : ∃ e ∈ D.layout.event w, i ∈ range (D.layout.edge w e) :=
    (Connectivity.rowGraph_active D.layout.hevent D.layout.hedge w i).mp hi
  by_cases hex : ∃ e, e ∈ D.layout.event w
  · obtain ⟨C, hC⟩ := hs
    have live {i : ℕ} (hi : i ∈ R.active w) : i ∈ D.layout.line w := by
      obtain ⟨e, he, hk⟩ := inc hi
      exact D.live_of_incident he hk
    have h := Connectivity.good_of_four_clock (E := fun x e => e ∈ D.layout.event x)
      (edge := D.layout.edge) D.layout.hevent D.layout.hedge w (D.layout.m w) (D.layout.b w)
      (fun e => (D.layout.pos w e).1) (fun e => (D.layout.pos w e).2) (D.forwardMarks w)
      (fun n => D.layout.slab w ((1 + 2 * D.M) * n)) hc (D.meet w)
      (fun e he k => D.bound w _ (D.layout.live w e he k)) (fun _ he => D.first_slots_ne he)
      (fun _ _ he hf _ hie hif _ hje hjf hij => D.eq_event_of_pair he hf hie hif hje hjf hij)
      (fun _ _ _ he => (D.mem_forwardMarks).mp he) (fun i hi => hw i (live hi)) hC
      (fun _ _ hi hb => (D.layout.mem_slab).mpr ⟨live hi, hb⟩) hex
    exact h.1.1
  · refine Set.finite_empty.subset (fun i hi => ?_)
    obtain ⟨e, he, _⟩ := inc (i := i) hi.1
    exact (hex ⟨e, he⟩).elim

/-- Direct input from physical half-open counts. The set in the rate is finite:
it is a subset of the finite closed-window event roster, with the same IDs. -/
theorem ae_finite_reps_of_Ico (g : Γ) (hg : v g = (0, 1)) {c : ℝ} (hc : 0 < c)
    (hrate : ∀ i : ℕ, ∀ᵐ w ∂P, i ∈ D.layout.line w → ∀ᶠ n : ℕ in atTop,
      c * n ≤ (({e : ℕ | e ∈ D.layout.event w ∧ i ∈ range (D.layout.edge w e) ∧
        (D.layout.pos w e).1 ∈ Ico 0 (n : ℝ)} : Set ℕ).ncard : ℝ)) :
    ∀ᵐ w ∂P, ((Connectivity.rowGraph (fun x e => e ∈ D.layout.event x) D.layout.edge
      D.layout.hevent D.layout.hedge).reps.fiber w).Finite := by
  apply D.ae_finite_reps g hg hc
  intro i
  filter_upwards [hrate i] with w hw hi
  filter_upwards [hw hi] with n hn
  apply hn.trans
  have sub : {e : ℕ | e ∈ D.layout.event w ∧ i ∈ range (D.layout.edge w e) ∧
      (D.layout.pos w e).1 ∈ Ico 0 (n : ℝ)} ⊆ (D.forwardMarks w i n : Set ℕ) := by
    intro e he
    exact (D.mem_forwardMarks).mpr ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.le⟩
  exact_mod_cast (Set.ncard_le_ncard sub (D.forwardMarks w i n).finite_toSet).trans_eq
    (Set.ncard_coe_finset _)

end Erdos101.Ordinary29.OrdinaryModel
