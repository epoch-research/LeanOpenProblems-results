import Mathlib
import Submission.RegCircle

/-!
An angular hit means hitting a measurable set in a positive measure set of
directions. It is not generally an open condition. After two steps we have
an openness result which also allows finitely many different sets at the
second step, and open constraints at the intermediate point.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal symmDiff

noncomputable section
namespace HN.Regular

def hit (E : Set ℂ) : Set ℂ := {x | ∃ᵐ t ∂volume, x + dir t ∈ E}

lemma not_hit {x : ℂ} {E : Set ℂ} :
    x ∉ hit E ↔ ∀ᵐ t ∂volume, x + dir t ∉ E := not_frequently

lemma measurable_hit {E : Set ℂ} (hE : MeasurableSet E) : MeasurableSet (hit E) := by
  have h : MeasurableSet {p : ℂ × ℝ | p.1 + dir p.2 ∈ E} :=
    (continuous_fst.add (dir_continuous.comp continuous_snd)).measurable hE
  simp only [hit, frequently_ae_iff]
  exact (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) h)
    (measurable_const (a := 0))).compl

/-- The set where every color other than `i` is either prohibited by an open
constraint or hits its current palette. -/
def forced (B E : Fin 5 → Set ℂ) (i : Fin 5) : Set ℂ :=
  {x | ∀ j, j ≠ i → x ∈ B j ∨ x ∈ hit (E j)}

lemma measurable_forced {B E : Fin 5 → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (hE : ∀ j, MeasurableSet (E j)) (i : Fin 5) : MeasurableSet (forced B E i) := by
  simp only [forced, ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (hB j).measurableSet.union (measurable_hit (hE j))

/- Extract a subsequence along which membership in each translated palette
persists a.e. We only need displacements of norm at most two. -/
private lemma stable_translates {E : Fin 5 → Set ℂ} (hE : ∀ j, MeasurableSet (E j))
    {x : ℂ} {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ᵐ w ∂volume, ∀ j, x + w ∈ E j → ‖w‖ ≤ 2 → ∀ᶠ n in atTop, y (φ n) + w ∈ E j := by
  let K (j : Fin 5) := E j ∩ Metric.closedBall x 2
  let τ : ℂ → C(ℂ, ℂ) := fun z ↦ ⟨fun w ↦ z + w, continuous_const.add continuous_id⟩
  have hτ : Continuous τ := ContinuousMap.continuous_of_continuous_uncurry τ continuous_add
  have hpres (z : ℂ) : MeasurePreserving (τ z) volume volume := measurePreserving_add_left _ z
  let D (j : Fin 5) (n : ℕ) := (τ (y n) ⁻¹' K j) ∆ (τ x ⁻¹' K j)
  have hD (j : Fin 5) : Tendsto (fun n ↦ volume (D j n)) atTop (𝓝 0) := by
    refine tendsto_measure_symmDiff_preimage_nhds_zero (hτ.continuousAt.tendsto.comp hy)
      (.of_forall fun n ↦ hpres (y n)) (hpres x) ?_ ?_
    · exact ((hE j).inter measurableSet_closedBall).nullMeasurableSet
    · exact ne_of_lt ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top)
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := ∞) ENNReal.top_ne_zero ℕ
  have pick (n : ℕ) : ∃ m : ℕ, n ≤ m ∧ ∀ j, volume (D j m) ≤ δ n := by
    refine ((eventually_ge_atTop n).and (eventually_all.mpr fun j ↦ ?_)).exists
    exact ENNReal.tendsto_nhds_zero.mp (hD j) _ (hδ n)
  choose φ hφ hDφ using pick
  refine ⟨φ, tendsto_atTop_mono hφ tendsto_id, ae_all_iff.mpr fun j ↦ ?_⟩
  have hs : (∑' n, volume (D j (φ n))) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum fun n ↦ hDφ n j).trans_lt hsum)
  filter_upwards [ae_eventually_notMem (s := fun n ↦ D j (φ n)) hs] with w hw
  intro hwj hw2
  have hk : w ∈ τ x ⁻¹' K j := by
    refine ⟨hwj, ?_⟩
    change x + w ∈ Metric.closedBall x 2
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw2
  filter_upwards [hw] with n hn
  have : w ∈ τ (y (φ n)) ⁻¹' K j := by
    by_contra h
    exact hn (mem_symmDiff.mpr (Or.inr ⟨hk, h⟩))
  exact this.1

/- For a countable sequence, almost every witness of membership for some
term also witnesses a positive-measure event for that term. -/
private lemma eventually_hit {E : Set ℂ} {x : ℂ} {y : ℕ → ℂ} (hx : x ∈ hit E)
    (hy : ∀ᵐ t ∂volume, x + dir t ∈ E → ∀ᶠ n in atTop, y n + dir t ∈ E) :
    ∀ᶠ n in atTop, y n ∈ hit E := by
  have h : ∀ᵐ t ∂volume, ∀ n, y n + dir t ∈ E → y n ∈ hit E := by
    refine ae_all_iff.mpr fun n ↦ ?_
    by_cases hn : y n ∈ hit E
    · exact ae_of_all _ fun _ _ ↦ hn
    · filter_upwards [not_hit.mp hn] with t ht using fun ht' ↦ (ht ht').elim
  change ∃ᵐ t ∂volume, x + dir t ∈ E at hx
  obtain ⟨t, ht, ht', ht''⟩ := (hx.and_eventually (hy.and h)).exists
  exact (ht' ht).mono ht''

/-- Openness after two angular steps. -/
lemma isOpen_hit_forced {B E : Fin 5 → Set ℂ} (hB : ∀ j, IsOpen (B j))
    (hE : ∀ j, MeasurableSet (E j)) (i : Fin 5) : IsOpen (hit (forced B E i)) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  change ∀ᶠ z in 𝓝 x, z ∈ hit (forced B E i)
  by_contra hn
  obtain ⟨y, hy, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  obtain ⟨φ, hφ, hstable⟩ := stable_translates hE hy
  suffices ∀ᶠ n in atTop, y (φ n) ∈ hit (forced B E i) from
    this.exists.elim fun n h ↦ hbad (φ n) h
  apply eventually_hit hx
  filter_upwards [ae_two_steps hstable] with t ht
  intro hforced
  refine eventually_all.mpr fun j ↦ ?_
  by_cases hji : j = i
  · exact .of_forall fun _ h ↦ (h hji).elim
  rcases hforced j hji with hb | hr
  · have h : ∀ᶠ n in atTop, y (φ n) + dir t ∈ B j :=
      ((hy.comp hφ).add_const _).eventually ((hB j).mem_nhds hb)
    exact h.mono fun _ hh _ ↦ Or.inl hh
  · suffices ∀ᶠ n in atTop, y (φ n) + dir t ∈ hit (E j) from
      this.mono fun _ hh _ ↦ Or.inr hh
    apply eventually_hit hr
    filter_upwards [ht] with s hs
    have hnorm : ‖dir t + dir s‖ ≤ 2 := by
      calc
        _ ≤ ‖dir t‖ + ‖dir s‖ := norm_add_le _ _
        _ = 2 := by rw [dir_norm, dir_norm]; norm_num
    simp only [add_assoc]
    exact fun h ↦ hs j h hnorm

end HN.Regular
