import Submission.ChartCoarse
import Submission.NearRows
import Submission.GateTail11

/-!
# A coarse gate for the physical near rows

All targets below the next place share a single family of coarse graphs. Only
`target c k n` depends on the fine target `n`. The vertices and degrees count
whole keys (not physical representatives), including at the initial stage `k = 0`.
-/

namespace Erdos66.NearGate

open Finset Roll NearRows

/-- The two stages in one near window, without duplicating stage zero. -/
def stages (k : ℕ) : Finset ℕ := {k-1, k}

def low (c : Chart) (k : ℕ) : ℕ := min (c.lo (k-1)) (c.lo k)
def high (c : Chart) (k : ℕ) : ℕ := max (c.hi (k-1)) (c.hi k)
def cap (c : Chart) (k : ℕ) : ℕ := c.place (k+1)

abbrev Ctx (c : Chart) (k : ℕ) := c.Context (low c k) (high c k) (cap c k)

def target (c : Chart) (k n : ℕ) : Ctx c k := c.ctx (low c k) (high c k) (cap c k) n

noncomputable def nbr (c : Chart) (k : ℕ) (t : Ctx c k) (u : Key) : Finset Key :=
  c.neighbors t u (stages k)

section Physical
variable {c : Chart} {k n : ℕ}

theorem mem_stages {i : ℕ} : i ∈ stages k ↔ i = k-1 ∨ i = k := by simp [stages]

theorem stage_mem_of_mem_V {u : Key} (hu : u ∈ V c k) : u.i ∈ stages k := by
  obtain ⟨h₁, h₂⟩ := mem_V_stage hu
  exact mem_stages.mpr (by omega)

theorem low_le_of_mem {i : ℕ} (hi : i ∈ stages k) : low c k ≤ c.lo i := by
  rcases mem_stages.mp hi with e | e <;> rw [e] <;> first | exact min_le_left .. | exact min_le_right ..

theorem le_high_of_mem {i : ℕ} (hi : i ∈ stages k) : c.hi i ≤ high c k := by
  rcases mem_stages.mp hi with e | e <;> rw [e] <;> first | exact le_max_left .. | exact le_max_right ..

/-- Equality of the stage-wide near graph vertices and the vertices of the coarse graph. -/
theorem V_eq_keysIn (c : Chart) (k : ℕ) : V c k = c.keysIn (stages k) (cap c k) := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨a, _, ha, hkey⟩ := mem_V.mp hu
    exact mem_biUnion.mpr ⟨u.i, stage_mem_of_mem_V hu, c.mem_stageKeys_of_mem_fiber ha hkey⟩
  · intro hu
    obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
    obtain ⟨a, ha, hstage, hs, rfl⟩ := c.mem_stageKeys_iff.mp hui
    have hlow : k-1 ≤ i := by rcases mem_stages.mp hi with e | e <;> omega
    refine mem_V.mpr ⟨a, (c.strictMono_place.monotone hlow).trans ?_, ha, ?_⟩
    · exact ((c.stage_eq_iff hs.1).mp hstage).1
    · exact c.key_eq_some.mpr ⟨hs, by rw [hstage]⟩

theorem nbr_subset_V (t : Ctx c k) (u : Key) : nbr c k t u ⊆ V c k := by
  classical
  rw [V_eq_keysIn]
  exact filter_subset ..

/-- A nonzero physical multiplicity supplies an actual pair of summands. Their
stage cuts force the coarse relation. No hypothesis `u,v ∈ V` is needed. -/
theorem mem_nbr_of_W_ne {u v : Key} (hn : n < c.place (k+1)) (hw : W c k n u v ≠ 0) :
    v ∈ nbr c k (target c k n) u := by
  classical
  have hpos := Nat.pos_of_ne_zero hw
  obtain ⟨hu, hv⟩ := W_pos_vertices hn hpos
  unfold W ChartRows.Mask.edge at hpos
  obtain ⟨ab, hab⟩ := card_pos.mp hpos
  simp only [mem_filter] at hab
  obtain ⟨hD, h₁, h₂⟩ := hab
  have rel := c.ctxRel_of_fibers (N := cap c k) h₁ h₂
    (low_le_of_mem (stage_mem_of_mem_V hu)) (le_high_of_mem (stage_mem_of_mem_V hu))
    (low_le_of_mem (stage_mem_of_mem_V hv)) (le_high_of_mem (stage_mem_of_mem_V hv))
  rw [(mem_D.mp hD).1] at rel
  exact mem_filter.mpr ⟨V_eq_keysIn c k ▸ hv, rel⟩

theorem mem_nbr_pair_of_W_ne {u v : Key} (hn : n < c.place (k+1)) (hw : W c k n u v ≠ 0) :
    u ∈ nbr c k (target c k n) v ∧ v ∈ nbr c k (target c k n) u :=
  ⟨mem_nbr_of_W_ne hn ((W_symmetric c k n u v) ▸ hw), mem_nbr_of_W_ne hn hw⟩

theorem row_subset_nbr (hn : n < c.place (k+1)) (v : Key) :
    (V c k).filter (fun u => 0 < W c k n u v) ⊆ nbr c k (target c k n) v := by
  intro u hu
  exact (mem_nbr_pair_of_W_ne hn (mem_filter.mp hu).2.ne').1

theorem active_card_le (hn : n < c.place (k+1)) (ω : Key → Bool) (v : Key) :
    ((V c k).filter (fun u => ω u = true ∧ 0 < W c k n u v)).card ≤
      ((nbr c k (target c k n) v).filter (fun u => ω u = true)).card := by
  refine card_le_card fun u hu => ?_
  obtain ⟨_, hω, hw⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_nbr_pair_of_W_ne hn hw.ne').1, hω⟩

private theorem sum_le_card_mul {α : Type*} (S : Finset α) (q : α → ℝ) {p : ℝ}
    (hq : ∀ a ∈ S, q a ≤ p) : ∑ a ∈ S, q a ≤ (S.card : ℝ) * p := by
  simpa using (sum_le_sum hq : ∑ a ∈ S, q a ≤ ∑ _a ∈ S, p)

/-- Expected positive-row degree on the physical key finset. `p` may be any
nonnegative upper bound for the probabilities on this window. -/
theorem row_mass_le (hn : n < c.place (k+1)) (q : Key → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hq : ∀ u ∈ V c k, q u ≤ p) (v : Key) :
    ∑ u ∈ (V c k).filter (fun u => 0 < W c k n u v), q u ≤
      ((nbr c k (target c k n) v).card : ℝ) * p :=
  (sum_le_card_mul _ q (fun u hu => hq u (mem_filter.mp hu).1)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (row_subset_nbr hn v))) hp)

/-- Cost shared by both the vertex and uniform degree bounds. -/
def cost (c : Chart) (k : ℕ) (B : ℕ → Finset ℕ) : ℕ :=
  ∑ i ∈ stages k, c.extraCost B i (low c k) (high c k)

theorem counts_le {B : ℕ → Finset ℕ} (hB : c.Covers B) (t : Ctx c k) (u : Key) :
    (V c k).card ≤ Fintype.card (Ctx c k) * cost c k B ∧
      (nbr c k t u).card ≤ 4 * cost c k B := by
  rw [V_eq_keysIn, c.card_context]
  exact c.keysIn_and_neighbors_le hB (stages k) (low c k) (high c k) (cap c k)
    (fun _ hi => low_le_of_mem hi) (fun _ hi => le_high_of_mem hi) t u

theorem prevalence_le (k : ℕ) {B : ℕ → Finset ℕ} (hB : c.Covers B) :
    Fintype.card (Ctx c k) * (V c k).card ≤ Fintype.card (Ctx c k) ^ 2 * cost c k B := by
  rw [sq, mul_assoc]
  exact Nat.mul_le_mul_left _ (counts_le hB (target c k 0) (c.keyAt k 0)).1

/-- The first-index-fixed finite-type row bound, also valid for oriented or cut matrices.
Only support containment, not equality of row weights, is required. -/
theorem subrow_mass_le (hn : n < c.place (k+1)) (w : ↥(V c k) → ↥(V c k) → ℝ)
    (hw : ∀ u v, w u v ≠ 0 → W c k n u v ≠ 0) (q : Key → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hq : ∀ v ∈ V c k, q v ≤ p) (u : V c k) :
    ∑ v ∈ univ.filter (fun v => w u v ≠ 0), q v ≤ ((nbr c k (target c k n) u).card : ℝ) * p := by
  classical
  refine (sum_le_card_mul _ (fun v : V c k => q v) (fun v _ => hq _ v.2)).trans ?_
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hp
  apply card_le_card_of_injOn (fun v : V c k => v.val) _ Subtype.val_injective.injOn
  intro v hv
  exact mem_nbr_of_W_ne hn (hw u v (mem_filter.mp hv).2)

/-- The second-index-fixed degree needed by the gated finite-mask law. -/
theorem subcol_active_card_le (hn : n < c.place (k+1)) (w : ↥(V c k) → ↥(V c k) → ℝ)
    (hw : ∀ u v, w u v ≠ 0 → W c k n u v ≠ 0) (ω : Key → Bool) (v : V c k) :
    (univ.filter (fun u : V c k => ω u = true ∧ w u v ≠ 0)).card ≤
      ((nbr c k (target c k n) v).filter (fun u => ω u = true)).card := by
  classical
  apply card_le_card_of_injOn (fun u : V c k => u.val) _ Subtype.val_injective.injOn
  intro u hu
  obtain ⟨_, hω, hW⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨(mem_nbr_pair_of_W_ne hn (hw u v hW)).1, hω⟩

end Physical

section Gate
open MeasureTheory ProbabilityTheory

/-- The event that the key is active under an ambient Boolean mask. -/
def activeEvent (u : Key) : Set (Key → Bool) := (Function.eval u) ⁻¹' {true}

/-- One failure event per stage, not per fine target. -/
noncomputable def fail (c : Chart) (k m : ℕ) : Set (Key → Bool) :=
  ⋃ t ∈ (univ : Finset (Ctx c k)), GateTail.fail activeEvent (V c k) (nbr c k t) m

variable {c : Chart} {k n m : ℕ} {ω : Key → Bool}

theorem measurableSet_fail (c : Chart) (k m : ℕ) : MeasurableSet (fail c k m) := by
  unfold fail GateTail.fail GateTail.overEvent
  refine univ.measurableSet_biUnion fun t _ => (V c k).measurableSet_biUnion fun v _ => ?_
  refine ((nbr c k t v).powersetCard m).measurableSet_biUnion fun S _ => S.measurableSet_biInter fun u _ => ?_
  exact (measurableSet_singleton true).preimage (measurable_pi_apply u)

theorem not_mem_fail_iff : ω ∉ fail c k m ↔
    ∀ t : Ctx c k, ∀ v ∈ V c k, ((nbr c k t v).filter (fun u => ω u = true)).card < m := by
  classical
  simp [fail, GateTail.fail, GateTail.mem_over_iff, activeEvent]

theorem gate_active_le (hn : n < c.place (k+1)) (hω : ω ∉ fail c k m) {v : Key} (hv : v ∈ V c k) :
    ((V c k).filter (fun u => ω u = true ∧ 0 < W c k n u v)).card ≤ m - 1 := by
  have hlt := (active_card_le hn ω v).trans_lt (not_mem_fail_iff.mp hω (target c k n) v hv)
  omega

/-- Direct `hGate` for a finite oriented near matrix (or any further restriction).
The same exceptional set works simultaneously for every fine target in the stage. -/
theorem gate_subcol_le (hn : n < c.place (k+1)) (w : ↥(V c k) → ↥(V c k) → ℝ)
    (hw : ∀ u v, w u v ≠ 0 → W c k n u v ≠ 0) (hω : ω ∉ fail c k m) (v : V c k) :
    (univ.filter (fun u : V c k => ω u = true ∧ w u v ≠ 0)).card ≤ m - 1 := by
  have hlt := (subcol_active_card_le hn w hw ω v).trans_lt (not_mem_fail_iff.mp hω (target c k n) v v.2)
  omega

/-- Independent full-key activations. The upper bound is in terms of coarse contexts,
whole vertices, a uniform degree bound, and a one-key marginal bound. -/
theorem measureReal_fail_le {μ : Measure (Key → Bool)} [IsFiniteMeasure μ]
    (hi : iIndepSet activeEvent μ) (m : ℕ) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hD : ∀ t : Ctx c k, ∀ u ∈ V c k, ((nbr c k t u).card : ℝ) ≤ d)
    (hA : ∀ u ∈ V c k, μ.real (activeEvent u) ≤ p) :
    μ.real (fail c k m) ≤ Fintype.card (Ctx c k) * (V c k).card * (d*p)^m := by
  simpa only [fail, card_univ, mul_assoc] using GateTail.indep_coarse_union_le hi
    (univ : Finset (Ctx c k)) (fun _ => V c k) (nbr c k) m hp hd (fun _ _ => le_rfl)
    (fun t _ u hu => hD t u hu) (fun t _ u _ v hv => hA v (nbr_subset_V t u hv))

/-- The canonical infinite product of Bernoulli masks. No independent-events or
marginal computation is left as a hypothesis. -/
theorem bernoulli_fail_le (q : Key → unitInterval) (m : ℕ) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hD : ∀ t : Ctx c k, ∀ u ∈ V c k, ((nbr c k t u).card : ℝ) ≤ d)
    (hq : ∀ u ∈ V c k, (q u : ℝ) ≤ p) :
    (Measure.infinitePi fun u => bernoulliMeasure true false (q u)).real (fail c k m) ≤
      Fintype.card (Ctx c k) * (V c k).card * (d*p)^m := by
  let μ (u : Key) := bernoulliMeasure true false (q u)
  have hi : iIndepSet activeEvent (Measure.infinitePi μ) :=
    GateTail.indep_coords μ (B := fun _ => {true}) (fun _ => measurableSet_singleton true)
  refine measureReal_fail_le hi m hp hd hD (fun u hu => ?_)
  rw [activeEvent, GateTail.measureReal_coord μ u (measurableSet_singleton true)]
  simpa [μ] using hq u hu

/-- Fully geometric degree choice. The only probabilistic input is the specified
cap on the stage-wide vertex marginals. -/
theorem bernoulli_fail_le_of_cover {B : ℕ → Finset ℕ} (hB : c.Covers B)
    (q : Key → unitInterval) (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : ∀ u ∈ V c k, (q u : ℝ) ≤ p) :
    (Measure.infinitePi fun u => bernoulliMeasure true false (q u)).real (fail c k m) ≤
      Fintype.card (Ctx c k) * (V c k).card * (((4 * cost c k B : ℕ) : ℝ)*p)^m :=
  bernoulli_fail_le q m hp (by positivity) (fun t u _ => Nat.cast_le.mpr (counts_le hB t u).2) hq

end Gate

end Erdos66.NearGate
