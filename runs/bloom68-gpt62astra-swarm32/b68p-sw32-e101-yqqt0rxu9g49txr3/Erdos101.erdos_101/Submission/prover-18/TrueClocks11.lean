import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-! # Bilateral line rates give abundant actual marked events in two signed clocks

The reverse half-open prefix is `[1-n,1)`, not `[-n,0)`.  We take differences of
integer prefixes lying strictly inside the desired real clocks.  We allow weights
at most one per true event ID, and zero on all other IDs.  A large formal mass
thus supplies a *finite set of distinct true names*, even without any a priori
bound on the time multiplicities.  For unit weights we also recover the exact
finite closed-window roster.  No stationarity or uniformity across lines is used.
-/

namespace Erdos101.TrueClocks11

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

variable {E : Type*}

/-- The actual signed closed window of true event names on one line. -/
def slab (hit : E → Prop) (t : E → ℝ) (σ lo hi : ℝ) : Set E :=
  {e | hit e ∧ σ * t e ∈ Icc lo hi}

/-- Strict abundance, certified by an honest finite subset of the actual window. -/
def Many (hit : E → Prop) (t : E → ℝ) (σ lo hi B : ℝ) : Prop :=
  ∃ W : Finset E, B < (W.card : ℝ) ∧ ∀ e ∈ W, hit e ∧ σ * t e ∈ Icc lo hi

/-- Both signs simultaneously; the sign may be chosen after observing the sample. -/
def Good (hit : E → Prop) (t : E → ℝ) (a R B : ℝ) : Prop :=
  ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    Many hit t σ (a * R) (2 * a * R) B ∧ Many hit t σ (3 * a * R) (4 * a * R) B

/-- Unit weight per true name, with all dummies and nonincident names masked. -/
def oneWeight (hit : E → Prop) (e : E) : ℝ≥0∞ := by
  classical exact if hit e then 1 else 0

/-- The exact half-open weighted count of the original (not signed) times. -/
def intervalMass (t : E → ℝ) (w : E → ℝ≥0∞) (l u : ℝ) : ℝ≥0∞ :=
  ∑' e, if t e ∈ Ico l u then w e else 0

/-- The two natural-prefix rate clauses, matching the `[1-n,1)` reverse convention. -/
def Bilateral (t : E → ℝ) (w : E → ℝ≥0∞) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (intervalMass t w 0 n).toReal / n) atTop (𝓝 L) ∧
  Tendsto (fun n : ℕ ↦ (intervalMass t w (1 - n) 1).toReal / n) atTop (𝓝 L)

theorem tsum_oneWeight (hit : E → Prop) : ∑' e, oneWeight hit e = ({e | hit e}.encard : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype {e | hit e} (fun _ : E ↦ (1 : ℝ≥0∞))]
  apply tsum_congr
  intro e
  by_cases he : hit e <;> simp [oneWeight, indicator, he]

theorem intervalMass_oneWeight (hit : E → Prop) (t : E → ℝ) (l u : ℝ) :
    intervalMass t (oneWeight hit) l u = ({e | hit e ∧ t e ∈ Ico l u}.encard : ℝ≥0∞) := by
  classical
  rw [← tsum_oneWeight]
  apply tsum_congr
  intro e
  by_cases h : t e ∈ Ico l u <;> simp [oneWeight, h]

/-- The real-valued unit prefix is the actual natural cardinal, including the
common junk value zero on infinite sets. Use `finite_true_Icc` on positive rates. -/
theorem intervalMass_toReal_oneWeight (hit : E → Prop) (t : E → ℝ) (l u : ℝ) :
    (intervalMass t (oneWeight hit) l u).toReal = (({e | hit e ∧ t e ∈ Ico l u}.ncard : ℕ) : ℝ) := by
  rw [intervalMass_oneWeight]
  rcases ({e | hit e ∧ t e ∈ Ico l u} : Set E).finite_or_infinite with hf | hi
  · rw [hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.toReal_natCast, ncard_eq_toFinset_card _ hf]
  · rw [hi.encard_eq, ENat.toENNReal_top, ENNReal.toReal_top, hi.ncard, Nat.cast_zero]

/-- For a finite true slab the witness formulation is exactly a cardinal threshold. -/
theorem many_iff_ncard {hit : E → Prop} {t : E → ℝ} {σ lo hi B : ℝ}
    (hf : (slab hit t σ lo hi).Finite) :
    Many hit t σ lo hi B ↔ B < ((slab hit t σ lo hi).ncard : ℝ) := by
  rw [ncard_eq_toFinset_card _ hf]
  constructor
  · rintro ⟨W,hW,hm⟩
    have hsub : W ⊆ hf.toFinset := fun e he ↦ hf.mem_toFinset.mpr (hm e he)
    exact hW.trans_le (by exact_mod_cast Finset.card_le_card hsub)
  · exact fun h ↦ ⟨hf.toFinset, h, fun _ he ↦ hf.mem_toFinset.mp he⟩

/-- A large weighted prefix difference gives many true names.  No atom contributes
more than one and dummies have zero weight. The smaller prefix must have finite mass. -/
private theorem many_of_gap {hit : E → Prop} {t : E → ℝ} {w : E → ℝ≥0∞}
    (hw : ∀ e, w e ≤ oneWeight hit e) {l u l' u' σ lo hi B : ℝ}
    (ht : ∀ e, t e ∈ Ico l u → t e ∉ Ico l' u' → σ * t e ∈ Icc lo hi)
    (hf : intervalMass t w l' u' ≠ ∞)
    (hgap : B < (intervalMass t w l u).toReal - (intervalMass t w l' u').toReal) :
    Many hit t σ lo hi B := by
  classical
  let S := slab hit t σ lo hi
  rcases S.finite_or_infinite with hS | hS
  · have hle : intervalMass t w l u ≤ intervalMass t w l' u' + (S.encard : ℝ≥0∞) := by
      rw [show (S.encard : ℝ≥0∞) = ∑' e, oneWeight (· ∈ S) e from (tsum_oneWeight _).symm]
      unfold intervalMass
      rw [← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro e
      by_cases h : t e ∈ Ico l u
      · by_cases h' : t e ∈ Ico l' u'
        · simp [h, h']
        · simpa [h, h', S, slab, oneWeight, (ht e h h').1, (ht e h h').2] using hw e
      · simp [h]
    rw [hS.encard_eq_coe_toFinset_card, ENat.toENNReal_coe] at hle
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.natCast_ne_top _⟩) hle
    rw [ENNReal.toReal_add hf (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast] at hreal
    exact ⟨hS.toFinset, by linarith, fun _ he ↦ hS.mem_toFinset.mp he⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt B
    obtain ⟨W, hW, hc⟩ := hS.exists_subset_card_eq n
    exact ⟨W, hc ▸ hn, fun _ he ↦ hW he⟩

/-- Rounding the inner boundary up with one extra guard cell works for both
orientations (including the shifted reverse origin). -/
private def inn (lo R : ℝ) : ℕ := ⌈lo * R⌉₊ + 1
private def out (hi R : ℝ) : ℕ := ⌊hi * R⌋₊

private theorem scaled_mass {m : ℕ → ℝ≥0∞} {L z : ℝ} {k : ℝ → ℕ}
    (hm : Tendsto (fun n : ℕ ↦ (m n).toReal / n) atTop (𝓝 L))
    (hk : Tendsto k atTop atTop) (hr : Tendsto (fun R ↦ (k R : ℝ) / R) atTop (𝓝 z)) :
    Tendsto (fun R ↦ (m (k R)).toReal / R) atTop (𝓝 (L * z)) := by
  apply ((hm.comp hk).mul hr).congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with R hR
  change (m (k R)).toReal / (k R : ℝ) * ((k R : ℝ) / R) = _
  rw [div_mul_div_comm, mul_comm _ (k R : ℝ), mul_div_mul_left]
  exact_mod_cast hR.ne'

private theorem eventually_prefix_gap {m : ℕ → ℝ≥0∞} {L lo hi K : ℝ}
    (D : ℝ) (hL : 0 < L) (hlo : 0 < lo) (hhi : 0 < hi) (hK : K < L * (hi-lo))
    (hm : Tendsto (fun n : ℕ ↦ (m n).toReal / n) atTop (𝓝 L)) :
    ∀ᶠ R : ℝ in atTop, m (inn lo R) ≠ ∞ ∧
      K*R + D < (m (out hi R)).toReal - (m (inn lo R)).toReal := by
  have hi' : Tendsto (inn lo) atTop atTop := (tendsto_add_atTop_nat 1).comp
    (tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hlo))
  have ho' : Tendsto (out hi) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hhi)
  have hdiv (d : ℝ) : Tendsto (fun R : ℝ ↦ d/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hi'' : Tendsto (fun R ↦ (inn lo R : ℝ) / R) atTop (𝓝 lo) := by
    simpa [inn, add_div] using (tendsto_nat_ceil_mul_div_atTop hlo.le).add (hdiv 1)
  have ho'' : Tendsto (fun R ↦ (out hi R : ℝ) / R) atTop (𝓝 hi) := tendsto_nat_floor_mul_div_atTop hhi.le
  have hdiff := (scaled_mass hm ho' ho'').sub (scaled_mass hm hi' hi'')
  have hKd : Tendsto (fun R : ℝ ↦ K + D / R) atTop (𝓝 K) := by simpa using (hdiv D).const_add K
  filter_upwards [hKd.eventually_lt hdiff (by linarith), (hm.comp hi').eventually_const_lt hL,
      eventually_gt_atTop (0 : ℝ)] with R hgap hpos hR
  refine ⟨fun hm' ↦ ?_, ?_⟩
  · change 0 < (m (inn lo R)).toReal / _ at hpos
    simp [hm'] at hpos
  · change K + D/R < (m (out hi R)).toReal / R - (m (inn lo R)).toReal / R at hgap
    rw [← sub_div] at hgap
    simpa only [add_mul, div_mul_cancel₀ _ hR.ne'] using (lt_div_iff₀ hR).mp hgap

/-- One arbitrary proportionate window, in both signs, at *all* sufficiently large real scales. -/
theorem eventually_many_weighted {hit : E → Prop} {t : E → ℝ} {w : E → ℝ≥0∞}
    {L lo hi K : ℝ} (hw : ∀ e, w e ≤ oneWeight hit e) (hrate : Bilateral t w L)
    (hL : 0 < L) (hlo : 0 < lo) (hhi : 0 < hi) (hK : K < L*(hi-lo)) (D : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → Many hit t σ (lo*R) (hi*R) (K*R+D) := by
  have hp := eventually_prefix_gap (m := fun n ↦ intervalMass t w 0 n) D hL hlo hhi hK hrate.1
  have hn := eventually_prefix_gap (m := fun n ↦ intervalMass t w (1-n) 1) D hL hlo hhi hK hrate.2
  filter_upwards [hp, hn, eventually_ge_atTop (0 : ℝ)] with R hpos hneg hR
  have hi_bound : (out hi R : ℝ) ≤ hi*R := Nat.floor_le (mul_nonneg hhi.le hR)
  have lo_bound : lo*R + 1 ≤ (inn lo R : ℝ) := by
    simpa [inn] using add_le_add_left (Nat.le_ceil (lo*R)) 1
  intro σ hσ
  rcases hσ with rfl | rfl
  · refine many_of_gap hw (fun e he he' ↦ ?_) hpos.1 hpos.2
    have hlt : (inn lo R : ℝ) ≤ t e := not_lt.mp fun h ↦ he' ⟨he.1,h⟩
    exact ⟨by rw [one_mul]; linarith, by rw [one_mul]; exact he.2.le.trans hi_bound⟩
  · refine many_of_gap hw (fun e he he' ↦ ?_) hneg.1 hneg.2
    have hlt : t e < 1 - (inn lo R : ℝ) := not_le.mp fun h ↦ he' ⟨h,he.2⟩
    obtain ⟨hl,_⟩ := he
    exact ⟨by linarith, by linarith⟩

/-- Main weighted consumer: **every sign and both clocks**, on any divergent scale
sequence. `D` is any fixed additive allowance, e.g. 2 for the ruler application. -/
theorem eventually_good_weighted {hit : E → Prop} {t : E → ℝ} {w : E → ℝ≥0∞}
    {L c a K : ℝ} {R : ℕ → ℝ} (hw : ∀ e, w e ≤ oneWeight hit e)
    (hrate : Bilateral t w L) (hc : 0 < c) (hcL : c ≤ L) (ha : 0 < a)
    (hK : K < c*a) (D : ℝ) (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, Good hit t a (R n) (K * R n + D) := by
  have hK' := hK.trans_le (mul_le_mul_of_nonneg_right hcL ha.le)
  have h₁ := eventually_many_weighted (lo := a) (hi := 2*a) hw hrate (hc.trans_le hcL) ha
    (by linarith) (by linarith) D
  have h₂ := eventually_many_weighted (lo := 3*a) (hi := 4*a) hw hrate (hc.trans_le hcL)
    (by linarith) (by linarith) (by linarith) D
  filter_upwards [hR.eventually h₁, hR.eventually h₂] with n h₁ h₂
  exact fun σ hσ ↦ ⟨h₁ σ hσ,h₂ σ hσ⟩

/-- Unit-weight specialization, counting each actual incident name just once. -/
theorem eventually_good {hit : E → Prop} {t : E → ℝ} {L c a K : ℝ} {R : ℕ → ℝ}
    (hrate : Bilateral t (oneWeight hit) L) (hc : 0 < c) (hcL : c ≤ L) (ha : 0 < a)
    (hK : K < c*a) (D : ℝ) (hR : Tendsto R atTop atTop) :
    ∀ᶠ n in atTop, Good hit t a (R n) (K * R n + D) :=
  eventually_good_weighted (fun _ ↦ le_rfl) hrate hc hcL ha hK D hR

/-- Nonzero unit-weight rates imply local finiteness of true names in every bounded
window. In particular `toReal ∞ = 0` cannot fake this positive-rate hypothesis. -/
theorem finite_true_Icc {hit : E → Prop} {t : E → ℝ} {L : ℝ}
    (hr : Bilateral t (oneWeight hit) L) (hL : 0 < L) (lo hi : ℝ) :
    {e | hit e ∧ t e ∈ Icc lo hi}.Finite := by
  have hp : ∀ᶠ n : ℕ in atTop, {e | hit e ∧ t e ∈ Ico 0 (n : ℝ)}.Finite := by
    filter_upwards [hr.1.eventually_const_lt hL] with n hn
    by_contra hinf
    rw [intervalMass_oneWeight, Infinite.encard_eq hinf, ENat.toENNReal_top, ENNReal.toReal_top, zero_div] at hn
    exact hn.false
  have hn : ∀ᶠ n : ℕ in atTop, {e | hit e ∧ t e ∈ Ico (1 - (n : ℝ)) 1}.Finite := by
    filter_upwards [hr.2.eventually_const_lt hL] with n hn
    by_contra hinf
    rw [intervalMass_oneWeight, Infinite.encard_eq hinf, ENat.toENNReal_top, ENNReal.toReal_top, zero_div] at hn
    exact hn.false
  have htop : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨n, hpos, hneg, hhi, hlo⟩ := (hp.and (hn.and
    ((htop.eventually (eventually_gt_atTop hi)).and (htop.eventually (eventually_ge_atTop (1-lo)))))).exists
  refine (hpos.union hneg).subset fun e he ↦ ?_
  obtain ⟨he,ht₁,ht₂⟩ := he
  by_cases ht : 0 ≤ t e
  · exact Or.inl ⟨he,ht,lt_of_le_of_lt ht₂ hhi⟩
  · exact Or.inr ⟨he,by linarith,by linarith⟩

/-- Finiteness of the *entire closed signed slab*, not just the extracted inner core. -/
theorem finite_slab {hit : E → Prop} {t : E → ℝ} {L σ : ℝ}
    (hr : Bilateral t (oneWeight hit) L) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) (lo hi : ℝ) :
    (slab hit t σ lo hi).Finite := by
  rcases hσ with rfl | rfl
  · simpa [slab] using finite_true_Icc hr hL lo hi
  · refine (finite_true_Icc hr hL (-hi) (-lo)).subset fun e he ↦ ?_
    obtain ⟨hh,ht₁,ht₂⟩ := he
    exact ⟨hh, by linarith, by linarith⟩

/-- Exact Finset, with no finite ambient-roster assumption. -/
def exactSlab {hit : E → Prop} {t : E → ℝ} {L σ : ℝ}
    (hr : Bilateral t (oneWeight hit) L) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) (lo hi : ℝ) :
    Finset E := (finite_slab hr hL hσ lo hi).toFinset

@[simp] theorem mem_exactSlab {hit : E → Prop} {t : E → ℝ} {L σ : ℝ}
    (hr : Bilateral t (oneWeight hit) L) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) (lo hi : ℝ)
    (e : E) : e ∈ exactSlab hr hL hσ lo hi ↔ hit e ∧ σ*t e ∈ Icc lo hi :=
  (finite_slab hr hL hσ lo hi).mem_toFinset

theorem many_iff_card_exactSlab {hit : E → Prop} {t : E → ℝ} {L σ : ℝ}
    (hr : Bilateral t (oneWeight hit) L) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) (lo hi B : ℝ) :
    Many hit t σ lo hi B ↔ B < ((exactSlab hr hL hσ lo hi).card : ℝ) := by
  rw [many_iff_ncard (finite_slab hr hL hσ lo hi), ncard_eq_toFinset_card _ (finite_slab hr hL hσ lo hi)]
  rfl

/-- Inject true event names into another roster; neither surjectivity nor any map
on inactive names is needed. Useful when passing from total names to active subtypes. -/
theorem Many.mapHits {F : Type*} {hit : E → Prop} {hit' : F → Prop} {t : E → ℝ} {t' : F → ℝ}
    {σ lo hi B : ℝ} (H : Many hit t σ lo hi B) (f : Subtype hit ↪ F)
    (hf : ∀ e : Subtype hit, hit' (f e) ∧ t' (f e) = t e) : Many hit' t' σ lo hi B := by
  obtain ⟨W,hW,hm⟩ := H
  let g : {e // e ∈ W} ↪ Subtype hit := ⟨fun e ↦ ⟨e.1,(hm e.1 e.2).1⟩,
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Subtype hit → E) h)⟩
  refine ⟨W.attach.map (g.trans f), by simpa using hW, fun j hj ↦ ?_⟩
  obtain ⟨e,_,rfl⟩ := Finset.mem_map.mp hj
  exact ⟨(hf (g e)).1, by rw [show (g.trans f) e = f (g e) from rfl, (hf (g e)).2]; exact (hm e.1 e.2).2⟩

theorem Good.mapHits {F : Type*} {hit : E → Prop} {hit' : F → Prop} {t : E → ℝ} {t' : F → ℝ}
    {a R B : ℝ} (H : Good hit t a R B) (f : Subtype hit ↪ F)
    (hf : ∀ e : Subtype hit, hit' (f e) ∧ t' (f e) = t e) : Good hit' t' a R B :=
  fun σ hσ ↦ ⟨((H σ hσ).1.mapHits f hf), ((H σ hσ).2.mapHits f hf)⟩

/-- Covariance in its weakest form: a bijection on *true* names at the two lines,
preserving event time there. No relabeling on dummies is needed for this lemma. -/
theorem good_iff_of_hitEquiv {F : Type*} {hit : E → Prop} {hit' : F → Prop}
    {t : E → ℝ} {t' : F → ℝ} (q : Subtype hit ≃ Subtype hit')
    (ht : ∀ e : Subtype hit, t' (q e) = t e) (a R B : ℝ) :
    Good hit' t' a R B ↔ Good hit t a R B := by
  constructor
  · intro H
    apply H.mapHits (q.symm.toEmbedding.trans (Function.Embedding.subtype _))
    intro e
    exact ⟨(q.symm e).2, by simpa using (ht (q.symm e)).symm⟩
  · exact fun H ↦ H.mapHits (q.toEmbedding.trans (Function.Embedding.subtype _))
      fun e ↦ ⟨(q e).2, ht e⟩

/-- Actual marked-event and line names, with Borel active flags, times and incidences.
No quotient of the IDs by their times: distinct IDs may have equal readouts. -/
structure MarkedArray (Ω I E : Type*) [MeasurableSpace Ω] where
  live : Ω → I → Prop
  active : Ω → E → Prop
  incident : Ω → I → E → Prop
  time : Ω → E → ℝ
  measurable_live : ∀ i, MeasurableSet {x | live x i}
  measurable_active : ∀ e, MeasurableSet {x | active x e}
  measurable_incident : ∀ i e, MeasurableSet {x | incident x i e}
  measurable_time : ∀ e, Measurable fun x ↦ time x e

namespace MarkedArray
variable {Ω I : Type*} [MeasurableSpace Ω]

/-- Constructor from the actual slot array; only Borel coordinate readouts are required. -/
def ofSlots [MeasurableSpace I] [MeasurableSingletonClass I] (live : Ω → I → Prop)
    (active : Ω → E → Prop) (edge : Ω → E → Fin 4 → I) (time : Ω → E → ℝ)
    (hl : ∀ i, MeasurableSet {x | live x i}) (ha : ∀ e, MeasurableSet {x | active x e})
    (he : ∀ e k, Measurable fun x ↦ edge x e k) (ht : ∀ e, Measurable fun x ↦ time x e) :
    MarkedArray Ω I E where
  live := live
  active := active
  time := time
  incident x i e := ∃ k, edge x e k = i
  measurable_live := hl
  measurable_active := ha
  measurable_time := ht
  measurable_incident i e := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun k ↦ (he e k) (measurableSet_singleton i)

variable (A : MarkedArray Ω I E)

def hit (x : Ω) (i : I) (e : E) : Prop := A.active x e ∧ A.incident x i e

theorem measurableSet_hit (i : I) (e : E) : MeasurableSet {x | A.hit x i e} :=
  (A.measurable_active e).inter (A.measurable_incident i e)

/-- The concrete one-per-event input weight on the labelled Palm base `(Ω × I) × E`. -/
def eventWeight (z : (Ω × I) × E) : ℝ≥0∞ := oneWeight (A.hit z.1.1 z.1.2) z.2

theorem measurable_eventWeight [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] : Measurable A.eventWeight := by
  classical
  apply measurable_from_prod_countable_left
  intro e
  apply measurable_from_prod_countable_left
  intro i
  exact Measurable.ite (A.measurableSet_hit i e) measurable_const measurable_const

/-- Convert to active event subtypes at the selected sample, as used by the
deterministic finite-window geometry. Card thresholds and signs are unchanged. -/
theorem good_active {x : Ω} {i : I} {a R B : ℝ} (H : Good (A.hit x i) (A.time x) a R B) :
    Good (fun e : {e // A.active x e} ↦ A.incident x i e) (fun e ↦ A.time x e) a R B := by
  let f : Subtype (A.hit x i) ↪ Subtype (A.active x) :=
    ⟨fun e ↦ ⟨e.1, e.2.1⟩, fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Subtype (A.active x) → E) h)⟩
  exact H.mapHits f fun e ↦ ⟨e.2.2,rfl⟩

/-- A live line is bad at this scale if at least one of the four true clocks fails. -/
def bad (a R B : ℝ) (x : Ω) (i : I) : Prop := A.live x i ∧ ¬ Good (A.hit x i) (A.time x) a R B

/-- The decreasing envelope for the vertical density argument. -/
def badTail (a : ℝ) (R B : ℕ → ℝ) (M : ℕ) (x : Ω) (i : I) : Prop :=
  ∃ n ≥ M, A.bad a (R n) (B n) x i

theorem measurableSet_many [Countable E] (i : I) (σ lo hi B : ℝ) :
    MeasurableSet {x | Many (A.hit x i) (A.time x) σ lo hi B} := by
  classical
  simp only [Many, ofPred_exists]
  refine MeasurableSet.iUnion fun W ↦ ?_
  by_cases hW : B < (W.card : ℝ)
  · simp only [hW, true_and, ofPred_forall]
    exact MeasurableSet.iInter fun e ↦ MeasurableSet.iInter fun _he ↦
      (A.measurableSet_hit i e).inter ((measurable_const.mul (A.measurable_time e)) measurableSet_Icc)
  · simp [hW]

theorem measurableSet_good [Countable E] (i : I) (a R B : ℝ) :
    MeasurableSet {x | Good (A.hit x i) (A.time x) a R B} := by
  let S (σ : ℝ) := {x | Many (A.hit x i) (A.time x) σ (a*R) (2*a*R) B ∧
                         Many (A.hit x i) (A.time x) σ (3*a*R) (4*a*R) B}
  have hm (σ : ℝ) : MeasurableSet (S σ) :=
    (A.measurableSet_many i _ _ _ _).inter (A.measurableSet_many i _ _ _ _)
  have hEq : {x | Good (A.hit x i) (A.time x) a R B} = S 1 ∩ S (-1) := by
    ext x
    exact ⟨fun H ↦ ⟨H 1 (Or.inl rfl), H (-1) (Or.inr rfl)⟩, fun H σ h ↦ by rcases h with rfl | rfl; exact H.1; exact H.2⟩
  rw [hEq]
  exact (hm _).inter (hm _)

theorem measurableSet_bad [Countable E] (a R B : ℝ) (i : I) : MeasurableSet {x | A.bad a R B x i} :=
  (A.measurable_live i).inter (A.measurableSet_good i a R B).compl

theorem measurableSet_badTail [Countable E] (a : ℝ) (R B : ℕ → ℝ) (M : ℕ) (i : I) :
    MeasurableSet {x | A.badTail a R B M x i} := by
  simp only [badTail, ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : n ≥ M
  · simpa only [hn, true_and] using A.measurableSet_bad a (R n) (B n) i
  · simp [hn]

theorem measurableSet_bad_pair [Countable E] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] (a R B : ℝ) : MeasurableSet {p : Ω × I | A.bad a R B p.1 p.2} :=
  measurableSet_setOfPred.mpr (measurable_from_prod_countable_left fun i ↦
    measurableSet_setOfPred.mp (A.measurableSet_bad a R B i))

theorem measurableSet_badTail_pair [Countable E] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] (a : ℝ) (R B : ℕ → ℝ) (M : ℕ) :
    MeasurableSet {p : Ω × I | A.badTail a R B M p.1 p.2} :=
  measurableSet_setOfPred.mpr (measurable_from_prod_countable_left fun i ↦
    measurableSet_setOfPred.mp (A.measurableSet_badTail a R B M i))

theorem badTail_anti {a : ℝ} {R B : ℕ → ℝ} {M N : ℕ} {x : Ω} {i : I} (hMN : M ≤ N) :
    A.badTail a R B N x i → A.badTail a R B M x i :=
  fun ⟨n,hn,h⟩ ↦ ⟨n,hMN.trans hn,h⟩

theorem eventually_not_badTail_of_eventually_good {a : ℝ} {R B : ℕ → ℝ} {x : Ω} {i : I}
    (H : A.live x i → ∀ᶠ n in atTop, Good (A.hit x i) (A.time x) a (R n) (B n)) :
    ∀ᶠ M in atTop, ¬ A.badTail a R B M x i := by
  by_cases h : A.live x i
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (H h)
    exact eventually_atTop.mpr ⟨N,fun _ hM ⟨n,hn,hb⟩ ↦ hb.2 (hN n (hM.trans hn))⟩
  · exact Eventually.of_forall fun _ ⟨_,_,hb⟩ ↦ h hb.1

/-- The decreasing bad tail disappears on *each fixed* eligible line (inactive
lines are ignored). It asserts no uniform rate over a growing list of labels. -/
theorem eventually_not_badTail {a c K : ℝ} {R : ℕ → ℝ} {x : Ω} {i : I}
    (hrate : A.live x i → ∃ L, c ≤ L ∧ Bilateral (A.time x) (oneWeight (A.hit x i)) L)
    (hc : 0 < c) (ha : 0 < a) (hK : K < c*a) (D : ℝ) (hR : Tendsto R atTop atTop) :
    ∀ᶠ M in atTop, ¬ A.badTail a R (fun n ↦ K*R n + D) M x i := by
  apply A.eventually_not_badTail_of_eventually_good
  intro h
  obtain ⟨L,hcL,hbi⟩ := hrate h
  exact eventually_good hbi hc hcL ha hK D hR

/-- Pointwise data for one vertical observer change and its **old-to-new** name maps.
Only the flags must transport on inactive names; geometric readouts matter only on
active event names. No choice of a sign from the (changing) ordinate is made. -/
structure Vertical (x y : Ω) (p : I → I) (q : E ≃ E) : Prop where
  live_iff (i) : A.live y (p i) ↔ A.live x i
  active_iff (e) : A.active y (q e) ↔ A.active x e
  incident_iff (i e) : A.active x e → (A.incident y (p i) (q e) ↔ A.incident x i e)
  time_eq (e) : A.active x e → A.time y (q e) = A.time x e

namespace Vertical
variable {A} {x y : Ω} {p : I → I} {q : E ≃ E}

theorem hit_iff (V : A.Vertical x y p q) (i : I) (e : E) : A.hit y (p i) (q e) ↔ A.hit x i e := by
  constructor
  · rintro ⟨h,hi⟩
    have ha := (V.active_iff e).mp h
    exact ⟨ha,(V.incident_iff _ _ ha).mp hi⟩
  · rintro ⟨h,hi⟩
    exact ⟨(V.active_iff e).mpr h,(V.incident_iff _ _ h).mpr hi⟩

theorem eventWeight_eq (V : A.Vertical x y p q) (i : I) (e : E) :
    A.eventWeight ((y, p i), q e) = A.eventWeight ((x, i), e) := by
  change oneWeight (A.hit y (p i)) (q e) = oneWeight (A.hit x i) e
  by_cases h : A.hit x i e <;> simp [oneWeight, V.hit_iff i e, h]

theorem good_iff (V : A.Vertical x y p q) (i : I) (a R B : ℝ) :
    Good (A.hit y (p i)) (A.time y) a R B ↔ Good (A.hit x i) (A.time x) a R B :=
  good_iff_of_hitEquiv (q.subtypeEquiv fun e ↦ (V.hit_iff i e).symm)
    (fun e ↦ V.time_eq e e.2.1) a R B

theorem bad_iff (V : A.Vertical x y p q) (a R B : ℝ) (i : I) :
    A.bad a R B y (p i) ↔ A.bad a R B x i :=
  and_congr (V.live_iff i) (not_congr (V.good_iff i a R B))

theorem badTail_iff (V : A.Vertical x y p q) (a : ℝ) (R B : ℕ → ℝ) (M : ℕ) (i : I) :
    A.badTail a R B M y (p i) ↔ A.badTail a R B M x i := by
  simp only [badTail, V.bad_iff]

end Vertical
end MarkedArray
end
end Erdos101.TrueClocks11
