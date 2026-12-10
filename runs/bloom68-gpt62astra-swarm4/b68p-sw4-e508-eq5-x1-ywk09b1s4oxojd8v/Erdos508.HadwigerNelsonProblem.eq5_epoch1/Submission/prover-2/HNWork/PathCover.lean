import Submission.HNWork.GaussianDual
import Submission.HNWork.PathTracking

/-! # Predictable invariant measures have small path covers (§2)

For a compact core on which restriction is injective, `compact_core_forecast` predicts
four steps from a finite base observation. The code consists of an initial tag, a
bad-block mask, and four coarse chart tags per bad block. `tracking_tags` proves that
one sample from each occupied code fiber covers that fiber, *including epoch zero*.
The mask costs one bit per block; for all but the prescribed mass the payload costs
at most one further bit per block. This leaves room for the fixed initial tag.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal
namespace HNWork.GD
open HNWork.Dual HNWork.GaussianTower PathCover

/-- One tube per occupied code suffices. Neither the encoding nor the choice of its
representatives needs to be measurable: the resulting tubes are closed. -/
theorem tube_cover_of_tags {A : Type*} [Fintype A] {s : Set Y} {n : ℕ} {r : ℝ}
    (code : s → A) (hc : ∀ x y : s, code x = code y → ∀ j ≤ n, dist (chart j x) (chart j y) ≤ r) :
    ∃ S : Finset (ℕ → T × T), S.card ≤ Fintype.card A ∧ s ⊆ ⋃ p ∈ S, tube n r p := by
  classical
  let sample (a : A) : Y := if h : ∃ x : s, code x = a then h.choose.val else 0
  let path (a : A) := fun j ↦ chart j (sample a)
  refine ⟨Finset.univ.image path, Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx
  let u : s := ⟨x,hx⟩
  have h : ∃ y : s, code y = code u := ⟨u,rfl⟩
  refine mem_iUnion₂.mpr ⟨path (code u), Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩, ?_⟩
  change ∀ j ≤ n, dist (chart j u) (chart j (sample (code u))) ≤ r
  simpa only [sample, dif_pos h] using hc u h.choose h.choose_spec.symm

/-- Only `V`-invariance is needed in the path-counting argument. -/
theorem small_of_predictable {μ : Measure Y} [IsFiniteMeasure μ]
    (hV : MeasurePreserving V μ μ) (hd : Determined μ) : Small μ := by
  classical
  intro r hr ε hε
  obtain ⟨M,phaseTag,hphase⟩ := compact_tags (s := (univ : Set (T × T))) isCompact_univ
    (by norm_num : (0:ℝ) < 1/20) id (fun _ ↦ mem_univ _)
  let A := Fin 4 → Fin M
  let D := Fintype.card A + 1
  have hD : Fintype.card A ≤ 2^D := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  have hD0 : (D : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  obtain ⟨K,hK,hp,hmass⟩ := hd.compact_core (b := ε / D) (ENNReal.div_pos_iff.mpr ⟨hε.ne',by simp⟩)
  have hsmall : (D : ℝ≥0∞) * μ Kᶜ < ε := by
    simpa only [ENNReal.mul_div_cancel hD0 (ENNReal.natCast_ne_top D)] using
      (ENNReal.mul_lt_mul_iff_right hD0 (ENNReal.natCast_ne_top D)).mpr hmass
  obtain ⟨N,tag,htrack⟩ := tracking_tags hK hp hr phaseTag hphase
  filter_upwards [eventually_code_budget N] with n budget
  let k := n/4+1
  let s : Set Y := {x | D*(badBlocks K k x).card ≤ k}
  let pay (x : Y) (i : Fin k) : A := fun t ↦ phaseTag (chart (4*i.val+(t.val+1)) x)
  let code (x : s) : Fin N × Record A k D :=
    (tag x.val, ⟨⟨badBlocks K k x.val,x.property⟩, fun i ↦ pay x.val i.val⟩)
  obtain ⟨S,hcard,hcov⟩ := tube_cover_of_tags (n := n) (r := r) code (by
    intro x y e j hj
    have et : tag x.val = tag y.val := congrArg Prod.fst e
    obtain ⟨hm,hpay⟩ := record_eq (congrArg Prod.snd e : (code x).2 = (code y).2)
    apply htrack k x.val y.val et hm (fun i hi t ↦ congrFun (hpay i hi) t) j
    dsimp [k]; omega)
  refine ⟨S, ?_, ?_⟩
  · have hc : Fintype.card (Fin N × Record A k D) = N * Fintype.card (Record A k D) := by simp
    exact hcard.trans (hc.le.trans ((Nat.mul_le_mul_left _ (card_record A k D hD)).trans budget))
  · apply lt_of_le_of_lt (measure_mono (t := {x | k < D * (badBlocks K k x).card}) ?_)
    · exact (measure_many_bad hV hK.isClosed.measurableSet D k (Nat.succ_pos _)).trans_lt hsmall
    · intro x hx; change k < D * (badBlocks K k x).card
      exact Nat.lt_of_not_ge (fun h ↦ hx (hcov h))

/-- §2, for arbitrary finite measures (including the zero measure). -/
theorem small_of_determined {μ : Measure Y} [IsFiniteMeasure μ]
    (hμ : Invariant μ) (hd : Determined μ) : Small μ := small_of_predictable hμ.1 hd

end HNWork.GD
