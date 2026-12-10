import Submission.Proof.HeightCalibratePhysical

/-! Actual child objects and optional linear-degree pruning. Pruning happens
only after the common least-side floor has been proved. -/
namespace HeightCalibrate.Calibrated
open Finset Reading Audit104.FollowForce
noncomputable section
open scoped Classical
variable {I E F : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
  [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]
variable {T : Slots I E} {C : Finset E} {G : Reading I E F} {B : ℕ} (O : Calibrated B T C G)

theorem keep_sub : O.keep ⊆ C := O.expensive.trans O.sub

def ordinary (good : G.Good T C) := (good.mono O.keep_sub).ordinary
def frame (good : G.Good T C) := (good.mono O.keep_sub).frame

@[simp] theorem ordinary_count (good : G.Good T C) : (O.ordinary good).sites.card = O.keep.card :=
  (good.mono O.keep_sub).site_count

theorem frame_caps (good : G.Good T C) : (O.frame good).Caps ℂ (heightCost B*O.J) := by
  have sub : used T O.keep ⊆ used T C := union_subset_union (union_subset_union (image_mono _ O.keep_sub) (image_mono _ O.keep_sub)) (image_mono _ O.keep_sub)
  intro i hi a; have bound := O.pins i (sub hi); cases a; exact bound.1; exact bound.2

/-- Optionally peel to minimum marked degree on the SAME expensive marks and
with the same scale. Each remaining site is a physical image of a keep key,
so none of the three lower bounds is lost. -/
theorem pruned (good : G.Good T C) (hb : 0 < B) : let U := O.ordinary good
    ∃ Y : Finset ℂ, ∃ hs : Y ⊆ U.sites,
      (T.pins.card:ℝ)^2 ≤ 8*quantDen B*Y.card ∧
      (∀ p ∈ (U.restrict Y hs).pins, (T.pins.card:ℝ) ≤ 8*quantDen B*MesoPack.degree U.key Y p) ∧
      ∀ z ∈ Y, ∃ e ∈ O.keep, G.center e = z ∧ O.J ≤ primaryHeight G (MixedMinor.curveLaw ℂ) T e ∧
        O.J ≤ primaryHeight G (MixedMinor.curveLaw ℂ) T.ac e ∧ O.J ≤ primaryHeight G (MixedMinor.curveLaw ℂ) T.bc e := by
  let U := O.ordinary good; let n := T.pins.card; let K : ℝ := quantDen B
  have kp : 0 < K := by dsimp [K,quantDen,amp]; positivity
  have np : U.pins.card ≤ n := by
    apply card_image_le.trans (card_le_card ?_); intro i hi
    have h : i ∈ O.keep.image T.p ∪ O.keep.image T.q ∪ O.keep.image T.r := hi
    simp only [mem_union,mem_image] at h
    rcases h with (⟨e,_,rfl⟩|⟨e,_,rfl⟩)|⟨e,_,rfl⟩
    · exact T.own_mem e
    · exact (T.end_mem e).1
    · exact (T.end_mem e).2
  have mass : (n:ℝ)^2 ≤ 4*K*U.sites.card := by dsimp only [K,n,U]; rw [O.ordinary_count]; exact_mod_cast O.mass
  have budget : (4*K)⁻¹*(n:ℝ)^2 ≤ U.sites.card := by rw [← div_eq_inv_mul]; exact (div_le_iff₀ (by positivity)).2 (by linarith only [mass])
  obtain ⟨Y,hs,large,deg⟩ := U.dense_core (by positivity) np budget
  have unit : 8*K*((4*K)⁻¹/2) = 1 := by field_simp; norm_num
  refine ⟨Y,hs,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left large (show 0 ≤ 8*K by positivity); rwa [← mul_assoc,unit,one_mul] at h
  · intro p hp; have h := mul_le_mul_of_nonneg_left (deg p hp) (show 0 ≤ 8*K by positivity); rwa [← mul_assoc,unit,one_mul] at h
  · intro z hz; obtain ⟨e,he,eq⟩ := mem_image.mp (hs hz : z ∈ O.keep.image G.center); exact ⟨e,he,eq,O.floors e he⟩
end
end HeightCalibrate.Calibrated
