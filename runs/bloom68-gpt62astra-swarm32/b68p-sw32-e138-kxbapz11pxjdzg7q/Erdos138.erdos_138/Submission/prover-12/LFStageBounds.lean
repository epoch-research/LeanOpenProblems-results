import Submission.LFParameters

/-! # Explicit finite catalog and probability budgets on the large-radix stages -/

namespace Erdos138.LF
open Filter Real
open scoped Topology

def stageWordCap (n:ℕ) := ((stageMod n)^2*(stageLen n+2)^24)^(stageHeight n)
def stageKeys (n:ℕ) := (stageMod n)^(stageHeight n)
noncomputable def stagePrimeCap (n:ℕ) := ⌈exp (2*(n:ℝ)^11)⌉₊
def stageNormCap (A n:ℕ) := stageHeight n * stageRadix A n^2 + 1

def stagePriBound (n:ℕ) := stageWordCap n * stageLen n
noncomputable def stageFBound (n:ℕ) := stageWordCap n * stageKeys n * stagePrimeCap n ^ 3
def stageGBound (A n:ℕ) := stageWordCap n * stageKeys n * stageNormCap A n ^ 3

lemma smallCat_stageLen : SmallCat 1 stageLen := by change SmallCat 1 (fun n:ℕ => n^16); simpa using smallCat_poly (by decide : 0<1) 1 16
lemma smallCat_stageHeight : SmallCat 1 stageHeight := by change SmallCat 1 (fun n:ℕ => n^3); simpa using smallCat_poly (by decide : 0<1) 1 3
lemma smallCat_stageKeys : SmallCat 4 stageKeys := (stageModSmall.expPow 3)
lemma smallCat_stageWord : SmallCat 4 stageWordCap :=
  ((stageModSmall.pow 2).mul ((smallCat_stageLen.add (by decide) (smallCat_const (by decide) 2)).pow 24)).expPow 3

lemma le_stagePrimeCap (r n : ℕ) (hr : (r : ℝ) ≤ exp (2*(n:ℝ)^11)) : r ≤ stagePrimeCap n := by
  exact Nat.cast_le.mp (hr.trans (Nat.le_ceil _) : (r:ℝ) ≤ (stagePrimeCap n:ℝ))

lemma smallCat_stagePrime : SmallCat 12 stagePrimeCap := by
  apply smallCat_of_exp_le (C:=3) (e:=11)
  filter_upwards [smallCat_const (by decide : 0<11) 2 1 one_pos] with n h2
  simp only [Nat.cast_ofNat,one_mul] at h2
  have he : (1:ℝ) ≤ exp (2*(n:ℝ)^11) := one_le_exp (by positivity)
  calc
    (stagePrimeCap n:ℝ) ≤ exp (2*(n:ℝ)^11)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
    _ ≤ 2*exp (2*(n:ℝ)^11) := by linarith
    _ ≤ exp ((n:ℝ)^11)*exp (2*(n:ℝ)^11) := by gcongr
    _ = _ := by rw [←exp_add]; ring_nf

lemma smallCat_stageNorm (A:ℕ) : SmallCat 14 (stageNormCap A) :=
  ((smallCat_stageHeight.weaken (by decide)).mul ((small_stageRadix A).pow 2)).add (by decide) (smallCat_const (by decide) 1)

lemma smallCat_stagePriBound : SmallCat 4 stagePriBound := smallCat_stageWord.mul (smallCat_stageLen.weaken (by decide))
lemma smallCat_stageFBound : SmallCat 12 stageFBound :=
  ((smallCat_stageWord.mul smallCat_stageKeys).weaken (by decide)).mul (smallCat_stagePrime.pow 3)
lemma smallCat_stageGBound (A:ℕ) : SmallCat 14 (stageGBound A) :=
  ((smallCat_stageWord.mul smallCat_stageKeys).weaken (by decide)).mul ((smallCat_stageNorm A).pow 3)

/-- Bounds have only natural-number catalog counts, for direct use with finite families
constructed after choosing the parameters for `n`. -/
structure StageBudgets (A n : ℕ) (σ δF δG : ℝ) : Prop where
  primary : ∀ I : ℕ, I ≤ stagePriBound n → 2*(I:ℝ)*exp (-(((1/2:ℝ)*stageThreshold n)/4)) < 1
  firstMask : ∀ H I : ℕ, H ≤ (stageRadix A n ^ stageHeight n)^2 → I ≤ stageFBound n →
    (H:ℝ)*exp ((stageLen n:ℝ)-(σ*(stageLen n)/16)*log (1/δF))+
      2*(I:ℝ)*exp (-(δF*((stageLen n:ℝ)/(20*stageThreshold n))/4)) < 1
  secondMask : ∀ H I : ℕ, H ≤ (stageRadix A n ^ stageHeight n)^2 → I ≤ stageGBound A n →
    (H:ℝ)*exp ((stageLen n:ℝ)-((δF/8)*σ*(stageLen n)/16)*log (1/δG))+
      2*(I:ℝ)*exp (-(δG*(σ*(stageLen n:ℝ)/(16*stageJ A n))/4)) < 1

set_option maxHeartbeats 2000000 in
lemma exists_stage_budgets (A:ℕ) {σ:ℝ} (hσ:0<σ) :
    ∃ δF δG : ℝ, 0<δF ∧ δF≤1/2 ∧ 0<δG ∧ δG≤1/2 ∧ ∀ᶠ n:ℕ in atTop, StageBudgets A n σ δF δG := by
  let D : ℝ := 4*A+6
  obtain ⟨δF,δG,f0,f1,g0,g1,hf,hg⟩ := exists_flip_densities (show 0 ≤ D by dsimp [D]; positivity) hσ
  let lF : ℝ := 1/20
  let lG : ℝ := σ/(16*(4*(A:ℝ)+7))
  have lFpos : 0<lF := by norm_num [lF]
  have lGpos : 0<lG := by dsimp [lG]; positivity
  refine ⟨δF,δG,f0,f1,g0,g1,?_⟩
  filter_upwards [eventual_primary_budget, smallCat_stagePriBound (1/16) (by norm_num),
      eventual_mask_budget (e:=12) (by decide) f0 lFpos hf, smallCat_stageFBound (δF*lF/8) (by positivity),
      eventual_mask_budget (e:=14) (by decide) g0 lGpos hg, smallCat_stageGBound A (δG*lG/8) (by positivity),
      stage_width_sq_upper A,eventually_gt_atTop 0] with n hp hpb hF hFb hG hGb hw hn
  constructor
  · intro I hI
    apply hp I
    exact (Nat.cast_le.mpr hI).trans (hpb.trans_eq (congrArg exp (by ring)))
  · intro H I hH hI
    have h := hF H I ((Nat.cast_le.mpr hH).trans hw) ((Nat.cast_le.mpr hI).trans hFb)
    rw [stage_f_length n hn, show σ*(stageLen n:ℝ)/16=(σ/16)*(stageLen n:ℝ) by ring]; exact h
  · intro H I hH hI
    have h := hG H I ((Nat.cast_le.mpr hH).trans hw) ((Nat.cast_le.mpr hI).trans hGb)
    rw [stage_g_length A n hn σ, show (δF/8)*σ*(stageLen n:ℝ)/16=((δF/8)*σ/16)*(stageLen n:ℝ) by ring]; exact h

end Erdos138.LF
