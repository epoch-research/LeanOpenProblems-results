import Submission.E66NativeCells

/-! Numerical envelopes for the actual f90 tape and smoothing charges. All
three dyadic errors are read from the native clock at the first near site. -/
set_option autoImplicit false
noncomputable section
namespace E66NativeMean
open E66Layout E66Cohort E66Time E66MacroMean Finset Filter Topology
abbrev DefaultFactory := Factory ({} : Requests)
variable (F : DefaultFactory)

def firstRound (k : ℕ) := F.schedule.roundOf (F.time.era (nearStart k))
def prec (k : ℕ) := F.tag (firstRound F k)
def gain (k : ℕ) := (prec F k-32)/64
def repeatFloor (k : ℕ) : ℝ := 2^(prec F k)
def relTol (k : ℕ) : ℝ := 32/2^(gain F k)
def smoothTol (k : ℕ) : ℝ := 4/2^(gain F k)
def meanTol (k : ℕ) : ℝ := 2*(relTol F k + (1+relTol F k)*smoothTol F k)

theorem firstRound_atTop : Tendsto (firstRound F) atTop atTop := F.round_sites.comp nearStart_tendsto
theorem prec_atTop : Tendsto (prec F) atTop atTop := F.tag.grows.comp (firstRound_atTop F)
theorem gain_atTop : Tendsto (gain F) atTop atTop := (Nat.tendsto_div_const_atTop (by decide : 64 ≠ 0)).comp
  ((tendsto_sub_atTop_nat 32).comp (prec_atTop F))
theorem repeatFloor_atTop : Tendsto (repeatFloor F) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (prec_atTop F)
theorem relTol_zero : Tendsto (relTol F) atTop (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (gain_atTop F)).const_div_atTop 32
theorem smoothTol_zero : Tendsto (smoothTol F) atTop (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (gain_atTop F)).const_div_atTop 4
theorem meanTol_zero : Tendsto (meanTol F) atTop (𝓝 0) := by
  unfold meanTol
  simpa only [mul_zero,add_zero] using (((relTol_zero F).add
    ((tendsto_const_nhds.add (relTol_zero F)).mul (smoothTol_zero F))).const_mul 2)
theorem meanTol_nonneg (k : ℕ) : 0 ≤ meanTol F k := by unfold meanTol relTol smoothTol; positivity

/-- The row count leaves slack in the tape radius, not just enough coordinates
for the lookup. Arithmetic here is on the actual varying dimension. -/
theorem piece_margin {d n g M : ℕ} (hs : d+g ≤ n/32) (hM : 2^(32+n) ≤ M) :
    4*pieceCharge d n ≤ (32/(2:ℝ)^g)*M := by
  have hd : (2:ℝ)^d * 2^g ≤ 2^(n/32) := by rw [← pow_add]; gcongr; norm_num
  have hM' : (2:ℝ)^(32+n) ≤ M := by exact_mod_cast hM
  have hn : (2:ℝ)^(n/32) ≤ 2^(32+n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : (1:ℝ) ≤ 2^(32+n)/2^(n/32) := (one_le_div (by positivity)).mpr hn
  unfold pieceCharge
  calc
    _ ≤ (4:ℝ) * (2^d * (8 * (2^(32+n)/2^(n/32)))) := by gcongr; linarith
    _ = (32:ℝ) / 2^g * ((2^d*2^g/2^(n/32)) * 2^(32+n)) := by field_simp; ring
    _ ≤ 32 / 2^g * (1 * (M:ℝ)) := by gcongr; exact (div_le_one (by positivity)).mpr hd
    _ = _ := by rw [one_mul]

/-- Pays the f90 chart count as well as the per-chart smoothing. -/
theorem smooth_margin {L : Layout} (A : Frame L) {s g : ℕ} (hd : 5*L.slots.card+g ≤ s)
    (hw : A.Widths ((2:ℝ)^s)) (hpad : (A.M:ℝ)/A.h A.low ≤ 1/(2:ℝ)^s) :
    (2:ℝ)^(2*L.slots.card+2)*2^L.slots.card * A.smoothRate (2^s) ≤ 4/2^g := by
  let j := L.slots.card
  have hpow : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have hsum : (∑ i : Frame.S L, ((A.h i*A.p i : ℕ):ℝ)/i.val.radix) ≤ (j:ℝ)/2^s := calc
    _ ≤ ∑ _ : Frame.S L, 1/(2:ℝ)^s := by
      apply sum_le_sum; intro i _; apply (div_le_div_iff₀ (by exact_mod_cast i.val.radix_pos) (by positivity)).mpr
      simpa only [one_mul,mul_comm _ ((2:ℝ)^s)] using hw i
    _ = _ := by simp [div_eq_mul_inv,j,Frame.S]
  have hj : (j:ℝ)+1 ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_two_pow_self (n:=j)
  have hsum' : (∑ i : Frame.S L, ((A.h i*A.p i : ℕ):ℝ)/i.val.radix) + (A.M:ℝ)/A.h A.low ≤ (2:ℝ)^j/2^s := by
    calc
      _ ≤ (j:ℝ)/2^s+1/2^s := add_le_add hsum hpad
      _ ≤ _ := by rw [← add_div]; gcongr
  have he : (2:ℝ)^(5*j)*2^g ≤ 2^s := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hd
  have ht : 1+1/(2:ℝ)^s ≤ 2 := by linarith [one_div_le_one_div_of_le zero_lt_one hpow]
  unfold Frame.smoothRate
  calc
    _ ≤ 2^(2*j+2)*2^j * (2^j/2^s * (2:ℝ)^j) := by gcongr
    _ = 4 * (2:ℝ)^(5*j)/2^s := by rw [show 5*j = 2*j+j+j+j by omega]; simp only [pow_add]; ring
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [he])
end E66NativeMean
