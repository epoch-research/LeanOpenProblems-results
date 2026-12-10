import Submission.Proof66.Work66.Grid
import Submission.Proof66.Work66.Window
import Submission.Proof66.Work66.SignsBudget
import Submission.Proof66.Work66.WindowCalibration
import Submission.Proof66.Work66.SignBounds

/-! A slowly growing infinite array of prime-character prescriptions, with uniform
anti-diagonal bias bounds for every subset of the current window. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Erdos66 Erdos66.Window Filter
open scoped Topology

namespace Grid
variable {cost : ℕ → ℕ} (G : Grid cost)

def bottom (i : ℕ) := i - G.k i
def tags (i : ℕ) := 2 ^ G.r i

theorem bottom_mono : Monotone G.bottom := by
  apply monotone_nat_of_le_succ
  intro n
  unfold bottom
  have hs := G.k_step n
  omega

theorem bottom_le (i : ℕ) : G.bottom i ≤ i := Nat.sub_le ..
theorem k_le_index (i : ℕ) : G.k i ≤ i := (G.k_le i).trans (G.r_le i)

theorem index_sub_bottom (i : ℕ) : i - G.bottom i = G.k i := by
  have := G.k_le_index i
  unfold bottom; omega

theorem tags_pos (i : ℕ) : 0 < G.tags i := by unfold tags; positivity

theorem tags_dvd {i j : ℕ} (h : i ≤ j) : G.tags i ∣ G.tags j :=
  pow_dvd_pow _ (G.r_mono h)

theorem tags_near {i j : ℕ} (hi : i ≤ j) (h : j ≤ i+20) :
    G.tags j ≤ 2 * G.tags i := by
  have hj : G.r j ≤ G.r i + 1 := G.coverWindow i i j (by omega) (by omega)
  unfold tags
  simpa only [pow_succ, Nat.mul_comm] using Nat.pow_le_pow_right (n:=2) (by decide) hj

theorem powerK_small : ∀ᶠ i in atTop, 2^(G.k i) ≤ G.r i := by
  filter_upwards [G.smallK] with i hi
  apply le_trans _ hi
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [Nat.zero_le (G.k i)]

/-- A pointwise upper bound on relative sign discrepancy in all pairs of nearby epochs. -/
noncomputable def signError (i : ℕ) : ℝ :=
    3 * ((2:ℝ)^(G.k i)*(2*signAllowance (G.r i)+1) / (G.tags i:ℝ))

theorem signError_tendsto : Tendsto G.signError atTop (𝓝 0) := by
  have h := (tendsto_window_error G.k G.r 1 G.r_tendsto G.powerK_small).const_mul (3:ℝ)
  change Tendsto (fun i ↦ _) atTop (𝓝 0)
  simpa [signError, signAllowance, tagCap, tags] using h

theorem signError_nonneg (i : ℕ) : 0 ≤ G.signError i := by
  dsimp [signError]
  have := signAllowance_nonneg (G.r i)
  positivity
end Grid

private theorem instantiateChooser (V I : Type*) [Fintype V] [Fintype I] : SignChooser V I :=
  fun s v a hsep _ _ hvar hQ hL hcount ↦
    Signing.exists_signing s v a (fun i _w hw h ↦ hsep i _ h _ hw rfl) hQ hL hvar hcount

private theorem pairCorr_Ico (X : ℕ → SignRow) (T : Finset ℕ) (H A B : ℕ) :
    pairCorr X T H A B = |∑ u ∈ Finset.Ico (H+1-B) (min (H+1) A),
       ∏ i ∈ T, (X i).1 u * (X i).1 (H-u)| := by
  have hs : (Finset.range A).filter (fun u ↦ u ≤ H ∧ H-u < B) = Finset.Ico (H+1-B) (min (H+1) A) := by
    ext u; simp; omega
  simp only [pairCorr, hs]

theorem exists_prescription {cost : ℕ → ℕ} (G : Grid cost) :
    ∃ X : ℕ → SignRow, ∀ i j : ℕ, i ≤ j → j ≤ i+20 →
      ∀ w : Finset ℕ, w ⊆ Finset.Ico (G.bottom i) i →
      ∀ t < G.tags i, ∀ η : ℕ → ℕ → ℝ, (∀ s ∈ w, ∀ H < G.tags i+G.tags j, |η s H| ≤ 1) →
        |(∑ p ∈ curvaturePairs (G.tags i) (G.tags j) t, ∏ s ∈ w,
          (1 + ((X s).1 p.1 * (X s).1 p.2) * η s (p.1+p.2))) - G.tags j| ≤
           G.signError i * G.tags j := by
  obtain ⟨X,hX⟩ := exists_sign_window (N:=fun i ↦ tagCap (G.r i))
    (J:=fun i ↦ 2^(G.r i+1)) G.bottom_mono (fun i ↦ tagCap_pos _) (by
      intro s m hm hms
      unfold tagCap
      apply Nat.pow_le_pow_right (by decide)
      have h := G.coverInterval s m (Finset.mem_Icc.mpr ⟨hm,hms⟩)
      omega) (fun i ↦ signAllowance_nonneg (G.r i)) (signAllowance_mono.comp G.r_mono)
    (fun _ ↦ instantiateChooser _ _) (by
      intro s
      simpa only [G.index_sub_bottom] using sign_window_count (G.k_le s))
  refine ⟨X, fun i j hij hji w hw t ht η hη ↦ ?_⟩
  have hJ := G.tags_near hij hji
  have hI : G.tags i ≤ G.tags j := (Nat.le_of_dvd (G.tags_pos _) (G.tags_dvd hij))
  have htag : (2:ℕ)^(G.r i+1)=2*G.tags i := by simp [Grid.tags,pow_succ,Nat.mul_comm]
  have h := signProductCyclic_bound w (G.tags i) (G.tags j) t (G.tags_pos i) ht (G.tags_dvd hij)
    (fun s u ↦ (X s).1 u) η _ (by have := signAllowance_nonneg (G.r i); positivity : 0 ≤ 2*signAllowance (G.r i)+1) hη (by
      intro H hH K hKw hK
      rw [←pairCorr_Ico]
      apply hX i K hK (hKw.trans (hw.trans Finset.Ico_subset_Icc_self)) H (G.tags i) (G.tags j)
      · rw [htag]; omega
      · rw [htag]; omega
      · rw [htag]; omega)
  apply h.trans
  have hc : w.card ≤ G.k i := by
    apply (Finset.card_le_card hw).trans
    simp only [Nat.card_Ico,G.index_sub_bottom, le_refl]
  have hratio : G.tags j / G.tags i + 1 ≤ 3 := by
    have ht0 := G.tags_pos i
    apply (by omega : G.tags j / G.tags i ≤ 2 → G.tags j / G.tags i+1 ≤ 3)
    apply Nat.div_le_of_le_mul
    simpa only [Nat.mul_comm] using hJ
  have hpb : (0:ℝ) ≤ 2*signAllowance (G.r i)+1 := by
    have := signAllowance_nonneg (G.r i); positivity
  have hcast : (G.tags i:ℝ) ≤ G.tags j := by exact_mod_cast hI
  have hden : (0:ℝ) < G.tags i := by exact_mod_cast G.tags_pos i
  calc
    _ ≤ (3:ℝ)*((2:ℝ)^G.k i*(2*signAllowance (G.r i)+1)) := by
      gcongr <;> first | exact_mod_cast hratio | norm_num
    _ = G.signError i * G.tags i := by unfold Grid.signError; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (G.signError_nonneg i)

end E66
