import Submission.BookCentersPairs

/-!
# Extraction of nice centers for a near-sharp square-book input

Cut first on relative degree and then on the failure fraction of ordered
neighbor pairs. The mass lost by both cuts includes the normalized degree
mass as well as the number of discarded centers.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab
open CenterProof

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The bad portion of the Markov cut at regular centers can be charged to
pair counts with the *same* normalization `b*D²` at every such center. -/
private theorem regular_markov {L : ℕ} {d D a b : ℝ} (hD : 0 < D) (ha1 : a ≤ 1) (hb : 0 < b)
    (B : Finset V) (hB : B ⊆ regular G D a)
    (hbad : ∀ y ∈ B, b*(degR G y)^2 ≤ nPairs G L d a y) :
    (b*D^2)*mass G D B ≤ 12*(∑ y ∈ regular G D a, nPairs G L d a y) := by
  calc
    _ = ∑ y ∈ B, (b*D^2)*(1+degR G y/D) := by simp only [mass, mul_sum]
    _ ≤ ∑ y ∈ B, 12*nPairs G L d a y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hlo, hhi⟩ := regular_bounds G hD ha1 (hB hy)
      have hw : 1+degR G y/D ≤ 3 := by linarith only [(div_le_iff₀ hD).mpr hhi]
      have hs : (D/2)^2 ≤ (degR G y)^2 :=
        (sq_le_sq₀ (half_pos hD).le (Nat.cast_nonneg _)).mpr hlo
      nlinarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hb.le (sq_nonneg D)),
        mul_le_mul_of_nonneg_left hs hb.le, hbad y hy]
    _ = 12*(∑ y ∈ B, nPairs G L d a y) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hB fun _ _ _ ↦ Nat.cast_nonneg _) (by norm_num)

/-- Increase just the allowed exceptional mass, without changing the centers. -/
theorem NiceCenters.mono_mass {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}
    {d D a b c c' : ℝ} {T : Finset V} (h : NiceCenters G L d D a b c T) (hc : c ≤ c') :
    NiceCenters G L d D a b c' T :=
  ⟨h.massBad.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)), h.regD, h.almost⟩

/-- Weighted Markov extraction from a pair budget `z*N*D²` and a degree
exception budget `δ*N`. This form permits different normalizations on the two losses. -/
theorem exists_niceCenters_of_pairBudget {L : ℕ} {d D a b z δ : ℝ} (hD : 0 < D)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hdegloss : degloss G D (a/4) ≤ δ*nR V)
    (hR : (∑ y ∈ regular G D a, nPairs G L d a y) ≤ z*nR V*D^2) :
    ∃ T : Finset V, NiceCenters G L d D a b (δ+12*z/b) T := by
  classical
  let R := regular G D a
  let P (y : V) := nPairs G L d a y ≤ b*(degR G y)^2
  let T := R.filter P
  let B := R.filter fun y ↦ ¬ P y
  have hB : B ⊆ R := filter_subset ..
  have hset : Tᶜ = Rᶜ ∪ B := by ext y; by_cases h : y ∈ R <;> simp [T, B, h]
  have hdisj : Disjoint Rᶜ B := disjoint_left.mpr fun _ hy hby ↦ (mem_compl.mp hy) (hB hby)
  have hdeg : mass G D Rᶜ = degloss G D (a/4) := by
    unfold degloss
    apply congrArg (mass G D)
    ext y; simp [R, regular]
  have hmass : mass G D Tᶜ = degloss G D (a/4) + mass G D B := calc
    _ = mass G D Rᶜ + mass G D B := by simp only [hset, mass, sum_union hdisj]
    _ = _ := by rw [hdeg]
  have hM := regular_markov G hD ha1 hb B hB (fun y hy ↦ (lt_of_not_ge (mem_filter.mp hy).2).le)
  have hMB := hM.trans (mul_le_mul_of_nonneg_left hR (by norm_num))
  have hnorm : b*mass G D B ≤ 12*z*nR V :=
    le_of_mul_le_mul_right (by nlinarith only [hMB]) (sq_pos_of_pos hD)
  have hBsum : mass G D B ≤ (12*z/b)*nR V := calc
    _ ≤ (12*z*nR V)/b := (le_div_iff₀ hb).mpr (by rwa [mul_comm])
    _ = _ := by ring
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [hmass, add_mul]
    exact add_le_add hdegloss hBsum
  · intro y hy
    have hreg : y ∈ regular G D a := (mem_filter.mp hy).1
    exact (mem_filter.mp hreg).2.trans (by linarith only [ha])
  · intro y hy
    exact (mem_filter.mp hy).2

/-- **Finite energy-to-centers extraction.** Both error parameters enter
linearly, with no factor depending on the capacity scale. `hbook` alone
supplies the local page covers; the other graph information used here is
already in `Input` and the three scalar estimates. -/
theorem exists_niceCenters {t L : ℕ} {d D e ε a b : ℝ} (I : Input G L d D e)
    (hbook : Book713.IsBookFree G t)
    (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (hd : 1 ≤ d) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hcostlow : (1-ε)*(nR V)^2 ≤ W G L)
    (hdegloss : degloss G D (a/4) ≤ ε*nR V)
    (hflagloss : flagloss G L d (a/2) ≤ ε*nR V*D) :
    ∃ T : Finset V, NiceCenters G L d D a b (200*(e+ε)/(a*b)) T := by
  have hp := regular_nPairs_le G I hbook hparam hd ha ha1 hcostlow hflagloss
  obtain ⟨T, hT⟩ := exists_niceCenters_of_pairBudget G I.Dpos ha ha1 hb hdegloss hp
  obtain ⟨he, hε⟩ := errors_nonneg G I hparam hflagloss
  have hab : a*b ≤ 1 := by simpa using mul_le_mul ha1 hb1 hb.le zero_le_one
  let q := (e+ε)/(a*b)
  have hε' : ε ≤ q := (le_div_iff₀ (mul_pos ha hb)).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hab hε, he])
  refine ⟨T, hT.mono_mass ?_⟩
  calc
    _ ≤ q + 12*(13*((e+ε)/a))/b := add_le_add hε' le_rfl
    _ = 157*q := by dsimp only [q]; field_simp; ring
    _ ≤ 200*q := mul_le_mul_of_nonneg_right (by norm_num) (hε.trans hε')
    _ = _ := by dsimp only [q]; ring

end MarkStab
