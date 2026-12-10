import Submission.BookCenters
import Submission.BookScalar

/-!
# Direct scalar-to-centers corollary

Retaining separately the cost error `3e` and the bad-flag error of order
`e/a²` gives a loss of order `e/(a²b)`, with no extraneous inverse power of
`a` coming from flag errors. This file is optional: the normalized-error
interface `exists_niceCenters` does not depend on `BookScalar`.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab
open CenterProof
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Supply the scalar estimates automatically, at their native scales. -/
theorem exists_niceCenters_scalar {t L : ℕ} {d D e a b : ℝ} (I : Input G L d D e)
    (hbook : Book713.IsBookFree G t)
    (hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (he : 0 < e) (he100 : e ≤ 1/100) (hd : 1 ≤ d)
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ T : Finset V, NiceCenters G L d D a b (161000*e/(a^2*b)) T := by
  obtain ⟨_, hcost, hdegloss, hflagloss⟩ := scalar_stability G I he he100
    (a := a/4) (by linarith only [ha]) (by linarith only [ha1])
  let k := e/a^2
  have hcnst : 400*e/(a/4)^2 = 6400*k := by dsimp only [k]; ring
  rw [hcnst] at hdegloss hflagloss
  rw [show 2*(a/4) = a/2 by ring] at hflagloss
  have hraw := regular_nPairs_budget G I hbook hparam ha ha1 hcost
  have hscale : (nR V)^2 ≤ nR V*D^2 := by
    rw [I.eqD]; nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (nR V))]
  have hek : e ≤ k := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le zero_le_one).mpr ha1) he.le])
  have h1 := mul_le_mul hek hscale (sq_nonneg _) (he.le.trans hek)
  have h2 := mul_le_mul_of_nonneg_left hflagloss (show 0 ≤ 2*D by linarith only [I.Dpos])
  have hka : e/a ≤ k := (div_le_div_iff₀ ha (sq_pos_of_pos ha)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha1 ha.le) he.le])
  have hre : (10*d/a)*((e+3*e)*(nR V)^2) = 40*(e/a)*nR V*D^2 := by rw [I.eqD]; ring
  have h3 : (10*d/a)*((e+3*e)*(nR V)^2) ≤ 40*k*nR V*D^2 := by
    rw [hre]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hka (by norm_num)) I.Npos.le) (sq_nonneg D)
  have hp : (∑ y ∈ regular G D a, nPairs G L d a y) ≤ 12841*k*nR V*D^2 := by
    nlinarith only [hraw, h1, h2, h3]
  obtain ⟨T, hT⟩ := exists_niceCenters_of_pairBudget G I.Dpos ha ha1 hb hdegloss hp
  have hk := he.le.trans hek
  have hkb : k ≤ k/b := (le_div_iff₀ hb).mpr (by simpa using mul_le_mul_of_nonneg_left hb1 hk)
  refine ⟨T, hT.mono_mass ?_⟩
  calc
    _ ≤ 6400*(k/b)+12*(12841*k)/b := add_le_add (mul_le_mul_of_nonneg_left hkb (by norm_num)) le_rfl
    _ = 160492*(k/b) := by ring
    _ ≤ 161000*(k/b) := mul_le_mul_of_nonneg_right (by norm_num) (hk.trans hkb)
    _ = _ := by dsimp only [k]; field_simp

end MarkStab
