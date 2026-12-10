import Submission.LatinStability713Correction
import Submission.LatinStability713Array

/-! # Concentration: extracting the uniform hypotheses of correction -/
noncomputable section
namespace LatinStability713
open Equiv
variable {U : Type*} [Fintype U] {ε ρ : ℝ}

namespace AveragedRows
variable (T : AveragedRows U ε)

/-- A weighted sum permits a single Markov cut. The cost `ε ≤ ρ² / 10⁶` is
more than sufficient; no attempt is made to optimize the constants. -/
def concentrate (hr₀ : 0 < ρ) (hr : ρ ≤ 1/100) (he : ε ≤ ρ^2 / 1000000) : GoodRows U ρ := by
  let penalty (a : U) := 100*T.miss a + 100*sqErr (T.row a) + 1000*avg (prodErr T.row a)
  have hs (a : U) : 0 ≤ sqErr (T.row a) := hd_nonneg _ _
  have hp (a : U) : 0 ≤ avg (prodErr T.row a) := avg_nonneg fun _ ↦ hd_nonneg _ _
  have hnn (a : U) : 0 ≤ penalty a := by dsimp [penalty]; positivity [T.miss_nonneg a, hs a, hp a]
  let I (a : U) := penalty a ≤ ρ/4
  have ht : avg penalty ≤ 13200*ε := by
    simp only [penalty, avg_add, avg_cmul]; linarith only [T.few_missing, T.almost_square, T.almost_product]
  have bad : prob (fun a ↦ ¬I a) ≤ ρ/4 := by
    have h₁ := markov penalty hnn (ρ/4)
    have h₂ : prob (fun a ↦ ¬I a) = prob (fun a ↦ ρ/4 < penalty a) := prob_congr fun _ ↦ not_le
    rw [h₂]; apply le_of_mul_le_mul_left (a := ρ/4) _ (by positivity)
    apply h₁.trans; nlinarith only [ht, he, sq_nonneg ρ]
  have components (a : U) (ha : I a) : T.miss a ≤ 1/100 ∧ sqErr (T.row a) ≤ 1/100 ∧
      1000*avg (prodErr T.row a) ≤ ρ/4 := by
    change 100*T.miss a + 100*sqErr (T.row a) + 1000*avg (prodErr T.row a) ≤ ρ/4 at ha
    exact ⟨by linarith only [ha, hs a, hp a, hr], by linarith only [ha,T.miss_nonneg a,hp a,hr],
      by linarith only [ha, T.miss_nonneg a, hs a]⟩
  refine ⟨T.row, I, by linarith only [bad, hr₀], ?_, fun a ha ↦ (components a ha).2.1, ?_⟩
  · intro a b ha hb hab
    linarith only [(components a ha).1, (components b hb).1, T.separation a b hab]
  · intro a ha
    let B (b : U) := ¬ I b
    let X (b : U) := 1/1000 < prodErr T.row a b
    have hm := markov (prodErr T.row a) (fun _ ↦ hd_nonneg _ _) (1/1000)
    have hx : prob X ≤ ρ/4 := by change prob (fun _ ↦ _) ≤ _; linarith only [hm,(components a ha).2.2]
    have hb : prob (fun b ↦ B (T.row a b)) = prob B := prob_equiv (T.row a) B
    have hu := prob_or B (fun b ↦ B (T.row a b) ∨ X b)
    have hv := prob_or (fun b ↦ B (T.row a b)) X
    apply (prob_mono (q := fun b ↦ B b ∨ B (T.row a b) ∨ X b) ?_).trans
    · change prob B ≤ ρ/4 at bad; linarith only [hu,hv,hb,hx,bad,hr₀]
    · intro b; simp only [B, X, Moves, prodErr, not_and_or, not_le]; exact id

end AveragedRows
end LatinStability713
#print axioms LatinStability713.AveragedRows.concentrate
