import Submission.CubeGrouping

/-!
# A numerical sufficient condition for the cube Ramsey problem
-/

namespace Erdos181
open Finset Function Law SimpleGraph

noncomputable section
variable {n d B t M : ℕ}

private lemma favored_laws (R : Fin (2*M) → Fin (2*M) → Prop) (h : Favored R) (hM : 0 < M) :
    ∃ μ ν : Law (Fin (2*M)), (∀ x, μ.mass x ≤ (M:ℝ)⁻¹) ∧ (∀ y, ν.mass y ≤ (M:ℝ)⁻¹) ∧
       (1/2:ℝ) ≤ ν.E (fun y ↦ μ.P (fun x ↦ R x y)) := by
  classical
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < 2*M := by omega
  have : Nonempty (Fin (2*M)) := ⟨⟨0,hpos⟩⟩
  let s : Finset (Fin (2*M)) := {x | M ≤ #{y | R x y}}
  have hs : M ≤ #s := h
  let μ := onSet s (card_pos.mp (hM.trans_le hs))
  let ν := uniform (Fin (2*M))
  refine ⟨μ,ν,?_,?_,?_⟩
  · intro x
    rw [show μ = onSet s _ from rfl, onSet_mass]
    split
    · exact inv_anti₀ hM' (by exact_mod_cast hs)
    · positivity
  · intro y
    dsimp only [ν]
    rw [uniform_mass, Fintype.card_fin]
    exact inv_anti₀ hM' (by exact_mod_cast (by omega : M ≤ 2*M))
  · unfold P
    rw [commute ν μ (fun y x ↦ ind (R x y))]
    conv_lhs => rw [← E_const μ (1/2)]
    apply E_le_on
    intro x hx
    have he : x ∈ s := by
      by_contra hn
      simp only [μ, onSet_mass, if_neg hn] at hx
      exact lt_irrefl _ hx
    have hx' := (mem_filter.mp he).2
    change (1:ℝ)/2 ≤ (uniform _).P (fun y ↦ R x y)
    rw [uniform_P, Fintype.card_fin]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    have hc : (M : ℝ) ≤ #{y | R x y} := by exact_mod_cast hx'
    linarith

/-- The neighbourhood bound used by the grouped trial. -/
def overlapLimit (n B : ℕ) := 2 * (n+1)^4 * (B+1)

/-- Combine the tilted column distribution with the local-lemma embedding. -/
theorem ramsey_criterion (l : Labels n d B) (hd : 0 < d) (hd' : d ≤ n) (hM : 0 < M)
    {α θ ε s h : ℝ}
    (hα : 0 < α) (ha : α ≤ 1) (hθ : 0 < θ) (hε : 0 < ε) (hs : 0 < s) (hh : 0 < h)
    (htot : α^t ≤ ε / 4 * (((1:ℝ) / 2) ^ t) ^ d)
    (hdel : d * θ^t * 2 ≤ ε / 4 * ((1:ℝ) / 2)^t)
    (hsize : s ^ d ≤ (((1:ℝ) / 2) ^ t) ^ d / 4)
    (hnum : let D : ℝ := overlapLimit n B
            let p := (M : ℝ)⁻¹ / s
            let r := (M : ℝ)⁻¹ / α
            16 * D * (n * ε + p * (θ⁻¹)^n / h + D * (r+h) + 2^n * (r+p)) ≤ 1) :
    diagonalGraphRamsey (hypercube n) ≤ 4 * M := by
  classical
  have : Nonempty (Fin (2*M)) := ⟨⟨0,by omega⟩⟩
  refine ramsey_of_bipartite fun R hR ↦ ?_
  obtain ⟨μ,ν,hμ,hν,hdens⟩ := favored_laws R hR hM
  obtain ⟨π,hπ,hg⟩ := good_prior μ ν R t d (1/2) α θ ε s hd (by norm_num)
    hα.le hθ.le hε hs.le hdens htot hdel hsize
  have hc (y) : π.mass y ≤ (M:ℝ)⁻¹ / s := by
    rw [le_div_iff₀ hs, mul_comm]
    exact (hπ y).trans (hν y)
  exact (l.padded hd').embed μ R π _ (l.overlap_bound hd') hα ha hθ hh
    (by positivity) (by positivity) hε.le hμ hc hg (by rw [card_vertex]; simp only [Nat.cast_pow, Nat.cast_ofNat]; exact hnum)

end
end Erdos181
