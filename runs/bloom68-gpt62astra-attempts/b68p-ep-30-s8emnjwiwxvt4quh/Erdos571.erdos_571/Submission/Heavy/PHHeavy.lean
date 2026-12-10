import Submission.Heavy.PHCompile
import Submission.Heavy.PHSupply

namespace PP
open Finset PH
noncomputable section
open Classical

private theorem heavyMid {n d K B Q : ℕ} (G : SimpleGraph (Fin n)) (hK : 0 < K) (hB : 0 < B)
    (h : n*d^2 < Q * (badTwo G B).card) : ∃ z, 2*B*(K*d)^2 < 2*Q*K^2 * mass G B (G.neighborFinset z) univ := by
  by_contra! fail
  have hs : 2*Q*K^2 * (∑ z, mass G B (G.neighborFinset z) univ) ≤ n*(2*B*(K*d)^2) := by
    rw [mul_sum]; simpa using sum_le_sum (s := univ) (fun z _ => fail z)
  have h₁ := Nat.mul_le_mul_left (2*Q*K^2) (mass_bad G B)
  have h₂ := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*K^2*B by positivity)
  nlinarith only [hs,h₁,h₂]

-- The fixed API specifies a nonempty hub interval. The compiler even covers an empty one.
set_option linter.unusedVariables false in
/-- Many ordered heavy two-paths force disjoint copies off the common roots.
    The orientation is not prescribed; in fact the heavy argument does not
    require the colouring once a dense midpoint neighbourhood is located. -/
theorem heavy (T : Page) (h : T.lo<T.hi) (hk : 2 ≤ T.k) : HeavyBound T := by
  intro t ht K hK ε hε
  obtain ⟨l,_,hprog⟩ := program T hk
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/ε)
  have hq : 1 < (Q : ℝ)*ε := (div_lt_iff₀ hε).mp hQ
  have hQ' : 0 < Q := by by_contra! hz; norm_num [show Q=0 by omega] at hq
  let H := 2*Q*K^2
  have hH : 0 < H := by dsimp [H]; positivity
  let N := need (8*H) l t + 1
  let B := (8*H)^2 * (N+1) + 1
  have hb : 8*H*N ≤ B := by
    have h1 := Nat.mul_le_mul_right (8*H*N) (show 1 ≤ 8*H by omega)
    dsimp [B]; nlinarith only [h1]
  have hb' : 4*H*N*(8*H) < B := by dsimp [B]; nlinarith
  refine ⟨B,8*H*(N+1),?_⟩
  intro n d hd G _col _proper hdeg hbad
  have hsmall : n*d^2 < Q * (badTwo G B).card := by
    have h₁ := mul_le_mul_of_nonneg_right hq.le (show 0 ≤ (n:ℝ)*(d:ℝ)^2 by positivity)
    have h₂ := mul_lt_mul_of_pos_left hbad (show (0:ℝ) < Q by exact_mod_cast hQ')
    exact_mod_cast (show (n:ℝ)*(d:ℝ)^2 < (Q:ℝ)*(badTwo G B).card by nlinarith only [h₁,h₂])
  obtain ⟨z,hz⟩ := heavyMid G hK (show 0 < B by dsimp [B]; omega) hsmall
  obtain ⟨C⟩ := coreOf G (H := H) (N := N) hH (by have := Nat.mul_le_mul_right N (show H ≤ 8*H by omega); omega) hdeg z hz
  have hD : 8*H*(N+1) ≤ K*d := hd.trans (by simpa using Nat.mul_le_mul_right d hK)
  obtain ⟨A⟩ := arenaOf C hH hdeg (by nlinarith only [hD,hH]) (by nlinarith only [hD]) hb hb'
  exact hprog A (by omega) ht (by dsimp [N]; omega)

end
end PP
