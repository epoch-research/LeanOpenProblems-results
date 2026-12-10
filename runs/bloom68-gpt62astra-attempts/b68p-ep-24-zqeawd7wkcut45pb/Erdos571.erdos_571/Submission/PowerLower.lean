import Submission.PowerLowerGraph

/-! # Lower bound for clean rooted powers at prime powers

`E571.Root.powerLower` needs neither balance nor connectedness. The host uses one
integer coefficient array for all sufficiently large primes and all power sizes.
The algebraic certificate bounds clean packings, not the total number of extensions.
-/

namespace E571
noncomputable section
open SimpleGraph CleanPowerLowerCore PowerLower

/-- For `a` nonroots and `b` edges with `0 < a ≤ b`, all sufficiently large clean
powers have extremal number at least `p^(2*b-a)` on `2*p^b` vertices, uniformly
for sufficiently large primes `p`. -/
theorem Root.powerLower {R U E : Type} [Fintype R] [Fintype U] [Fintype E]
    (P : Root R U E) (ha : 0 < Fintype.card U) (hab : Fintype.card U ≤ Fintype.card E) :
    ∃ h₀ N : ℕ, ∀ h ≥ h₀, ∀ p > N, Nat.Prime p →
      p ^ (2 * Fintype.card E - Fintype.card U) ≤
        SimpleGraph.extremalNumber (2 * p ^ Fintype.card E) (P.power h).graph := by
  classical
  let a := Fintype.card U
  let b := Fintype.card E
  let B := Fin (b-a)
  let t := Fintype.card R * b + 2
  let m := Fintype.card (Fin t × E)
  let d := Fintype.card ((B ⊕ U) ⊕ B)
  let n := m * (m*d) + 1
  let S := (R ⊕ Fin t × U) × (B ⊕ U)
  let slots : Fin m ≃ Fin t × E := (Fintype.equivFin _).symm
  let order : Fin d ≃ (B ⊕ U) ⊕ B := (Fintype.equivFin _).symm
  have hB : Fintype.card B = b - a := Fintype.card_fin _
  have hJ : Fintype.card (B ⊕ U) = b := by
    rw [Fintype.card_sum, hB]; exact Nat.sub_add_cancel hab
  have hm : m = t*b := by simp [m,b]
  -- The `card U * m` private-coordinate parameters are cancelled by recovering
  -- the omitted coefficient block. There is just one inverse-determinant input.
  have hs : Fintype.card S + 1 < Fintype.card U * m + t := by
    rw [show Fintype.card S = (Fintype.card R + t * Fintype.card U) * b by
      simp only [S, Fintype.card_prod, hJ, Fintype.card_sum, Fintype.card_fin], hm]
    calc
      _ = Fintype.card U * (t*b) + (Fintype.card R * b + 1) := by ring
      _ < _ := Nat.add_lt_add_left (by dsimp only [t]; omega) _
  obtain ⟨c,N,D,hgood⟩ := goodCoefficients U S n m d t (Nat.lt_succ_self _) hs
  refine ⟨2 * D ^ b + 1, N, ?_⟩
  intro h hh p hp hprime
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨Q,hQ,hdeg,hcert⟩ := hgood p hp
  let cp (k : Coeff U n m) : ZMod p := (c k : ZMod p)
  let G := host (sampleFun order cp)
  obtain ⟨star⟩ := Fintype.card_pos_iff.mp ha
  have hfree : (P.power h).graph.Free G := by
    rintro ⟨f⟩
    have hpack := powerPacking P star slots order cp Q hQ hcert f
    rw [hJ] at hpack
    exact (Nat.not_succ_le_self _) (hh.trans (hpack.trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg b))))
  obtain ⟨hv,he⟩ := host_counts order cp
  have hd : Fintype.card (B ⊕ U) + Fintype.card B = 2*b-a := by
    rw [hJ,hB]; change a ≤ b at hab; omega
  rw [hJ] at hv
  rw [hd] at he
  change p ^ (2*b-a) ≤ extremalNumber (2*p^b) (P.power h).graph
  rw [← he, ← hv]
  exact card_edgeFinset_le_extremalNumber hfree

end
end E571

