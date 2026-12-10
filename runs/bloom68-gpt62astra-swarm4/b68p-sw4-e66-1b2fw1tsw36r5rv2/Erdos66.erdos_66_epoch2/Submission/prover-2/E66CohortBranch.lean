import Submission.E66CohortPalette
import Submission.PrimeBranchBad

/-! Construct the finite palette from the real signed prime-grid theorem. Use
its root-retaining version, with the exponent conversion from `_exp`, so that
the *same* roots, coloring, and ratio-separation law are stored together. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open Filter

theorem branchAPI : BranchAPI := by
  classical
  intro m a ℓ σ hℓ hv hex hσ e
  let b := (2*e).sqrt+1
  obtain ⟨L,hL⟩ := PrimeColor.exists_prime_branch_separator a σ hσ
    (PrimeRadicals.privatePrimes_signed_nat a ℓ σ hℓ hv hex hσ) b (Nat.succ_pos _)
  refine ⟨L+1,?_⟩
  filter_upwards [hL] with p h
  intro inst hp hs
  obtain ⟨k,col,r,hsz,hr,hsep,hbad⟩ := h hp hs
  refine ⟨⟨k,col,r,hr,?_,fun side u X Y => ?_,hsep⟩⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    calc
      (k^e)^2 = k^(2*e) := by rw [← pow_mul,Nat.mul_comm e 2]
      _ ≤ k^(b*b) := Nat.pow_le_pow_right (col 0).pos (Nat.lt_succ_sqrt (2*e)).le
      _ ≤ L*p^2 := hsz
      _ ≤ ((L+1)*p)^2 := by rw [mul_pow]; gcongr; nlinarith
  · cases side
    · simpa only [Collision,PrimeColor.pairsOnSum,PrimeColor.BadLeft,Bool.false_eq_true,if_false] using (hbad u X Y).1
    · simpa only [Collision,PrimeColor.pairsOnSum,PrimeColor.BadRight,if_true] using (hbad u X Y).2

theorem Palette.separates {m e L p : ℕ} [Fact p.Prime] {a : Fin m → ℕ} {σ : Fin m → ℤ}
    (P : Palette a σ e L p) : PrimeColor.SeparatesRatios ((2*e).sqrt+1) P.col P.root := P.ratios

end E66Cohort
