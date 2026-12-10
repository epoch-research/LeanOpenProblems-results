import Submission.VW.ScaleBase
import Submission.VW.ScaleDict
import Submission.VW.ScaleFlip
import Submission.VW.ScaleSat

/-! Supply of primes and numerical parameters on the cofinal schedule. -/
namespace VW
open Filter

/-- The scale tests hold eventually at each fixed exponential base. -/
theorem supply_setting (A : ℕ) (hA : 2 ≤ A) : ∃ m, 0 < m ∧ ∀ᶠ n : ℕ in atTop,
    ∃ p J, A^(16*len m n) ≤ p^(m^2) ∧ Setting m (len m n) n p (mult n) J := by
  obtain ⟨m,J,hm,hJ,hflip⟩ := exists_flip_scale A hA
  obtain ⟨C,hC⟩ := dict_supply A m hA hm
  refine ⟨m,hm,?_⟩
  filter_upwards [hC, hflip C, eventually_guardCost m C hm,
    eventually_scale_bounds A m hA hm, eventually_saturates m] with n hd hf hg hbase hsat
  have hlo : low A n ≠ 0 := pow_ne_zero _ (show A ≠ 0 by omega)
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ hlo
  obtain ⟨hk,hD,hr,hrk,hrare,hkp,hL,hLp,hcode⟩ := hbase p hl hu
  obtain ⟨hP,hT⟩ := hd p hu
  obtain ⟨hun,hfin⟩ := hf p hu _ hT
  refine ⟨p,J,?_,⟨hm,hk,hD,hr,hrk,hrare,hp,hkp,hL,hLp,hcode,hsat,hJ,
    hg _ hP _ hT,hun,hfin⟩⟩
  calc A^(16*len m n) = (low A n)^(m^2) := by
         rw [low, ← pow_mul]; congr 1; dsimp [len]; ring
       _ ≤ p^(m^2) := Nat.pow_le_pow_left hl.le _

end VW
