import Submission.R970.BoxPass12
import Submission.R970.ForcedPattern12

/-! Interface to the ordinary p12 pair tests, before any marking or steering. -/
namespace MarkedBox12
open PhysicalRosser Forced12 LowerFlow12
noncomputable section

theorem asc_of_physical {Y t : ℝ} {w : List Pair} (hw : Physical Y t w) : Asc Y (Pairs.primes w) := by
  induction w generalizing Y t with
  | nil => simp [Asc,Pairs.primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨hp,hw⟩ := hw
    have hcut := (Flow6.mem_band.mp (Flow6.mem_choices.mp hp).2).2.2
    have htail := ih hw
    intro i hi ho
    cases i with
    | zero => simp at ho
    | succ i => cases i with
      | zero => change 2*b q ≤ Y+ell [p]; simp only [ell_cons,ell_nil,add_zero]; change b q ≤ (Y+b p)/2 at hcut; linarith only [hcut]
      | succ i =>
        have hi' : i < (Pairs.primes w).length := by simpa [Pairs.primes] using hi
        have ho' : Odd i := by rw [Nat.odd_iff] at ho ⊢; omega
        have ht := htail i hi' ho'
        change 2*b (Pairs.primes w)[i] ≤ Y+ell (p::q::(Pairs.primes w).take i)
        simp only [ell_cons]; change 2*b (Pairs.primes w)[i] ≤ Y+b p+b q+ell ((Pairs.primes w).take i) at ht; linarith only [ht]

lemma pairs_even (w : List Pair) : Even (Pairs.primes w).length := by
  induction w with
  | nil => simp [Pairs.primes]
  | cons e w ih => obtain ⟨p,q⟩ := e; obtain ⟨n,hn⟩ := ih; exact ⟨n+1,by simp [Pairs.primes,hn]; omega⟩

end
end MarkedBox12
