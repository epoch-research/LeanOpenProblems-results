import Submission.R970.GraphFields10
import Submission.R970.SignedPacket10
import Submission.R970.F185.NatCounts

/-! # Light two-branch payment signature, before choosing any family

The original number-theoretic graph and the original tagged boxes can
implement/use this header independently. `site` uses the raw signed shift z;
for an interval starting at a one takes z = -a. -/
namespace Erdos970.PaidHead10
open Finset Filter Real F185
noncomputable section

abbrev word (m : ℕ) (ps : Finset ℕ) (gs : Finset (List ℕ)) : Box ℕ (List ℕ) :=
  ⟨m,ps,gs,id,List.prod⟩

def site (H : ℕ) (Q : ℝ) (z : ℤ) (d : ℕ) : Finset ℕ :=
  let primes (x : ℝ) := ⌊x⌋₊.primesLE
  let F := primes ((2*Q)^(1/3:ℝ))
  let E := primes (Q^(2/5:ℝ)) \ primes (Q^(3/8:ℝ))
  let r (q : ℕ) := (z : ZMod q).val
  ((Ico 0 (0+H)).filter (fun n => n ≡ r d [MOD d])).filter
    (fun n => (∀ p ∈ F, ¬ n ≡ r p [MOD p]) ∧ ∃ p ∈ E, n ≡ r p [MOD p])

/-- Any sufficiently large exponent K supplied here may set the dimension s;
no estimate or assumption on a family, or even a Config type, occurs here. -/
def Supply : Prop := ∃ rates : Rates, ∃ J : ℕ, ∀ A : ℝ, 3 ≤ A →
    ∃ K : ℕ, 0 < K ∧ ∀ s : ℕ, ∀ᶠ H : ℕ in atTop,
      ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) → ∀ R : ℝ,
      (H:ℝ)^(0.37:ℝ) ≤ R → R ≤ (H:ℝ)^(0.43:ℝ) → ∀ (m : ℕ) (ps : Finset ℕ) (gs : Finset (List ℕ)),
      GraphFields10.Fields s H Q R m ps gs → ∀ z : ℤ, SignedPacket10.Clean H J K m Q R ps gs z →
      let b := word m ps gs
      let N := siteCount (site H Q z)
      Nonempty (b.Cert rates (Q/log Q) N) ∧ b.Capped rates (Q/log Q) N

end
end Erdos970.PaidHead10
