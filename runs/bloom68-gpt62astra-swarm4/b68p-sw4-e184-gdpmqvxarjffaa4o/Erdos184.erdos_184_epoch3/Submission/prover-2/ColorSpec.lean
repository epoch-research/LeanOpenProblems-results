import Submission.DenseAPI
import Submission.DenseDef

/-! # Quantitative outputs for preparing the palette of a clustered graph -/

open SimpleGraph
namespace Erdos184.Dense

variable {W K : Type*}
open scoped Classical in
noncomputable def sameCount (S : Finset (W×W)) (c : W → Palette) (b : Bool) : ℕ :=
  (S.filter (fun z => (c z.1).1=b ∧ c z.1=c z.2)).card
open scoped Classical in
noncomputable def diffCount (S : Finset (W×W)) (c : W → Palette) (b : Bool) : ℕ :=
  (S.filter (fun z => (c z.1).1=b ∧ (c z.2).1=b ∧ (c z.1).2 ≠ (c z.2).2)).card

def linkBad (S : Finset (W×W)) (b eqIdx : Bool) (c : W → Palette) : Prop :=
  if eqIdx then S.card < 10 * sameCount S c b else 8 * diffCount S c b < S.card

end Erdos184.Dense
