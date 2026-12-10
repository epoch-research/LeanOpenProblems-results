import Submission.R970.SlabDefs12
import Submission.R970.SignedPacket10
import Submission.R970.Pair14

/-! Signed-column conclusion on one populated tag of the original family. The
physical row is the last variable axis, not the terminal interval of primes. -/
namespace Erdos970.ColumnJoin6
open Filter Real MarkedBox12 SignedPacket10

/-- All dimensions and numerical thresholds precede the phases and the boxes. -/
def Schedule : Prop := ∀ (J K : ℕ) (A : ℝ), 3 ≤ A → ∃ s : ℕ, Odd s ∧ ∃ Cg > (0 : ℝ),
    ∀ᶠ H : ℕ in atTop, ∀ {B : Config} {Q W : ℝ} {S : Finset (List ℕ)} {T : Tag},
      Slab12.Dims B s H Cg Q → ∀ (c : B.Certified S (Q^(0.8:ℝ)) W) (ht : T ∈ B.tags S),
      1 ≤ log (H:ℝ) → 2 ≤ Q → Q ≤ (log H)^(2*A) → (B.terms T).Nonempty →
      ∀ (z : ℤ) (src : Option ℚ) (D : Finset ℚ),
      (∀ x ∈ src, rawEco H T.m ((z : ZMod T.m).val : ℤ) x) →
      (∀ x ∈ D, rawEco H T.m ((z : ZMod T.m).val : ℤ) x → src = some x) →
      Pair14.dictionary ((H:ℝ)^3)
        (Forced12.cell B.η (T.axes[B.s]'(by rw [(c.shape T ht).size]; omega))) (fun _ => z)
        (((((log (H:ℝ))^K)⁻¹)^3/1000)^2/8) ⊆ D →
      Clean H J K T.m Q (T.R B.η B.X) (B.terms T) (grid B.η T.axes) z

end Erdos970.ColumnJoin6
