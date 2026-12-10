import Submission.CleanRows
import Submission.AnchoredRoutes

/-! Transfer a large family of good paths between anchors to an extremal estimate,
using the extraction of internally private rows and a bound on the row graph. -/
namespace Erdos571
open SimpleGraph _root_.Erdos571.Seq

/-- If a good fiber accounts for the required path mass, it suffices to test
whether the corresponding clean endpoint graph contains the template. -/
theorem light_estimate {V E X : Type*} [Fintype X] (G : SimpleGraph X)
    (F : SimpleGraph V) (src dst : E → V) (col : V → Bool)
    (f : ℕ → ℕ) (hf : Monotone f) {k K d : ℕ} (hk : 0<k) (v w : X)
    (hfib : d^(k+2) ≤ (2*2^(k+2))*Fintype.card X * (fibers (good G f k (k+2)) v w).card)
    (hrow : ∀ C : CleanRows G k v w, Nonempty (AnchoredRoutes G src dst col k) ∨
      ∃ m ≤ 2*K*d, C.rows.card ≤ extremalNumber m F) :
    Nonempty (AnchoredRoutes G src dst col k) ∨
      ∃ m ≤ 2*K*d, d^(k+2) ≤ ((2*2^(k+2))*rowCost k (f k))*Fintype.card X*extremalNumber m F := by
  classical
  obtain ⟨C,_,hc⟩ := exists_cleanRows_of_fiber G f k (f k) hk (fun i hi => hf hi) v w
  rcases hrow C with ha | ⟨m,hm,hC⟩
  · exact Or.inl ha
  · refine Or.inr ⟨m,hm,hfib.trans ?_⟩
    calc _ ≤ (2*2^(k+2))*Fintype.card X *(rowCost k (f k)*extremalNumber m F) :=
             Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ hC))
         _ = _ := by ring

end Erdos571
