import Submission.RegularCore
import Submission.LightClean

/-! The key near-regular-host extremal bound. -/
namespace Erdos571
open SimpleGraph
universe u

/-- A nearly regular dense host either contains an anchored routing of the entire old pattern,
or has an edge-count bound in terms of the old pattern's extremal number at scale `O(d)`. -/
theorem regular_routes_or_bound {V E : Type*} [Fintype V] (F : SimpleGraph V) (hF : F.Connected)
    (col : V → Bool) (hcol : ∀ {x y}, F.Adj x y → col x ≠ col y)
    (src dst : E → V) (hsrc : ∀ e, col (src e) = false) (hadj : ∀ e, F.Adj (src e) (dst e))
    (hsimple : Function.Injective (fun e => (src e,dst e))) (k K : ℕ) (hk : 0<k) (hK : 1≤K) :
    ∃ A D : ℕ, ∀ {X : Type u} [Fintype X] [Nonempty X] (G : SimpleGraph X) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → (∀ x, d ≤ G.degree x) → (∀ x, G.degree x ≤ K*d) →
        Nonempty (AnchoredRoutes G src dst col k) ∨
        ∃ m ≤ 2*K*d, d^(k+2) ≤ A * Fintype.card X * extremalNumber m F := by
  have hdst (e) : col (dst e) = true := by
    cases hd : col (dst e) with
    | false => exact ((hcol (hadj e)) ((hsrc e).trans hd.symm)).elim
    | true => rfl
  apply regular_routes_or_bound_of_rows F col src dst hsrc hdst hsimple k K hk hK
  intro X _ G _ d hmax v w C
  exact Light.clean_routes_or_bound F hF col hcol src dst hsrc hadj hsimple hk hmax C

end Erdos571
