import Submission.HeavyEstimate
import Submission.LightEstimate
import Submission.Restrict

/-! Combine the heavy path and light path alternatives. All losses are functions of the
fixed pattern, the path length and the ratio of ambient degrees. -/
namespace Erdos571
open SimpleGraph _root_.Erdos571.Seq
universe u

/-- The counting and routing estimates, factored at the endpoint graph of a clean row family. -/
theorem regular_routes_or_bound_of_rows {V E : Type*} [Fintype V] (F : SimpleGraph V)
    (col : V → Bool) (src dst : E → V) (hsrc : ∀ e, col (src e) = false)
    (hdst : ∀ e, col (dst e) = true) (hsimple : Function.Injective (fun e => (src e,dst e)))
    (k K : ℕ) (hk : 0 < k) (hK : 1 ≤ K)
    (hrow : ∀ {X : Type u} [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj]
        {d : ℕ}, (∀ x, G.degree x ≤ K*d) → ∀ {v w : X} (C : CleanRows G k v w),
        Nonempty (AnchoredRoutes G src dst col k) ∨ ∃ m ≤ 2*K*d, C.rows.card ≤ extremalNumber m F) :
    ∃ A D : ℕ, ∀ {X : Type u} [Fintype X] [Nonempty X] (G : SimpleGraph X) [DecidableRel G.Adj]
        (d : ℕ), D ≤ d → (∀ x, d ≤ G.degree x) → (∀ x, G.degree x ≤ K*d) →
        Nonempty (AnchoredRoutes G src dst col k) ∨
        ∃ m ≤ 2*K*d, d^(k+2) ≤ A * Fintype.card X * extremalNumber m F := by
  classical
  obtain ⟨f,d₀,hmon,hzero,hone,hheavy⟩ := heavy_profile.{u} k K (Fintype.card V) hK
  refine ⟨2*2^(k+2)*rowCost k (f k),max d₀ (2*(k+2)),?_⟩
  intro X _ _ G _ d hd hmin hmax
  have hd' := (max_le_iff.mp hd).2
  rcases regular_path_dichotomy G f k K d hzero.ge hone.ge hK hd' hmin hmax with
      ⟨j,hj,hjk,hmass⟩ | ⟨v,w,_,hfib⟩
  · have hR := hheavy G (max_le_iff.mp hd).1 (by omega) hj hjk hmax hmass
    exact Or.inl (AnchoredRoutes.restrict_nonempty src dst col (Fintype.equivFin V).toEmbedding hsimple hsrc hdst hR)
  · exact light_estimate G F src dst col f hmon hk v w hfib (fun C => hrow _ hmax C)

end Erdos571
