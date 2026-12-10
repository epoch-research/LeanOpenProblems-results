import Submission.BoundedPaths
import Submission.HeavyBridge
import Submission.CoreRoutes

/-! A single threshold profile for all short path lengths. Frequent heavy paths
force a two-anchor subdivision of the chosen complete bipartite graph. -/
namespace Erdos571
open SimpleGraph Finset _root_.Erdos571.Seq
universe u

/-- Choose the thresholds and the eventually required minimum degree before the
host graph is specified. -/
theorem heavy_profile (k K h : ℕ) (hK : 1≤K) :
    ∃ f : ℕ → ℕ, ∃ d₀ : ℕ, Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧
      ∀ {X : Type u} [Fintype X] [Nonempty X] (G : SimpleGraph X) [DecidableRel G.Adj]
        {d j : ℕ}, d₀ ≤ d → 0 < d → 2 ≤ j → j ≤ k → (∀ x, G.degree x ≤ K*d) →
        Fintype.card X * d^j ≤ weight k*K^(k+2)*(heavy G f j).card →
        Nonempty (Tail.RectRoutes G h h k) := by
  classical
  let E := weight k * K^(k+2)
  obtain ⟨f,d₀,hmon,hzero,hone,hpos,hh⟩ := Heavy.choose_bounds k K h E
  refine ⟨f,d₀,hmon,hzero,hone,?_⟩
  intro X _ _ G dec
  have hdEq : dec = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  subst dec
  intro d j hd₀ hd hj hjk hmax hmass
  have Epos : 0 < E := by dsimp [E,weight]; positivity
  obtain ⟨hdegree,hweighted,hpack⟩ := hh j hj hjk
  obtain ⟨v,P,S,T,hP,hs,ht,hadj,hlink,hL,hR⟩ := many_heavy_interface G f hd hK Epos
    (hpos _) hone hj hmax (card_paths_start_le (K*d) hmax (j-1)) hmass (hdegree.trans hd₀) hweighted
  let e := (Finset.equivFinOfCardEq hP).symm
  let a : Fin h ↪ X := e.toEmbedding.trans (Function.Embedding.subtype _)
  have ha (r) : a r ∈ P := (e r).property
  have room : 1+h+h*h*(k-j)+1+h+j*(h*h) ≤ Heavy.room k h := by
    apply le_trans _ (Heavy.room_fan (h:=h) hjk).le
    exact le_of_eq (by ring)
  have deg : 1+h+h*h*(k-j)+1+h ≤ Heavy.room k h := le_trans (Nat.le_add_right ..) room
  have heq : j+(k-j)=k := by omega
  rw [← heq]
  apply Tail.exists_routes_of_core G f S T v a (fun r => hadj _ (ha r)) hs ht
      ?_ ?_ (D:=f (j-1)) (fun q hq => hmon (by omega)) ?_
      (fun r y hy => hlink _ (ha r) y hy)
  · intro x hx; apply deg.trans; exact (hL x hx).trans (card_le_card (by
      intro t ht
      exact mem_filter.mpr (mem_filter.mp ht)))
  · intro z hz; apply deg.trans; exact (hR z hz).trans (card_le_card (by
      intro y hy; obtain ⟨hys,hyz⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hys,hyz.symm⟩))
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right j room)).trans hpack.le

end Erdos571
