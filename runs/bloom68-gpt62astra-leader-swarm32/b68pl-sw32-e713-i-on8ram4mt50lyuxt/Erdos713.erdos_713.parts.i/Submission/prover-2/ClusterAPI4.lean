import Submission.LiftCollar4

/-! # Density of adjacent blocks counted as sets of pairs -/
namespace Erdos713.DenseLift
open Finset
open scoped Classical
variable {A : Type*}
theorem cross_eq_card (G : SimpleGraph A) (C D : Finset A) :
    cross G C D = ((C ×ˢ D).filter fun p => G.Adj p.1 p.2).card := by
  classical
  unfold cross
  rw [← sum_product' C D (fun x y => if G.Adj x y then 1 else 0)]
  simp only [sum_boole, Nat.cast_id]
variable {P L I QV : Type*} [Fintype P] [Fintype L] [Fintype I] [Fintype QV]

/-- Version accepting subset cluster-pair counts and setwise disjointness directly as in
`BookStability.GoodQuotient`. Valid even when the degree-pruned vertex type is empty. -/
theorem pat_free_of_cells [Nonempty A] (X : I → P) (Y : I → L) (G : SimpleGraph A)
    (Q : SimpleGraph QV) [DecidableRel Q.Adj] (cell : QV → Finset A) (b : ℕ) (e : ℝ)
    (hdis : Set.PairwiseDisjoint Set.univ cell) (hb : denom P L I ≤ b)
    (he : 0 ≤ e) (he1 : e ≤ 1/10) (hetiny : e * (64*(denom P L I : ℝ)^2) ≤ 1)
    (hlo : ∀q, (1-e)*b ≤ (cell q).card) (hhi : ∀q, ((cell q).card:ℝ) ≤ (1+e)*b)
    (hfull : ∀{u v : QV}, Q.Adj u v → (1-e)*(cell u).card*(cell v).card ≤
      (((cell u ×ˢ cell v).filter (fun p => G.Adj p.1 p.2)).card:ℝ))
    (hdeg : ∀ q, 4 * Fintype.card (Collar.Ctr P L I) < Q.degree q)
    (hH : (Collar.gadget X Y (Collar.width b)).Free G) (hP : Nonempty P) :
    (Collar.pat X Y).Free Q := by
  classical
  rcases isEmpty_or_nonempty QV with hempty|hne
  · intro ⟨f⟩
    exact isEmptyElim (f (Sum.inl hP.some))
  · apply pat_free_of_dense X Y G Q cell b e (fun _ _ hij => hdis (Set.mem_univ _) (Set.mem_univ _) hij)
      hb he he1 hetiny (fun i => ⟨hlo i,hhi i⟩) ?_ hdeg hH
    intro u v huv; rw [cross_eq_card]; exact hfull huv
end Erdos713.DenseLift