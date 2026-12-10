import Submission.Dense.PDReduction
import Submission.Construction.PBDenseSeed

/-! Adapters at the PB/PD boundary. `PBDenseSeed` is consumed as published;
no reverse import or change to the sparse page definitions is needed. -/
namespace PP.PD
open BC SimpleGraph Filter Asymptotics
noncomputable section
open Classical

/-- An arbitrary private-page seed, together with only its eventual upper
bound, gives the graph in the generic `BalancedExcess` interface. -/
theorem of_pb_seed {T : Page} {β : ℚ} (S : PB.Seed T (β:ℝ))
    (up : ∃ L : ℕ, ∀ t > L, Upper (PB.graph T t) (1+(β:ℝ))) : BalancedExcess β := by
  have hle : T.interiors.card ≤ (PB.base T).edgeFinset.card := by have h := S.deficit; omega
  refine ⟨T.roots.card,T.interiors.card,_,PB.base T,⟨S.nonroots_pos,hle,S.tree.connected,S.tree.isBipartite,
    rfl,S.balanced_edges,?_⟩,?_⟩
  · rwa [S.exponent]
  · linarith only [S.exponent]

/-- In the exact-count handoff a `RootedSeed F b` supplies both active
shades. Thus `densePage` on these seeds adds precisely the two named roots. -/
theorem pb_two_roots {a r b : ℕ} {F : SimpleGraph (Vertex r a)} (S : PB.RootedSeed F b)
    (c : Vertex r a → Bool) (hc : Proper F c) : rootCount c=r+2 := rootCount_of_both c (S.nonroot_shades c hc)

/-- Exact `a,b` version of the handoff. An upper bound for the PB page is
transported through the *actual* power isomorphism returned by PB. -/
theorem of_pb_counts {a b : ℕ} (hab : a<b) (hba : b<2*a)
    (up : ∀ T : Page, PB.Seed T ((↑(b-a):ℝ)/b) → ∃ L : ℕ, ∀ t > L,
      Upper (PB.graph T t) (1+(↑(b-a):ℝ)/b)) :
    ∃ (r : ℕ) (F : SimpleGraph (Vertex r a)), PB.RootedSeed F b ∧ Witness F b := by
  obtain ⟨T,r,F,S,Q,iso⟩ := PB.bc_seed_counts hab hba
  obtain ⟨L,hL⟩ := up T S
  refine ⟨r,F,Q,⟨Q.nonroots_pos,hab.le,Q.tree.connected,Q.tree.isBipartite,Q.edges,Q.balanced,L,?_⟩⟩
  intro t ht; obtain ⟨e⟩ := iso t
  have eq : 1+(↑(b-a):ℝ)/b=2-(a:ℝ)/b := by
    rw [Nat.cast_sub hab.le]; field_simp [(Nat.cast_ne_zero.mpr Q.edges_pos.ne' : (b:ℝ)≠0)]; ring
  simpa only [Upper,extremalNumber_congr_right e,eq] using hL t ht

/-- Page-facing assembly: the only hypotheses are the sparse page witnesses
and upper estimates on sufficiently large powers of those very pages. -/
theorem erdos571_of_pages (sparse : ∀ β : ℚ, 0 < β → β < 1/2 →
    ∃ T : Page, PB.Seed T (β:ℝ) ∧ ∃ L : ℕ, ∀ t > L, Upper (PB.graph T t) (1+(β:ℝ))) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n => (n:ℝ)^(α:ℝ)) := by
  apply erdos571_of_strict_sparse; intro β hb hh
  obtain ⟨_,S,up⟩ := sparse β hb hh; exact of_pb_seed S up

end
end PP.PD
