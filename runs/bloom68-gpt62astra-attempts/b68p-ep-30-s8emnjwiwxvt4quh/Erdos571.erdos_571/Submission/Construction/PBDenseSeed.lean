import Submission.Construction.PBRealization

/-! # Densification handoff in BC coordinates

Choose *exactly* `a` nonroots and `b` edges for any `a < b < 2a`.
Every power of the resulting `F : SimpleGraph (BC.Vertex r a)` is isomorphic
to the actual private-port power. Thus an upper theorem on pages can be
plugged in without transferring an upper bound from a forbidden family.
The record describes the starting tree; densified graphs need not be trees. -/
namespace PP.PB
open SimpleGraph Filter Asymptotics
noncomputable section
open Classical

structure RootedSeed {r a : ℕ} (F : SimpleGraph (BC.Vertex r a)) (b : ℕ) : Prop where
  roots_pos : 0<r
  nonroots_pos : 0<a
  edges_pos : 0<b
  tree : F.IsTree
  edges : F.edgeFinset.card=b
  balanced : BC.Balanced F b
  independent : ∀ i j : Fin r, ¬F.Adj (.inl i) (.inl j)
  crossing : ∃ i j : Fin a, F.Adj (.inr i) (.inr j)

theorem Seed.rooted {T : Page} {β : ℝ} (S : Seed T β) : RootedSeed (base T) (base T).edgeFinset.card :=
  ⟨by rw [S.root_count]; omega,S.nonroots_pos,S.edges_pos,S.tree,rfl,S.balanced_edges,roots_independent T,S.both_colours⟩

theorem RootedSeed.lower {r a b : ℕ} {F : SimpleGraph (BC.Vertex r a)} (Q : RootedSeed F b) :
    ∃ t₀ : ℕ, ∀ t > t₀, (fun n : ℕ => (n:ℝ)^(2-(a:ℝ)/b)) =O[atTop]
      (fun n => (extremalNumber n (BC.power F t):ℝ)) :=
  BC.balanced_tree_lower Q.nonroots_pos Q.edges_pos.ne' F Q.tree Q.edges Q.balanced

theorem RootedSeed.nonroot_shades {r a b : ℕ} {F : SimpleGraph (BC.Vertex r a)} (Q : RootedSeed F b)
    (col : BC.Vertex r a → Bool) (hc : Proper F col) (side : Bool) : ∃ i : Fin a, col (.inr i)=side := by
  obtain ⟨i,j,h⟩ := Q.crossing
  have ne := hc h
  by_cases hi : col (.inr i)=side
  · exact ⟨i,hi⟩
  · exact ⟨j,by cases side <;> cases ei : col (.inr i) <;> cases ej : col (.inr j) <;> simp_all⟩

private theorem model_at_counts {T : Page} {β : ℝ} (S : Seed T β) {a b : ℕ}
    (ha : T.interiors.card=a) (hb : (base T).edgeFinset.card=b) :
    ∃ (r : ℕ) (F : SimpleGraph (BC.Vertex r a)), RootedSeed F b ∧
      ∀ t : ℕ, Nonempty (graph T t ≃g BC.power F t) := by
  subst a; subst b; exact ⟨T.roots.card,base T,S.rooted,fun _ => ⟨Iso.refl⟩⟩

/-- Integer-density API (no reduction required); even the nonroot index type
is literally `Fin a`. The power isomorphisms are for *all* multiplicities. -/
theorem bc_seed_counts {a b : ℕ} (hab : a<b) (hba : b<2*a) :
    ∃ (T : Page) (r : ℕ) (F : SimpleGraph (BC.Vertex r a)),
      Seed T ((↑(b-a):ℝ)/b) ∧ RootedSeed F b ∧ ∀ t : ℕ, Nonempty (graph T t ≃g BC.power F t) := by
  let p := b-a
  have hp : 0<p := by dsimp [p]; omega
  have hlt : 2*p<b := by dsimp [p]; omega
  obtain ⟨_,edges,nonroots,S⟩ := canonical_certificate hp hlt
  have count : (canonical p b).interiors.card=a := S.nonroot_count.trans (by have h : p+a=b := Nat.sub_add_cancel hab.le; omega)
  obtain ⟨r,F,Q,iso⟩ := model_at_counts S count (S.edge_count.trans edges)
  exact ⟨_,r,F,S,Q,iso⟩

/-- Convert positive-multiplicity packing to ordinary containment in a
reindexed BC model, using the isomorphism returned by `bc_seed_counts`. -/
theorem packed_iff_iso {T : Page} {t : ℕ} {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (h : T.lo<T.hi) (ht : 0<t) (e : graph T t ≃g H) : Packed T t G ↔ H ⊑ G := by
  rw [packed_iff h ht]; exact ⟨fun ⟨f⟩ => ⟨f.comp e.symm.toCopy⟩,fun ⟨f⟩ => ⟨f.comp e.toCopy⟩⟩

/-- Same handoff at a rational rooted density, without manually extracting
its numerator and denominator. The displayed equality is in `ℚ`. -/
theorem density_seed (ρ : ℚ) (h₁ : 1<ρ) (h₂ : ρ<2) :
    ∃ T : Page, Seed T (1-1/(ρ:ℝ)) ∧ ((base T).edgeFinset.card:ℚ)/T.interiors.card=ρ := by
  have hp : 0<ρ := by linarith
  have invlt : 1/ρ<1 := (div_lt_one hp).mpr h₁
  have invgt : 1/2<1/ρ := one_div_lt_one_div_of_lt hp h₂
  obtain ⟨T,S⟩ := rational_seed (1-1/ρ) (by linarith) (by linarith)
  push_cast at S
  refine ⟨T,S,?_⟩
  apply Rat.cast_injective (α:=ℝ); push_cast; simpa using S.density

/-- Plug the independently proved sparse ordinary upper into this theorem to
obtain balanced realizability for the dense step: the *same* BC graph has the
two-sided estimate for every sufficiently large power. -/
theorem bc_realization_of_upper {a b : ℕ} (hab : a<b) (hba : b<2*a)
    (upper : ∀ T : Page, Seed T ((↑(b-a):ℝ)/b) → ∀ t : ℕ, 0<t →
      (fun n : ℕ => (extremalNumber n (graph T t):ℝ)) =O[atTop] (fun n => (n:ℝ)^(1+(↑(b-a):ℝ)/b))) :
    ∃ (r : ℕ) (F : SimpleGraph (BC.Vertex r a)), RootedSeed F b ∧ ∃ t₀ : ℕ, ∀ t > t₀,
      (fun n : ℕ => (extremalNumber n (BC.power F t):ℝ)) =Θ[atTop] (fun n => (n:ℝ)^(2-(a:ℝ)/b)) := by
  obtain ⟨T,r,F,S,Q,iso⟩ := bc_seed_counts hab hba
  obtain ⟨t₀,θ⟩ := S.theta (upper T S)
  have e : 1+(↑(b-a):ℝ)/b=2-(a:ℝ)/b := by
    rw [Nat.cast_sub hab.le]; have h : (b:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  refine ⟨r,F,Q,t₀,?_⟩; intro t ht
  obtain ⟨f⟩ := iso t
  simpa only [extremalNumber_congr_right f,e] using θ t ht

end
end PP.PB
