import Submission.D713HeavySelect

/-! The switch graph lives on actual names: disjoint marks distinguish the
selected pairs already by their `A` entries, and the opposite shore has role `B`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Heavy.Selection
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Deck G} {θ : ℝ} (S : Selection D θ)

theorem book {f} (hf : f ∈ S.reps) : f ∈ D.books := (mem_filter.mp (S.heavy hf)).1

theorem uniqueA {f g : Tuple V} (hf : f ∈ S.reps) (hg : g ∈ S.reps) (e : f A = g A) : f = g := by
  by_contra ne; exact Finset.disjoint_left.mp (S.sep hf hg ne) (mark_a D f) (e ▸ mark_a D g)

def shore := S.reps.image fun f ↦ f A

def pick (x : V) : Tuple V := if h : ∃ f ∈ S.reps, f A = x then h.choose else fun _ ↦ x

theorem picked {x} (hx : x ∈ S.shore) : S.pick x ∈ S.reps ∧ S.pick x A = x := by
  have h := mem_image.mp hx; simpa only [pick,dif_pos h] using h.choose_spec

def partner (x : V) := S.pick x V₁
def token (x : V) := mark D θ (S.pick x)

theorem tokenA {x} (hx : x ∈ S.shore) : x ∈ S.token x := by
  exact (congrArg (fun y ↦ y ∈ S.token x) (S.picked hx).2).mp (mark_a D _)
theorem tokenV (x) : S.partner x ∈ S.token x := mark_v D (S.pick x)
theorem tokenR {x} (hx : x ∈ S.shore) : D.reserve false θ x ⊆ S.token x := by
  simpa only [token,(S.picked hx).2] using mark_res (θ := θ) D (S.pick x)

theorem tokenSep {x y} (hx : x ∈ S.shore) (hy : y ∈ S.shore) (ne : x ≠ y) :
    Disjoint (S.token x) (S.token y) := S.sep (S.picked hx).1 (S.picked hy).1
      fun e ↦ ne ((S.picked hx).2.symm.trans ((congrFun e A).trans (S.picked hy).2))

theorem aRole {x} (hx : x ∈ S.shore) : HasRole D A x := ⟨_,S.book (S.picked hx).1,(S.picked hx).2⟩
theorem vRole {x} (hx : x ∈ S.shore) : HasRole D V₁ (S.partner x) := ⟨_,S.book (S.picked hx).1,rfl⟩

theorem fiberLive {x} (hx : x ∈ S.shore) : (D.fiber false x).Nonempty :=
  ⟨_,mem_filter.mpr ⟨S.book (S.picked hx).1,(S.picked hx).2⟩⟩

theorem bOff {a b} (ha : a ∈ S.shore) (hb : HasRole D B b) (hθ : 0 < θ)
    (big : 1 ≤ θ * (Fintype.card V:ℝ)^(1/256:ℝ)) : b ∉ D.reserve false θ a := by
  have h := S.heavy (S.picked ha).1
  have sub : batch D (S.pick a) ⊆ D.fiber false a := by
    intro f hf; obtain ⟨hf,e,_⟩ := mem_filter.mp hf; exact mem_filter.mpr ⟨hf,e.trans (S.picked ha).2⟩
  apply neighbor_off D hb spine (big.trans (mul_le_mul_of_nonneg_left _ hθ.le))
  exact (mem_filter.mp h).2.trans (Nat.cast_le.mpr (card_le_card sub))

/-- All books on the selected opposite pairs, not just their representatives. -/
def family := S.reps.biUnion (batch D)

theorem family_book {f} (hf : f ∈ S.family) : f ∈ D.books := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hf; exact (mem_filter.mp h).1

theorem family_spec {f} (hf : f ∈ S.family) : f A ∈ S.shore ∧ f V₁ = S.partner (f A) := by
  obtain ⟨g,hg,h⟩ := mem_biUnion.mp hf; obtain ⟨_,e,e'⟩ := mem_filter.mp h
  have ha : f A ∈ S.shore := mem_image.mpr ⟨g,hg,e.symm⟩
  obtain ⟨hrep,eqn⟩ := S.picked ha
  exact ⟨ha,e'.trans (congrFun (S.uniqueA hg hrep (e.symm.trans eqn.symm)) V₁)⟩

def arc (x y : V) : Prop := ∃ f ∈ S.family, f A = x ∧ f B = y

def graph := fromRel S.arc

theorem arc_sides {x y} (h : S.arc x y) : x ∈ S.shore ∧ y ∉ S.shore := by
  obtain ⟨f,hf,rfl,rfl⟩ := h
  exact ⟨(S.family_spec hf).1,fun h ↦ (by decide : A ≠ B) (role_unique D (S.aRole h) (j := B) ⟨f,S.family_book hf,rfl⟩)⟩

theorem cross : Route.Cross S.graph S.shore := by
  intro x y h; rcases h.2 with a|a
  · exact ⟨fun _ ↦ (S.arc_sides a).2,fun _ ↦ (S.arc_sides a).1⟩
  · exact ⟨fun h ↦ ((S.arc_sides a).2 h).elim,fun h ↦ (h (S.arc_sides a).1).elim⟩

theorem witnesses {x b} (hx : x ∈ S.shore) (adj : S.graph.Adj x b) :
    HasRole D B b ∧ G.Adj b x ∧ G.Adj b (S.partner x) := by
  obtain ⟨f,hf,rfl,rfl⟩ := adj.2.resolve_right fun h ↦ (S.arc_sides h).2 hx
  have hb := S.family_book hf
  exact ⟨⟨f,hb,rfl⟩,(D.legal _ hb _ _ spine).symm,(S.family_spec hf).2 ▸ (D.legal _ hb _ _ lastEdge).symm⟩

/-- Actual, edge-disjoint `AB` spines inject the entire selected book mass
into undirected simple edges (a reversed equality would swap distinct roles). -/
theorem edges : S.reps.card * (Fintype.card V:ℝ)^(1/256:ℝ) ≤ S.graph.edgeFinset.card := by
  have disj : (S.reps : Set (Tuple V)).PairwiseDisjoint (batch D) := by
    intro f hf g hg ne; apply Finset.disjoint_left.mpr; intro p hp hp'
    exact ne (S.uniqueA hf hg ((mem_filter.mp hp).2.1.symm.trans (mem_filter.mp hp').2.1))
  have mass := sum_le_sum (s := S.reps) (fun g hg ↦ (mem_filter.mp (S.heavy hg)).2)
  change (∑ _g ∈ S.reps, (Fintype.card V:ℝ)^(1/256:ℝ)) ≤ ∑ g ∈ S.reps, ((batch D g).card:ℝ) at mass
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← card_biUnion disj] at mass
  apply mass.trans; apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun f : Tuple V ↦ s(f A,f B))
  · intro f hf; apply S.graph.mem_edgeFinset.mpr
    exact ⟨(D.legal _ (S.family_book hf) _ _ spine).ne,Or.inl ⟨f,hf,rfl,rfl⟩⟩
  · intro f hf g hg eqn
    rcases Sym2.eq_iff.mp eqn with ⟨ea,eb⟩|⟨ea,_⟩
    · exact D.apart _ (S.family_book hf) _ (S.family_book hg) _ _ spine ea eb
    · exact ((by decide : A ≠ B) (D.sorted _ (S.family_book hf) _ (S.family_book hg) A B ea)).elim

end
end D713.Pack.Heavy.Selection
