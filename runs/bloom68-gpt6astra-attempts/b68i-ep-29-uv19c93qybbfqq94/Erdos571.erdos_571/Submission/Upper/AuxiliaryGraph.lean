import Submission.Upper.AuxiliaryOrientation

/-! The actual auxiliary graph of a packed endpoint family. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function SimpleGraph
open scoped Classical
namespace FPath
variable {V : Type*} {G : SimpleGraph V} {ell : ℕ}

theorem middle_vertex_ne_start (p : FPath G (ell+2)) (i : Fin (ell+1)) :
    p.middle.vertex i ≠ p.val.start := by
  intro he
  have hh := congrArg Fin.val (p.property he)
  dsimp [middle, segment, FWalk.segment, vertex, FWalk.start] at hh
  omega

theorem middle_vertex_ne_finish (p : FPath G (ell+2)) (i : Fin (ell+1)) :
    p.middle.vertex i ≠ p.val.finish := by
  intro he
  have hh := congrArg Fin.val (p.property he)
  dsimp [middle, segment, FWalk.segment, vertex, FWalk.finish, Fin.last] at hh
  have := i.isLt
  omega
end FPath

namespace Auxiliary
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {ell : ℕ}

/-- Only branch vertices actually used by the selected paths occur. -/
noncomputable def branches (t : Finset (FPath G (ell+2))) : Finset V :=
  t.image FPath.leftBranch ∪ t.image FPath.rightBranch

theorem mem_branches (t : Finset (FPath G (ell+2))) (x : V) :
    x ∈ branches t ↔ (∃ p ∈ t, p.leftBranch = x) ∨ (∃ p ∈ t, p.rightBranch = x) := by
  simp [branches]

noncomputable def graph (t : Finset (FPath G (ell+2))) : SimpleGraph (branches t) :=
  SimpleGraph.fromRel (fun a b => ∃ p ∈ t, p.leftBranch = a.val ∧ p.rightBranch = b.val)

def side (t : Finset (FPath G (ell+2))) (c : V → Fin 3) (x : branches t) : Bool :=
  decide (c x.val = 1)

variable (t : Finset (FPath G (ell+2))) (c : V → Fin 3)

/-- Auxiliary sides are genuinely proper, by the common role assignment. -/
theorem proper_side (hr : ∀ p ∈ t, FPath.Rainbow c p) : ∀ ⦃a b⦄, (graph t).Adj a b → side t c a ≠ side t c b := by
  intro a b hab
  rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_, hab | hba⟩
  · obtain ⟨p, hp, ha, hb⟩ := hab
    simp only [side, ← ha, ← hb, (hr p hp).1, (hr p hp).2.1]
    decide
  · obtain ⟨p, hp, hb, ha⟩ := hba
    simp only [side, ← ha, ← hb, (hr p hp).1, (hr p hp).2.1]
    decide

/-- The directed representative of each auxiliary edge is supplied by a
selected long path in the forward orientation, not the backward orientation. -/
theorem edge_witness (hr : ∀ p ∈ t, FPath.Rainbow c p) (e : ApexSubdivision.Edge (graph t) (side t c)) :
    ∃ p ∈ t, p.leftBranch = e.left.val ∧ p.rightBranch = e.right.val := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp e.property.1 with ⟨_, h | h⟩
  · exact h
  · obtain ⟨p, hp, hl, hr'⟩ := h
    change p.rightBranch = e.left.val at hr'
    have he : side t c e.left = true := by simp only [side, ← hr', (hr p hp).2.1]; decide
    have hf := e.property.2.1
    change side t c e.left = false at hf
    rw [he] at hf
    contradiction

/-- Both cardinality bounds are finite bounds on the actual constructed graph. -/
theorem card_vertices_le [Fintype V] [DecidableRel G.Adj] (u v : V) (Δ : ℕ)
    (hend : ∀ p ∈ t, p.val.start = u ∧ p.val.finish = v)
    (hΔ : ∀ w, G.degree w ≤ Δ) : Fintype.card (branches t) ≤ 2*Δ := by
  have hsub : branches t ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
    intro w hw
    rcases (mem_branches t w).mp hw with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · apply mem_union_left
      rw [G.mem_neighborFinset]
      simpa only [(hend p hp).1] using p.start_adj_leftBranch
    · apply mem_union_right
      rw [G.mem_neighborFinset]
      simpa only [(hend p hp).2] using p.rightBranch_adj_finish.symm
  calc
    _ = (branches t).card := Fintype.card_coe _
    _ ≤ (G.neighborFinset u ∪ G.neighborFinset v).card := card_le_card hsub
    _ ≤ (G.neighborFinset u).card + (G.neighborFinset v).card := card_union_le _ _
    _ = G.degree u + G.degree v := by simp
    _ ≤ 2*Δ := by have := hΔ u; have := hΔ v; omega

/-- Distinct branch pairs give distinct ordinary (unordered) auxiliary edges;
the opposite-order ambiguity is excluded by the role colours. -/
theorem card_edges_ge (hr : ∀ p ∈ t, FPath.Rainbow c p)
    (hkey : (t : Set (FPath G (ell+2))).Pairwise (fun p q =>
      (p.leftBranch, p.rightBranch) ≠ (q.leftBranch, q.rightBranch))) :
    t.card ≤ (graph t).edgeFinset.card := by
  let L (p : t) : branches t := ⟨p.val.leftBranch, (mem_branches t _).mpr (Or.inl ⟨p.val, p.property, rfl⟩)⟩
  let R (p : t) : branches t := ⟨p.val.rightBranch, (mem_branches t _).mpr (Or.inr ⟨p.val, p.property, rfl⟩)⟩
  have hne (p : t) : L p ≠ R p := by
    intro he
    have hh := congrArg (fun x : branches t => c x.val) he
    change c p.val.leftBranch = c p.val.rightBranch at hh
    rw [(hr p.val p.property).1, (hr p.val p.property).2.1] at hh
    contradiction
  let f : t → (graph t).edgeSet := fun p => ⟨s(L p, R p), by
    change (graph t).Adj (L p) (R p)
    rw [graph, SimpleGraph.fromRel_adj]
    exact ⟨hne p, Or.inl ⟨p.val, p.property, rfl, rfl⟩⟩⟩
  have hf : Injective f := by
    intro p q he
    have hs := Sym2.eq_iff.mp (congrArg Subtype.val he)
    rcases hs with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · apply Subtype.ext
      by_contra hn
      exact hkey p.property q.property hn (Prod.ext
        (congrArg Subtype.val hl) (congrArg Subtype.val hh))
    · have hc := congrArg (fun x : branches t => c x.val) hl
      change c p.val.leftBranch = c q.val.rightBranch at hc
      rw [(hr p.val p.property).1, (hr q.val q.property).2.1] at hc
      contradiction
  simpa only [Fintype.card_coe, SimpleGraph.card_edgeSet] using Fintype.card_le_of_injective f hf

/-- A packed rainbow family supplies a path system for its entire auxiliary
graph, with the original endpoints as its two distinct apices. -/
noncomputable def pathSystem {k : ℕ} (t : Finset (FPath G ((k+1)+2)))
    (c : V → Fin 3) (hr : ∀ p ∈ t, FPath.Rainbow c p) (u v : V) (huv : u ≠ v)
    (hend : ∀ p ∈ t, p.val.start = u ∧ p.val.finish = v)
    (hdisj : (t : Set (FPath G ((k+1)+2))).Pairwise
      (fun p q => Disjoint p.middle.interior q.middle.interior)) :
    ApexSubdivision.PathSystem (graph t) (side t c) k G := by
  let pick (e : ApexSubdivision.Edge (graph t) (side t c)) := (edge_witness t c hr e).choose
  have hp (e : ApexSubdivision.Edge (graph t) (side t c)) :
      pick e ∈ t ∧ (pick e).leftBranch = e.left.val ∧ (pick e).rightBranch = e.right.val :=
    (edge_witness t c hr e).choose_spec
  have hpick : Injective pick := by
    intro e f he
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact (hp e).2.1.symm.trans ((congrArg FPath.leftBranch he).trans (hp f).2.1)
    · exact (hp e).2.2.symm.trans ((congrArg FPath.rightBranch he).trans (hp f).2.2)
  have hcore (w : branches t) : w.val ≠ u ∧ w.val ≠ v := by
    rcases (mem_branches t w.val).mp w.property with ⟨p, hpt, hl⟩ | ⟨p, hpt, hl⟩
    · rw [← hl, ← (hend p hpt).1, ← (hend p hpt).2]
      exact ⟨p.middle_vertex_ne_start 0, p.middle_vertex_ne_finish 0⟩
    · rw [← hl, ← (hend p hpt).1, ← (hend p hpt).2]
      exact ⟨p.middle_vertex_ne_start (Fin.last (k+1)), p.middle_vertex_ne_finish (Fin.last (k+1))⟩
  have hcolor (w : branches t) : c w.val = 0 ∨ c w.val = 1 := by
    rcases (mem_branches t w.val).mp w.property with ⟨p, hpt, hl⟩ | ⟨p, hpt, hl⟩
    · exact Or.inl (hl ▸ (hr p hpt).1)
    · exact Or.inr (hl ▸ (hr p hpt).2.1)
  exact {
    proper_side := proper_side t c hr
    core := ⟨Subtype.val, Subtype.val_injective⟩
    apex := ⟨fun b => cond b v u, by intro a b he; cases a <;> cases b <;> simp_all⟩
    core_apex := fun w s => by cases s; exact (hcore w).1; exact (hcore w).2
    path := fun e => (pick e).middle
    start := fun e => (hp e).2.1
    finish := fun e => (hp e).2.2
    apex_adj := fun w => by
      change G.Adj (cond (side t c w) v u) w.val
      rcases (mem_branches t w.val).mp w.property with ⟨p, hpt, hl⟩ | ⟨p, hpt, hl⟩
      · have hs : side t c w = false := by simp only [side, ← hl, (hr p hpt).1]; decide
        simpa only [hs, Bool.false_eq_true, cond_false, ← hl, ← (hend p hpt).1] using p.start_adj_leftBranch
      · have hs : side t c w = true := by simp only [side, ← hl, (hr p hpt).2.1]; decide
        simpa only [hs, cond_true, ← hl, ← (hend p hpt).2] using p.rightBranch_adj_finish.symm
    inner_core := fun e i w => by
      change (pick e).middle.vertex (FPath.innerIndex k i) ≠ w.val
      intro he
      have hc := (hr (pick e) (hp e).1).2.2 _ ((pick e).middle.inner_mem i)
      rw [he] at hc
      rcases hcolor w with hh | hh <;> rw [hh] at hc <;> contradiction
    inner_apex := fun e i s => by
      change (pick e).middle.vertex (FPath.innerIndex k i) ≠ cond s v u
      cases s
      · simpa only [cond_false, ← (hend (pick e) (hp e).1).1] using
          (pick e).middle_vertex_ne_start (FPath.innerIndex k i)
      · simpa only [cond_true, ← (hend (pick e) (hp e).1).2] using
          (pick e).middle_vertex_ne_finish (FPath.innerIndex k i)
    inner_disjoint := fun e f hef i j => by
      have hd := hdisj (hp e).1 (hp f).1 (fun he => hef (hpick he))
      intro he
      exact (Finset.disjoint_left.mp hd) ((pick e).middle.inner_mem i)
        (he ▸ (pick f).middle.inner_mem j) }

end Auxiliary
end Erdos571.Upper
