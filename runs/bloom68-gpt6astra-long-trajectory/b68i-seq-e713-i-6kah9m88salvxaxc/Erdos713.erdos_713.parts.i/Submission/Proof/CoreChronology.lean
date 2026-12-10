import Submission.Proof.CoreGeometry

/-! The earliest-deleted-edge argument on physical charged graphs. Only
recorded geometric events appear as edges. Intermediate node/square cuts are
arbitrary and are accounted for by Run.charge_current. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

/-- Retained, actually charged edges, with disjoint PHYSICAL role sets. -/
def chargedGraph (L : List (Event V)) (keep : GeoRecord V → Prop) (R : Finset V) : SimpleGraph V where
  Adj x y :=
    (x ∈ R ∧ y ∉ R ∧ ∃ r, Sum.inr r ∈ L ∧ keep r ∧ r.root = x ∧ r.partner = y) ∨
    (y ∈ R ∧ x ∉ R ∧ ∃ r, Sum.inr r ∈ L ∧ keep r ∧ r.root = y ∧ r.partner = x)
  symm := ⟨by intro x y; exact Or.symm⟩
  loopless := ⟨by intro x h; rcases h with h | h <;> exact h.2.1 h.1⟩

theorem cycle_neighbour {n : ℕ} (hn : n = 6 ∨ n = 8) (i : Fin n) :
    ∃ j, (cycleGraph n).Adj i j := by
  rcases hn with rfl | rfl <;> fin_cases i <;> decide

namespace chargedGraph
variable {L : List (Event V)} {keep : GeoRecord V → Prop} {R : Finset V} {n : ℕ}

/-- Every cycle vertex is an endpoint of a genuinely retained charge. -/
theorem vertex_record (φ : Copy (cycleGraph n) (chargedGraph L keep R))
    (hn : n = 6 ∨ n = 8) (i : Fin n) :
    ∃ r, Sum.inr r ∈ L ∧ keep r ∧ (r.root = φ i ∨ r.partner = φ i) := by
  obtain ⟨j,hj⟩ := cycle_neighbour hn i
  rcases φ.toHom.map_rel' hj with h | h
  · obtain ⟨r,hr,hk,hx,hy⟩ := h.2.2
    exact ⟨r,hr,hk,Or.inl hx⟩
  · obtain ⟨r,hr,hk,hx,hy⟩ := h.2.2
    exact ⟨r,hr,hk,Or.inr hy⟩

theorem root_record (φ : Copy (cycleGraph n) (chargedGraph L keep R))
    (hn : n = 6 ∨ n = 8) {i : Fin n} (hi : φ i ∈ R) :
    ∃ r, Sum.inr r ∈ L ∧ keep r ∧ r.root = φ i := by
  obtain ⟨j,hj⟩ := cycle_neighbour hn i
  rcases φ.toHom.map_rel' hj with h | h
  · obtain ⟨r,hr,hk,hx,hy⟩ := h.2.2
    exact ⟨r,hr,hk,hx⟩
  · exact (h.2.1 hi).elim

/-- Removing the first charged record is legal if this cycle does not use its physical edge. -/
def tailCopy (r : GeoRecord V)
    (φ : Copy (cycleGraph n) (chargedGraph (.inr r :: L) keep R))
    (hmiss : ¬∃ i j, (cycleGraph n).Adj i j ∧ φ i = r.root ∧ φ j = r.partner) :
    Copy (cycleGraph n) (chargedGraph L keep R) where
  toHom := {
    toFun := φ
    map_rel' := by
      intro i j hij
      rcases φ.toHom.map_rel' hij with h | h
      · obtain ⟨s,hs,hk,hx,hy⟩ := h.2.2
        refine Or.inl ⟨h.1,h.2.1,s,?_,hk,hx,hy⟩
        rcases List.mem_cons.mp hs with he | he
        · cases he
          exact (hmiss ⟨i,j,hij,hx.symm,hy.symm⟩).elim
        · exact he
      · obtain ⟨s,hs,hk,hx,hy⟩ := h.2.2
        refine Or.inr ⟨h.1,h.2.1,s,?_,hk,hx,hy⟩
        rcases List.mem_cons.mp hs with he | he
        · cases he
          exact (hmiss ⟨j,i,hij.symm,hx.symm,hy.symm⟩).elim
        · exact he }
  injective' := φ.injective

end chargedGraph

namespace Run
variable {G B : SimpleGraph V} {w : SquareWeight G} {α : ℝ} {f : ℕ}
    {A C : Finset (SquareKey V)} {L : List (Event V)}

/-- All retained future charges map into the ACTUAL earlier incidence graph. -/
theorem charged_le_current (run : Run w B α f A C L) (keep : GeoRecord V → Prop)
    (R : Finset V) (a : V) (ha : ∀ r, keep r → r.anchor = a) :
    chargedGraph L keep R ≤ link (w.restrict A) a R := by
  intro x y h
  rcases h with h | h
  · obtain ⟨r,hr,hk,rfl,rfl⟩ := h.2.2
    refine Or.inl ⟨h.1,h.2.1,?_⟩
    simpa only [ha r hk] using run.charge_current hr
  · obtain ⟨r,hr,hk,rfl,rfl⟩ := h.2.2
    refine Or.inr ⟨h.1,h.2.1,?_⟩
    simpa only [ha r hk] using run.charge_current hr

/-- TRUE chronological cycle-freeness. The assumptions on `keep` are precisely
what physical label sampling and one local root-color class ensure. No cycle
bound, geometry bill, or robust-core existence oracle is assumed. -/
theorem retained_cycle_free (run : Run w B α f A C L)
    (keep : GeoRecord V → Prop) (R : Finset V) (a : V) (n : ℕ)
    (hn : n = 6 ∨ n = 8)
    (ha : ∀ r, keep r → r.anchor = a)
    (hlen : ∀ r, keep r → r.length = n)
    (hrole : ∀ r, keep r → r.root ∈ R ∧ r.partner ∉ R)
    (havoid : ∀ r s, keep r → keep s → s.root ∉ r.blocker ∧ s.partner ∉ r.blocker)
    (hindep : ∀ r s, keep r → keep s → ¬B.Adj r.root s.root) :
    ¬Nonempty (Copy (cycleGraph n) (chargedGraph L keep R)) := by
  induction run with
  | nil =>
    rintro ⟨φ⟩
    have hnpos : 0 < n := by omega
    let i : Fin n := ⟨0,hnpos⟩
    obtain ⟨r,hr,_,_⟩ := chargedGraph.vertex_record φ hn i
    simp at hr
  | @node A C L i test tail ih =>
    rintro ⟨φ⟩
    apply ih
    refine ⟨{toHom := {toFun := φ, map_rel' := ?_}, injective' := φ.injective}⟩
    intro x y hxy
    have hh := φ.toHom.map_rel' hxy
    rcases hh with h | h
    · obtain ⟨r,hr,hk,hx,hy⟩ := h.2.2
      exact Or.inl ⟨h.1,h.2.1,r,(List.mem_cons.mp hr).resolve_left (by simp),hk,hx,hy⟩
    · obtain ⟨r,hr,hk,hx,hy⟩ := h.2.2
      exact Or.inr ⟨h.1,h.2.1,r,(List.mem_cons.mp hr).resolve_left (by simp),hk,hx,hy⟩
  | @geo A C L r test tail ih =>
    rintro ⟨φ⟩
    by_cases hused : ∃ i j, (cycleGraph n).Adj i j ∧ φ i = r.root ∧ φ j = r.partner
    · by_cases hk : keep r
      · let current : Copy (cycleGraph n) (link (w.restrict A) a R) :=
          (Copy.ofLE _ _ ((Run.geo r test tail).charged_le_current keep R a ha)).comp φ
        have heq (i : Fin n) : current i = φ i := by simp [current]
        have hcycle : CycleThrough (w.restrict A) B r.anchor r.partner r.root r.length r.blocker := by
          rw [ha r hk, hlen r hk]
          refine ⟨R,current,(hrole r hk).1,(hrole r hk).2,?_,?_,?_⟩
          · simpa only [heq] using hused
          · intro i
            rw [heq]
            obtain ⟨s,hs,hks,he⟩ := chargedGraph.vertex_record φ hn i
            rcases he with he | he
            · exact he ▸ (havoid r s hk hks).1
            · exact he ▸ (havoid r s hk hks).2
          · intro i j hi hj
            simp only [heq] at hi hj ⊢
            obtain ⟨s,hs,hks,he⟩ := chargedGraph.root_record φ hn hi
            obtain ⟨t,ht,hkt,he'⟩ := chargedGraph.root_record φ hn hj
            simpa only [he,he'] using hindep s t hks hkt
        exact test.2.2.2.2.2 hcycle
      · apply ih
        refine ⟨{toHom := {toFun := φ, map_rel' := ?_}, injective' := φ.injective}⟩
        intro x y hxy
        have hh := φ.toHom.map_rel' hxy
        rcases hh with h | h
        · obtain ⟨s,hs,hks,hx,hy⟩ := h.2.2
          refine Or.inl ⟨h.1,h.2.1,s,?_,hks,hx,hy⟩
          rcases List.mem_cons.mp hs with he | he
          · cases he; exact (hk hks).elim
          · exact he
        · obtain ⟨s,hs,hks,hx,hy⟩ := h.2.2
          refine Or.inr ⟨h.1,h.2.1,s,?_,hks,hx,hy⟩
          rcases List.mem_cons.mp hs with he | he
          · cases he; exact (hk hks).elim
          · exact he
    · exact ih ⟨chargedGraph.tailCopy r φ hused⟩
end Run

end
end SquareCore
