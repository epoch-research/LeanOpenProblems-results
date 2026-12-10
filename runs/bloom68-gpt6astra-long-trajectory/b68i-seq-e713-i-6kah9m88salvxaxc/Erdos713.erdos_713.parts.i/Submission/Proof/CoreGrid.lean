import Submission.Proof.CoreDegrees
import Mathlib.Data.Fin.Tuple.Embedding

/-! Physical fresh 3×3 grids at EITHER center orientation of every supported
edge. The cycle cells are never assumed to be retained weighted squares. -/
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

/-- The 3×3 grid: 0 is the center and 1,…,8 run cyclically around the
perimeter; the four spokes go to 1,3,5,7. In row order it is
`2 3 4 / 1 0 5 / 8 7 6`. -/
def grid3 : SimpleGraph (Fin 9) where
  Adj i j := (i = 0 ∧ j ∈ ({1,3,5,7} : Finset (Fin 9))) ∨
    (j = 0 ∧ i ∈ ({1,3,5,7} : Finset (Fin 9))) ∨
    ∃ x y : Fin 8, i = x.succ ∧ j = y.succ ∧ (cycleGraph 8).Adj x y
  symm := ⟨by
    intro i j h
    rcases h with h | h | ⟨x,y,hx,hy,hxy⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨y,x,hy,hx,hxy.symm⟩)⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨x,y,hx,hy,hxy⟩
    · simp at h
    · simp at h
    · have he := Fin.succ_inj.mp (hx.symm.trans hy)
      subst y
      exact (cycleGraph 8).irrefl hxy⟩

def rotate8 (i : Fin 8) : Copy (cycleGraph 8) (cycleGraph 8) where
  toHom := {
    toFun := fun j => i+j
    map_rel' := by
      have h : ∀ i x y : Fin 8, (cycleGraph 8).Adj x y → (cycleGraph 8).Adj (i+x) (i+y) := by decide
      exact h i }
  injective' := by
    have h : ∀ i : Fin 8, Function.Injective (fun j : Fin 8 => i+j) := by decide
    exact h i

@[simp] theorem rotate8_apply (i j : Fin 8) : rotate8 i j = i+j := rfl

namespace link
variable {G : SimpleGraph V} (v : SquareWeight G) {a : V} {R : Finset V} {x y : V}

theorem next_not (h : (link v a R).Adj x y) (hx : x ∈ R) : y ∉ R := by
  rcases h with h | h
  · exact h.2.1
  · exact (h.2.1 hx).elim

theorem next_root (h : (link v a R).Adj x y) (hx : x ∉ R) : y ∈ R := by
  rcases h with h | h
  · exact (hx h.1).elim
  · exact h.1

theorem supported (h : (link v a R).Adj x y) : (supportedGraph v).Adj x y := by
  rcases h with h | h
  · have hq := v.q_le_edgeLoad y a x
    have he : 0 < v.edgeLoad s(y,x) := by
      rw [show s(y,a) = s(a,y) from Sym2.eq_swap] at hq
      exact h.2.2.trans_le hq
    simpa only [supportedGraph,Sym2.eq_swap] using he
  · have hq := v.q_le_edgeLoad x a y
    rw [show s(x,a) = s(a,x) from Sym2.eq_swap] at hq
    exact h.2.2.trans_le hq

theorem root_supported (h : (link v a R).Adj x y) (hx : x ∈ R) :
    (supportedGraph v).Adj a x := by
  rcases h with h | h
  · exact h.2.2.trans_le (v.q_le_edgeLoad a y x)
  · exact (h.2.1 hx).elim

theorem avoids_anchor (h : (link v a R).Adj x y) : x ≠ a ∧ y ≠ a := by
  rcases h with h | h
  · have hw := (isWedge_mk G a y x).mp (Actual.positive_q_actual v h.2.2)
    exact ⟨hw.2.1.ne.symm,hw.1.symm⟩
  · have hw := (isWedge_mk G a x y).mp (Actual.positive_q_actual v h.2.2)
    exact ⟨hw.1.symm,hw.2.1.ne.symm⟩
end link

/-- Seven fresh vertices, with one global physical injection into the current
supported-edge graph. Both specified vertices retain their physical labels. -/
def FreshGrid {G : SimpleGraph V} (v : SquareWeight G) (a u : V) (U : Finset V) : Prop :=
  ∃ φ : Copy grid3 (supportedGraph v), φ 0 = a ∧ φ 1 = u ∧
    ∀ i : Fin 9, i ≠ 0 → i ≠ 1 → φ i ∉ U

/-- The C8-to-grid construction only uses supported physical edges. -/
theorem fresh_grid_of_cycle {G B : SimpleGraph V} (v : SquareWeight G) (a c u : V) (U : Finset V)
    (hc : CycleThrough v B a c u 8 (U \ {a,u})) : FreshGrid v a u U := by
  obtain ⟨R,φ,huR,hcR,⟨i,j,hij,hi,hj⟩,havoid,hind⟩ := hc
  let ψ := φ.comp (rotate8 i)
  have hψ0 : ψ 0 = u := by simpa only [ψ,Copy.comp_apply,rotate8_apply,add_zero] using hi
  have hψavoid (j : Fin 8) : ψ j ∉ U \ {a,u} := havoid (i+j)
  have hadj {j k : Fin 8} (hjk : (cycleGraph 8).Adj j k) : (link v a R).Adj (ψ j) (ψ k) :=
    ψ.toHom.map_rel' hjk
  have hroot0 : ψ 0 ∈ R := hψ0 ▸ huR
  have hn1 := link.next_not v (hadj (show (cycleGraph 8).Adj 0 1 by decide)) hroot0
  have hr2 := link.next_root v (hadj (show (cycleGraph 8).Adj 1 2 by decide)) hn1
  have hn3 := link.next_not v (hadj (show (cycleGraph 8).Adj 2 3 by decide)) hr2
  have hr4 := link.next_root v (hadj (show (cycleGraph 8).Adj 3 4 by decide)) hn3
  have hn5 := link.next_not v (hadj (show (cycleGraph 8).Adj 4 5 by decide)) hr4
  have hr6 := link.next_root v (hadj (show (cycleGraph 8).Adj 5 6 by decide)) hn5
  have hne (j : Fin 8) : ψ j ≠ a := by
    obtain ⟨k,hk⟩ := cycle_neighbour (Or.inr rfl) j
    exact (link.avoids_anchor v (hadj hk)).1
  have hc0 := link.root_supported v (hadj (show (cycleGraph 8).Adj 0 1 by decide)) hroot0
  have hc2 := link.root_supported v (hadj (show (cycleGraph 8).Adj 2 3 by decide)) hr2
  have hc4 := link.root_supported v (hadj (show (cycleGraph 8).Adj 4 5 by decide)) hr4
  have hc6 := link.root_supported v (hadj (show (cycleGraph 8).Adj 6 7 by decide)) hr6
  let F : Fin 9 → V := Fin.cons a ψ
  have hinj : Function.Injective F := Fin.cons_injective_of_injective
    (by rintro ⟨j,hj⟩; exact hne j hj) ψ.injective
  let grid : Copy grid3 (supportedGraph v) := {
    toHom := {
      toFun := F
      map_rel' := by
        intro x y hxy
        rcases hxy with ⟨rfl,hy⟩ | ⟨rfl,hx⟩ | ⟨x,y,rfl,rfl,hxy⟩
        · simp only [mem_insert,mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact hc0
          · exact hc2
          · exact hc4
          · exact hc6
        · simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hc0.symm
          · exact hc2.symm
          · exact hc4.symm
          · exact hc6.symm
        · exact link.supported v (hadj hxy) }
    injective' := hinj }
  refine ⟨grid,rfl,?_,?_⟩
  · exact hψ0
  · intro x hx0 hx1 hxU
    cases x using Fin.cases with
    | zero => exact hx0 rfl
    | succ k =>
      have hk0 : k ≠ 0 := by intro h; subst k; exact hx1 rfl
      have hku : ψ k ≠ u := by
        intro h
        exact hk0 (ψ.injective (h.trans hψ0.symm))
      apply hψavoid k
      exact mem_sdiff.mpr ⟨hxU,by simpa only [mem_insert,mem_singleton,not_or] using And.intro (hne k) hku⟩

/-- Fresh 3×3 grid at EVERY supported edge, with either endpoint chosen as
center. The degree hypothesis is the previously derived BOTH-role degree. -/
theorem terminal_fresh_grid {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R : ℝ} {a0 : Sym2 V → ℝ} {A : Finset (SquareKey V)} {f : ℕ}
    (I : Input G B w t D k σ θ d a0)
    (hA : A ⊆ midMask G B t R (high (Fintype.card V)))
    (term : NumericalTerminal w alpha A) (rob : Robust (w.restrict A) B f)
    (hwide : (f:ℝ)+30 < (alpha*θ/k)*(Fintype.card V : ℝ)^xi)
    {a u : V} (he : (supportedGraph (w.restrict A)).Adj a u)
    (U : Finset V) (haU : a ∈ U) (huU : u ∈ U) (hU : U.card ≤ f-10) :
    FreshGrid (w.restrict A) a u U := by
  have hdeg := terminal_local_power_degree I hA term he
  have hUsmall : (U.card : ℝ) ≤ f := by exact_mod_cast hU.trans (Nat.sub_le _ _)
  have hcard : U.card < ((rootGraph (w.restrict A) u).neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]
    have hh : (U.card : ℝ) < ((rootGraph (w.restrict A) u).degree a : ℝ) := by linarith
    exact_mod_cast hh
  obtain ⟨c,hc,hcU⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hq : 0 < (w.restrict A).q s(a,c) u := (rootGraph (w.restrict A) u).mem_neighborFinset a c |>.mp hc
  have hF : (U \ {a,u}).card ≤ f := (card_le_card sdiff_subset).trans (hU.trans (Nat.sub_le _ _))
  have hcycle : CycleThrough (w.restrict A) B a c u 8 (U \ {a,u}) :=
    rob a c u hq true (U \ {a,u}) hF (by simp) (by intro h; exact hcU (mem_sdiff.mp h).1) (by simp)
  exact fresh_grid_of_cycle (w.restrict A) a c u U hcycle

end
end SquareCore
