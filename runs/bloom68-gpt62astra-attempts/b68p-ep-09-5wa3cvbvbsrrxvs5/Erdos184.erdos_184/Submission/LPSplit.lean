import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic
import Mathlib.Data.Sum.Order

/-! The lower and upper copies distinguish the two ends of an unordered edge.
Their opposite orders make a non-descending turn extend the physical interval. -/
namespace EG.LP
open SimpleGraph Finset OrderDual
noncomputable section

variable {V : Type*}

abbrev Copy (V : Type*) := Vᵒᵈ ⊕ₗ V

abbrev lower (v : V) : Copy V := Sum.inlₗ (toDual v)
abbrev upper (v : V) : Copy V := Sum.inrₗ v

def phys : Copy V → V
  | .inlₗ v => ofDual v
  | .inrₗ v => v

theorem card_copy [Fintype V] : Fintype.card (Copy V) = 2 * Fintype.card V := by
  simp [Copy, two_mul]

/-- An injectively chosen family of copies uses any physical point at most twice. -/
theorem at_most_two {I : Type*} [Fintype I] [DecidableEq V] (f : I → Copy V)
    (hf : Function.Injective f) (v : V) :
    (univ.filter fun i ↦ phys (f i) = v).card ≤ 2 := by
  classical
  refine (card_le_card_of_injOn (t := {lower v, upper v}) f ?_ hf.injOn).trans card_le_two
  intro i hi
  have h := (mem_filter.mp hi).2
  cases eq : f i with
  | inl a =>
    rw [eq] at h
    change ofDual a = v at h
    subst v; exact mem_insert_self ..
  | inr b =>
    rw [eq] at h
    change b = v at h
    subst v; exact mem_insert_of_mem (mem_singleton_self _)

variable [LinearOrder V]

/-- Each physical edge has just one lift: smaller endpoint on the lower side. -/
def split (G : SimpleGraph V) : SimpleGraph (Copy V) where
  Adj
    | .inlₗ u, .inrₗ v | .inrₗ v, .inlₗ u => ofDual u < v ∧ G.Adj (ofDual u) v
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) h <;> exact h⟩

theorem split_bipartite (G : SimpleGraph V) : (split G).IsBipartite := by
  refine ⟨Coloring.mk (fun a : Copy V ↦ (ofLex a).elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ?_⟩
  rintro (a|a) (b|b) h <;> first | exact False.elim h | exact zero_ne_one | exact one_ne_zero

theorem phys_adj {G : SimpleGraph V} {u v : Copy V} (h : (split G).Adj u v) :
    G.Adj (phys u) (phys v) := by
  rcases u with u|u <;> rcases v with v|v
  · exact h.elim
  · exact h.2
  · exact h.2.symm
  · exact h.elim

/-- The inverse to projection on edges of the split graph. -/
def liftEdge : Sym2 V → Sym2 (Copy V) :=
  Sym2.lift ⟨fun a b ↦ s(lower (min a b), upper (max a b)),
    fun a b ↦ by simp only [min_comm a b, max_comm a b]⟩

theorem project_lift (e : Sym2 V) : (liftEdge e).map phys = e := by
  induction e using Sym2.ind with | h a b =>
    change s(min a b, max a b) = s(a,b)
    rcases le_total a b with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap

theorem lift_mem {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    liftEdge e ∈ (split G).edgeSet := by
  induction e using Sym2.ind with | h a b =>
    change min a b < max a b ∧ G.Adj (min a b) (max a b)
    have hab : G.Adj a b := he
    rcases lt_or_gt_of_ne hab.ne with h|h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨h,hab⟩
    · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨h,hab.symm⟩

theorem lift_project {G : SimpleGraph V} {e : Sym2 (Copy V)} (he : e ∈ (split G).edgeSet) :
    liftEdge (e.map phys) = e := by
  induction e using Sym2.ind with | h a b =>
    rcases a with a|a <;> rcases b with b|b
    · exact he.elim
    · change s(lower (min (ofDual a) b), upper (max (ofDual a) b)) = _
      have h : ofDual a < b := he.1
      rw [min_eq_left h.le, max_eq_right h.le]; rfl
    · change s(lower (min a (ofDual b)), upper (max a (ofDual b))) = _
      have h : ofDual b < a := he.1
      rw [min_eq_right h.le, max_eq_left h.le]; exact Sym2.eq_swap
    · exact he.elim

theorem project_mem {G : SimpleGraph V} {e : Sym2 (Copy V)} (he : e ∈ (split G).edgeSet) :
    e.map phys ∈ G.edgeSet := by
  induction e using Sym2.ind with | h a b => exact phys_adj he

/-- Unlike a bipartite double cover, this split has exactly one edge above each edge. -/
def edgeEquiv (G : SimpleGraph V) : (split G).edgeSet ≃ G.edgeSet where
  toFun e := ⟨e.val.map phys, project_mem e.property⟩
  invFun q := ⟨liftEdge q.val, lift_mem q.property⟩
  left_inv e := Subtype.ext (lift_project e.property)
  right_inv q := Subtype.ext (project_lift q.val)

def interval [Fintype V] (a b : V) : Finset V :=
  univ.filter fun z ↦ a ≤ z ∧ z ≤ b ∨ b ≤ z ∧ z ≤ a

@[simp] theorem mem_interval [Fintype V] {a b z : V} :
    z ∈ interval a b ↔ a ≤ z ∧ z ≤ b ∨ b ≤ z ∧ z ≤ a := by simp [interval]

@[simp] theorem left_mem_interval [Fintype V] (a b : V) : a ∈ interval a b := by
  simpa using le_total a b

@[simp] theorem right_mem_interval [Fintype V] (a b : V) : b ∈ interval a b := by
  simpa using le_total a b

/-- A strict ascent in the copy order introduces a new extreme point in the
physical order. This uses the smaller-to-greater rule on *both* edges. -/
theorem turn_grows [Fintype V] {G : SimpleGraph V} {a b c : Copy V}
    (hab : (split G).Adj a b) (hbc : (split G).Adj b c) (hac : a < c) :
    interval (phys a) (phys b) ⊆ interval (phys b) (phys c) ∧
      phys c ∉ interval (phys a) (phys b) := by
  have extremes : (phys c < phys a ∧ phys a < phys b) ∨
      (phys b < phys a ∧ phys a < phys c) := by
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
    all_goals first | exact False.elim hab | exact False.elim hbc |
      exact Or.inl ⟨(Sum.Lex.inl_lt_inl_iff (α := Vᵒᵈ) (β := V)).mp hac, hab.1⟩ |
      exact Or.inr ⟨hab.1, (Sum.Lex.inr_lt_inr_iff (α := Vᵒᵈ) (β := V)).mp hac⟩
  constructor
  · intro z hz; rw [mem_interval] at hz ⊢; grind
  · rw [mem_interval]; grind

end
end EG.LP
