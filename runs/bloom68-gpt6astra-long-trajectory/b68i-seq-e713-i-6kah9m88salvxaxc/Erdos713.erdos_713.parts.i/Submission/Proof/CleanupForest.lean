import Submission.Proof.SubdivisionBasic
import Mathlib.Data.Fintype.Option

/-! # Globally injective pendant-forest extension
A `ForestPlan` is literal parent-before-child data: each `snoc` adds one new
vertex and one edge to an already present parent. Arbitrarily many pendant
trees may be rooted at any core vertices. Every extension step avoids the
range of the ENTIRE current map, not just the parent's shore.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype
namespace Cleanup
universe u v

/-- Vertex carrier after `m` successive single-vertex attachments. -/
def ForestVertex (β : Type u) (m : ℕ) : Type u :=
  Nat.rec β (fun _ X => Option X) m

instance forestVertexFintype {β : Type u} [Fintype β] (m : ℕ) :
    Fintype (ForestVertex β m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype β)
  | succ m ih => exact @instFintypeOption _ ih

@[simp] lemma card_forestVertex {β : Type u} [Fintype β] (m : ℕ) :
    Fintype.card (ForestVertex β m) = Fintype.card β + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Fintype.card (Option (ForestVertex β m)) = _
    rw [Fintype.card_option, ih, Nat.add_assoc]

/-- A finite rooted pendant forest, given in parent-before-child order. -/
inductive ForestPlan (β : Type u) : ℕ → Type u
  | nil : ForestPlan β 0
  | snoc {m : ℕ} (plan : ForestPlan β m) (parent : ForestVertex β m) :
      ForestPlan β (m + 1)

/-- Add exactly one pendant edge, leaving every pre-existing edge unchanged. -/
def attachLeaf {β : Type u} (H : SimpleGraph β) (p : β) : SimpleGraph (Option β) where
  Adj x y := match x, y with
    | some x, some y => H.Adj x y
    | some x, none => x = p
    | none, some y => p = y
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

/-- The actual graph specified by a core and a literal pendant plan. -/
noncomputable def forestGraph {β : Type u} (H : SimpleGraph β) {m : ℕ}
    (P : ForestPlan β m) : SimpleGraph (ForestVertex β m) := by
  induction P with
  | nil => exact H
  | snoc P p ih => exact attachLeaf ih p

/-- The construction cannot introduce isolates when its core has none. -/
lemma forestGraph_no_isolates {β : Type u} (H : SimpleGraph β)
    (hH : ∀ x, ∃ y, H.Adj x y) {m : ℕ} (P : ForestPlan β m) :
    ∀ x, ∃ y, (forestGraph H P).Adj x y := by
  induction P with
  | nil => exact hH
  | snoc P p ih =>
    intro x
    cases x with
    | none => exact ⟨some p, rfl⟩
    | some x =>
      obtain ⟨y, hy⟩ := ih x
      exact ⟨some y, hy⟩

/-- The named original core vertices inside the extended carrier. -/
def coreVertex {β : Type u} (m : ℕ) : β → ForestVertex β m :=
  Nat.rec (motive := fun j => β → ForestVertex β j) (fun x => x)
    (fun _ f x => some (f x)) m

lemma coreVertex_injective {β : Type u} (m : ℕ) :
    Function.Injective (@coreVertex β m) := by
  induction m with
  | zero => exact Function.injective_id
  | succ m ih => exact (Option.some_injective _).comp ih

/-- True names the prescribed branch shore; each new leaf is assigned the
opposite shore of its actual parent. No independently supplied shore map is
assumed for the pendant vertices. -/
noncomputable def forestSide {β : Type u} (s : β → Bool) {m : ℕ}
    (P : ForestPlan β m) : ForestVertex β m → Bool := by
  induction P with
  | nil => exact s
  | snoc P p ih =>
    exact fun x => match x with
      | none => !(ih p)
      | some y => ih y

@[simp] lemma forestSide_core {β : Type u} (s : β → Bool) {m : ℕ}
    (P : ForestPlan β m) (x : β) : forestSide s P (coreVertex m x) = s x := by
  induction P with
  | nil => rfl
  | snoc P p ih => exact ih

/-- One ordinary injective map and its named-shore condition. -/
def Respects {β : Type u} {α : Type v} (s : β → Bool) (U V : Set α)
    (f : β → α) : Prop := ∀ x, f x ∈ if s x then U else V

/-- Choose an actual neighbor outside the GLOBAL used set, allowing every
already embedded vertex, from both shores, to count against the budget. -/
lemma fresh_neighbor {β : Type u} {α : Type v} [Fintype β] [Fintype α]
    (G : SimpleGraph α) (f : β → α) (v : α)
    (hdeg : Fintype.card β < Nat.card (G.neighborSet v)) :
    ∃ w, G.Adj v w ∧ ∀ x, w ≠ f x := by
  classical
  have hc : (univ.image f).card < (G.neighborFinset v).card := by
    apply (card_image_le.trans (by simp : (univ : Finset β).card ≤ Fintype.card β)).trans_lt
    simpa only [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree,
      G.card_neighborFinset_eq_degree] using hdeg
  obtain ⟨w, hw, hnew⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨w, (G.mem_neighborFinset v w).mp hw, ?_⟩
  intro x hx
  exact hnew (mem_image.mpr ⟨x, mem_univ _, hx.symm⟩)

/-- Concrete one-leaf constructor. `hnew` excludes all previous images,
including images on the other source shore. Extra host edges are allowed. -/
def appendCopy {β : Type u} {α : Type v} {H : SimpleGraph β} {G : SimpleGraph α}
    (f : H.Copy G) (p : β) (w : α) (hwp : G.Adj (f p) w)
    (hnew : ∀ x, w ≠ f x) : (attachLeaf H p).Copy G where
  toHom := {
    toFun := fun x => match x with
      | none => w
      | some y => f y
    map_rel' := by
      intro x y h
      cases x with
      | none => cases y with
        | none => exact h.elim
        | some y => change p = y at h; subst y; exact hwp.symm
      | some x => cases y with
        | none => change x = p at h; subst x; exact hwp
        | some y => exact f.toHom.map_adj h }
  injective' := by
    intro x y h
    cases x with
    | none => cases y with
      | none => rfl
      | some y => exact (hnew y h).elim
    | some x => cases y with
      | none => exact (hnew x h.symm).elim
      | some y => exact congrArg some (f.injective h)

@[simp] lemma appendCopy_some {β : Type u} {α : Type v}
    {H : SimpleGraph β} {G : SimpleGraph α}
    (f : H.Copy G) (p : β) (w : α) (hwp : G.Adj (f p) w) (hnew : ∀ x, w ≠ f x)
    (x : β) : appendCopy f p w hwp hnew (some x) = f x := rfl

@[simp] lemma appendCopy_none {β : Type u} {α : Type v}
    {H : SimpleGraph β} {G : SimpleGraph α}
    (f : H.Copy G) (p : β) (w : α) (hwp : G.Adj (f p) w) (hnew : ∀ x, w ≠ f x) :
    appendCopy f p w hwp hnew none = w := rfl

/-- Generic globally injective extension of a prescribed-shore core copy.
Only the NONISOLATED host core needs high degree. The input copy's exact
core map is retained; shores of all new vertices follow actual adjacencies. -/
theorem extend_pendant_forest {β : Type u} {α : Type v} [Fintype β] [Fintype α]
    (H : SimpleGraph β) {m : ℕ} (P : ForestPlan β m)
    (G : SimpleGraph α) (U V : Set α) (hUV : G.IsBipartiteWith U V)
    (s : β → Bool) (f : H.Copy G)
    (hfs : Respects s U V f) (hcore : ∀ x, f x ∈ G.support)
    (hmin : ∀ v ∈ G.support, Fintype.card β + m ≤ Nat.card (G.neighborSet v)) :
    ∃ g : (forestGraph H P).Copy G,
      (∀ x, g (coreVertex m x) = f x) ∧
      (∀ x, g x ∈ G.support) ∧ Respects (forestSide s P) U V g := by
  classical
  induction P with
  | nil => exact ⟨f, fun _ => rfl, hcore, hfs⟩
  | @snoc m P p ih =>
    obtain ⟨g, hgcore, hgsupp, hgshore⟩ := ih (fun v hv => (by omega :
      Fintype.card β + m ≤ Fintype.card β + (m+1)).trans (hmin v hv))
    have hd : Fintype.card (ForestVertex β m) < Nat.card (G.neighborSet (g p)) := by
      rw [card_forestVertex]
      have := hmin (g p) (hgsupp p)
      omega
    obtain ⟨w, hwp, hnew⟩ := fresh_neighbor G g (g p) hd
    let g' := appendCopy g p w hwp hnew
    refine ⟨g', ?_, ?_, ?_⟩
    · intro x
      exact hgcore x
    · intro x
      cases x with
      | none => exact (G.degree_pos_iff_mem_support w).mp hwp.degree_pos_right
      | some x => exact hgsupp x
    · intro x
      cases x with
      | some x => exact hgshore x
      | none =>
        have hp := hgshore p
        change w ∈ if !(forestSide s P p) then U else V
        cases hs : forestSide s P p <;> simp only [hs, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, if_false, if_true] at hp ⊢
        · exact hUV.symm.mem_of_mem_adj hp hwp
        · exact hUV.mem_of_mem_adj hp hwp

end Cleanup
