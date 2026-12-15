import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
## Finite edge sets

We work in an ambient vertex type throughout. In particular, taking subgraphs does
not change the types of vertices or of edges. `On E U` says that `E` is a simple
graph on `U` (possibly with isolated vertices).
-/

open Finset
namespace EG

abbrev ES (V : Type*) := Finset (Sym2 V)
set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] {E F : ES V} {U W : Finset V} {x y z : V}

def On (E : ES V) (U : Finset V) : Prop :=
  ∀ ⦃x y⦄, s(x,y) ∈ E → x ∈ U ∧ y ∈ U ∧ x ≠ y

def Covers (X : Finset V) (E : ES V) : Prop :=
  ∀ ⦃x y⦄, s(x,y) ∈ E → x ∈ X ∨ y ∈ X

theorem flip (h : s(x,y) ∈ E) : s(y,x) ∈ E := by rw [Sym2.eq_swap]; exact h

theorem es_ext (h : ∀ x y, s(x,y) ∈ E ↔ s(x,y) ∈ F) : E = F := by
  ext e
  induction e with | _ x y => exact h x y

theorem es_sub (h : ∀ ⦃x y⦄, s(x,y) ∈ E → s(x,y) ∈ F) : E ⊆ F := by
  intro e
  induction e with | _ x y => exact @h x y

theorem es_disj (h : ∀ ⦃x y⦄, s(x,y) ∈ E → s(x,y) ∉ F) : Disjoint E F := by
  apply disjoint_left.mpr; intro e
  induction e with | _ x y => exact @h x y

namespace On
lemma left (g : On E U) (h : s(x,y) ∈ E) : x ∈ U := (g h).1
lemma right (g : On E U) (h : s(x,y) ∈ E) : y ∈ U := (g h).2.1
lemma ne (g : On E U) (h : s(x,y) ∈ E) : x ≠ y := (g h).2.2
lemma sub (g : On E U) (h : F ⊆ E) : On F U := fun _ _ he => g (h he)
lemma mono (g : On E U) (h : U ⊆ W) : On E W :=
  fun _ _ he => ⟨h (g.left he), h (g.right he), g.ne he⟩
lemma union (g : On E U) (f : On F U) : On (E ∪ F) U :=
  fun _ _ he => (mem_union.mp he).elim (fun h => g h) (fun h => f h)
lemma disjoint (g : On E U) (f : On F W) (h : Disjoint U W) : Disjoint E F :=
  es_disj fun _ _ e e' => disjoint_left.mp h (g.left e) (f.left e')
lemma notMem (g : On E U) (h : x ∉ U) : s(x,y) ∉ E := fun he => h (g.left he)
lemma notMem' (g : On E U) (h : y ∉ U) : s(x,y) ∉ E := fun he => h (g.right he)
end On

lemma Covers.sub (g : Covers U E) (h : F ⊆ E) : Covers U F := fun _ _ he => g (h he)
lemma Covers.mono (g : Covers U E) (h : U ⊆ W) : Covers W E :=
  fun _ _ he => (g he).imp (@h _) (@h _)
lemma Covers.union (g : Covers U E) (f : Covers U F) : Covers U (E ∪ F) :=
  fun _ _ he => (mem_union.mp he).elim (fun h => g h) (fun h => f h)

def vs (E : ES V) := E.biUnion Sym2.toFinset

def nb (E : ES V) (x : V) := (vs E).filter (fun y => s(x,y) ∈ E)

def deg (E : ES V) (x : V) := (nb E x).card

def star (E : ES V) (x : V) := E.filter (fun e => x ∈ e)

def touch (E : ES V) (U : Finset V) := U.biUnion (star E)

def inside (E : ES V) (U : Finset V) := E.filter (fun e => e.toFinset ⊆ U)

def rect (U W : Finset V) : ES V := (U ×ˢ W).image (fun p => s(p.1,p.2))

lemma mem_vs : x ∈ vs E ↔ ∃ y, s(x,y) ∈ E := by
  constructor
  · intro hx
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp hx
    induction e with | _ a b =>
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl
      · exact ⟨_, he⟩
      · exact ⟨_, flip he⟩
  · rintro ⟨y, h⟩
    exact mem_biUnion.mpr ⟨_, h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩

lemma On.vs_sub (g : On E U) : vs E ⊆ U := by
  intro x hx
  obtain ⟨_,h⟩ := mem_vs.mp hx
  exact g.left h

@[simp] lemma mem_nb : y ∈ nb E x ↔ s(x,y) ∈ E :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_vs.mpr ⟨_, flip h⟩, h⟩⟩

lemma On.nb_sub (g : On E U) (x : V) : nb E x ⊆ U := fun _ he => g.right (mem_nb.mp he)
lemma On.deg_le (g : On E U) (x : V) : deg E x ≤ U.card := card_le_card (g.nb_sub x)

lemma nb_mono (h : E ⊆ F) (x : V) : nb E x ⊆ nb F x :=
  fun _ he => mem_nb.mpr (h (mem_nb.mp he))
lemma deg_mono (h : E ⊆ F) (x : V) : deg E x ≤ deg F x := card_le_card (nb_mono h x)

@[simp] lemma nb_union (E F : ES V) (x : V) : nb (E ∪ F) x = nb E x ∪ nb F x := by
  ext; simp
@[simp] lemma nb_sdiff (E F : ES V) (x : V) : nb (E \ F) x = nb E x \ nb F x := by
  ext; simp
@[simp] lemma nb_empty (x : V) : nb ∅ x = ∅ := by ext; simp
@[simp] lemma deg_empty (x : V) : deg ∅ x = 0 := by simp [deg]
lemma deg_union_le (E F : ES V) (x : V) : deg (E ∪ F) x ≤ deg E x + deg F x := by
  simp only [deg, nb_union]; exact card_union_le ..
lemma deg_sdiff (h : F ⊆ E) (x : V) : deg (E \ F) x + deg F x = deg E x := by
  simp only [deg, nb_sdiff]; exact card_sdiff_add_card_eq_card (nb_mono h _)
lemma deg_pos_iff : 0 < deg E x ↔ ∃ y, s(x,y) ∈ E := by
  simp [deg, card_pos, Finset.Nonempty]
lemma On.deg_zero (g : On E U) (h : x ∉ U) : deg E x = 0 := by
  by_contra! hn
  obtain ⟨_, he⟩ := deg_pos_iff.mp (Nat.pos_of_ne_zero hn)
  exact g.notMem h he

@[simp] lemma mem_star {e : Sym2 V} : e ∈ star E x ↔ e ∈ E ∧ x ∈ e := mem_filter
lemma star_sub (E : ES V) (x : V) : star E x ⊆ E := filter_subset ..
lemma star_eq (E : ES V) (x : V) : star E x = (nb E x).image (fun y => s(x,y)) := by
  apply es_ext; intro a b
  simp only [mem_star, Sym2.mem_iff, mem_image, mem_nb, Sym2.eq_iff]
  constructor
  · rintro ⟨h, rfl|rfl⟩
    · exact ⟨_, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, flip h, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨_,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨h, .inl rfl⟩
    · exact ⟨flip h, .inr rfl⟩

@[simp] lemma card_star (E : ES V) (x : V) : (star E x).card = deg E x := by
  rw [star_eq, card_image_iff.mpr]
  · rfl
  · exact fun _ _ _ _ h => Sym2.congr_right.mp h

@[simp] lemma mem_touch : s(x,y) ∈ touch E U ↔ s(x,y) ∈ E ∧ (x ∈ U ∨ y ∈ U) := by
  simp only [touch, mem_biUnion, mem_star, Sym2.mem_iff]
  grind
lemma touch_sub (E : ES V) (U : Finset V) : touch E U ⊆ E :=
  es_sub fun _ _ h => (mem_touch.mp h).1
lemma covers_touch (E : ES V) (U : Finset V) : Covers U (touch E U) :=
  fun _ _ h => (mem_touch.mp h).2
@[simp] lemma touch_singleton (E : ES V) (x : V) : touch E {x} = star E x := by
  simp [touch]
lemma Covers.touch_eq (g : Covers U E) : touch E U = E :=
  Subset.antisymm (touch_sub ..) (es_sub fun _ _ e => mem_touch.mpr ⟨e, g e⟩)
lemma nb_touch (E : ES V) (h : x ∈ U) : nb (touch E U) x = nb E x := by
  ext; simp [h]
lemma deg_touch (E : ES V) (h : x ∈ U) : deg (touch E U) x = deg E x := by
  simp [deg, nb_touch E h]
lemma On.sdiff_touch (g : On E U) (W : Finset V) : On (E \ touch E W) (U \ W) := by
  intro a b h
  simp only [mem_sdiff, mem_touch] at h
  have := g h.1
  simp only [mem_sdiff]; tauto

@[simp] lemma mem_inside : s(x,y) ∈ inside E U ↔ s(x,y) ∈ E ∧ x ∈ U ∧ y ∈ U := by
  simp [inside, Sym2.toFinset_mk_eq, insert_subset_iff]
lemma inside_sub (E : ES V) (U : Finset V) : inside E U ⊆ E := filter_subset ..
lemma On.inside (g : On E U) (W : Finset V) : On (EG.inside E W) W := by
  intro x y h
  obtain ⟨he,hx,hy⟩ := mem_inside.mp h
  exact ⟨hx,hy,g.ne he⟩

@[simp] lemma mem_rect : s(x,y) ∈ rect U W ↔ x ∈ U ∧ y ∈ W ∨ y ∈ U ∧ x ∈ W := by
  simp only [rect, mem_image, Prod.exists, mem_product, Sym2.eq_iff]
  grind
lemma card_rect_le (U W : Finset V) : (rect U W).card ≤ U.card * W.card := by
  rw [← card_product]; exact card_image_le
lemma card_rect (h : Disjoint U W) : (rect U W).card = U.card * W.card := by
  rw [rect, card_image_iff.mpr, card_product]
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hp' h'
  rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact (disjoint_left.mp h (mem_product.mp hp).1 (mem_product.mp hp').2).elim

lemma On.card (g : On E U) : E.card ≤ U.card * U.card := by
  apply le_trans _ (card_rect_le U U)
  exact card_le_card (es_sub fun _ _ h => mem_rect.mpr (.inl ⟨g.left h, g.right h⟩))
lemma On.card_touch (g : On E U) (W : Finset V) : (touch E W).card ≤ W.card * U.card := by
  apply le_trans _ (card_rect_le W U)
  refine card_le_card (es_sub fun x y h => mem_rect.mpr ?_)
  obtain ⟨he,hx|hy⟩ := mem_touch.mp h
  · exact .inl ⟨hx,g.right he⟩
  · exact .inr ⟨hy,g.left he⟩

lemma card_touch_le (E : ES V) (U : Finset V) : (touch E U).card ≤ ∑ x ∈ U, deg E x := by
  simpa [touch] using (card_biUnion_le (s := U) (t := star E))

lemma sum_deg_le (E : ES V) (U : Finset V) : ∑ x ∈ U, deg E x ≤ 2 * E.card := by
  have co : ∀ (s : Finset V), ∑ x ∈ U, (if x ∈ s then 1 else 0 : ℕ) ≤ s.card := by
    intro s
    rw [← sum_filter, sum_const_nat (m := 1) fun _ _ => rfl, Nat.mul_one]
    exact card_le_card fun _ h => (mem_filter.mp h).2
  have d (x : V) : deg E x = ∑ e ∈ E, if x ∈ e.toFinset then 1 else 0 := by
    rw [← sum_filter, sum_const_nat (m := 1) fun _ _ => rfl, Nat.mul_one, ← card_star]
    congr 1; ext; simp
  simp_rw [d]
  rw [sum_comm, Nat.mul_comm]
  refine le_trans (sum_le_sum fun e _ => (co e.toFinset).trans ?_) (le_of_eq (sum_const_nat
    (m := 2) (s := E) (f := fun _ => 2) fun _ _ => rfl))
  rw [Sym2.card_toFinset]; split <;> omega

lemma On.card_le_of_deg (g : On E U) {k : ℕ} (h : ∀ x ∈ U, deg E x ≤ k) :
    E.card ≤ U.card * k := by
  have hc : Covers U E := fun _ _ he => .inl (g.left he)
  calc
    _ = (touch E U).card := by rw [hc.touch_eq]
    _ ≤ _ := card_touch_le ..
    _ ≤ ∑ _x ∈ U, k := sum_le_sum h
    _ = _ := sum_const_nat fun _ _ => rfl

end EG
