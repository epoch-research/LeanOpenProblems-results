import FormalConjecturesUtil

/-!
# Balance certificates for arbitrary-length anchored subdivisions

An endpoint allocation assigns mass one to the ends of each edge, with roots
represented by `none`. If all nonroot vertices receive mass `ρ`, its incidence
relation is balanced. Replacing every edge by a path of length `k + 1` and adding
one rooted edge at each old nonroot preserves such an allocation, at density
`((k + 1) * ρ + 1) / (k * ρ + 1)`.
-/

open Finset
open scoped BigOperators Classical

namespace Erdos571.AnchoredBalance

def density (ρ : ℚ) (k : ℕ) : ℚ :=
  ((k + 1 : ℕ) * ρ + 1) / (k * ρ + 1)

def pathWeight (ρ : ℚ) (k : ℕ) (w₀ : ℚ) (i : Fin (k + 1)) : ℚ :=
  (w₀ + (i : ℕ) * ρ) / (k * ρ + 1)

lemma denominator_pos {ρ : ℚ} (hρ : 0 ≤ ρ) (k : ℕ) :
    0 < (k : ℚ) * ρ + 1 := by positivity

lemma pathWeight_nonneg {ρ w₀ : ℚ} (hρ : 0 ≤ ρ) (hw₀ : 0 ≤ w₀)
    (k : ℕ) (i : Fin (k + 1)) : 0 ≤ pathWeight ρ k w₀ i := by
  unfold pathWeight
  positivity

lemma pathWeight_le_one {ρ w₀ : ℚ} (hρ : 0 ≤ ρ) (hw₀ : w₀ ≤ 1)
    (k : ℕ) (i : Fin (k + 1)) : pathWeight ρ k w₀ i ≤ 1 := by
  unfold pathWeight
  apply (div_le_one (denominator_pos hρ k)).mpr
  have hi : (i.val : ℚ) ≤ k := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  nlinarith [mul_le_mul_of_nonneg_right hi hρ]

lemma density_eq {ρ : ℚ} (hρ : 0 ≤ ρ) (k : ℕ) :
    density ρ k = 1 + ρ / ((k : ℚ) * ρ + 1) := by
  unfold density
  push_cast
  field_simp
  ring

@[simp] lemma pathWeight_zero (ρ w₀ : ℚ) (k : ℕ) :
    pathWeight ρ k w₀ 0 = w₀ / ((k : ℚ) * ρ + 1) := by
  simp [pathWeight]

lemma pathWeight_last {ρ : ℚ} (hρ : 0 ≤ ρ) (w₀ : ℚ) (k : ℕ) :
    1 - pathWeight ρ k w₀ (Fin.last k) =
      (1 - w₀) / ((k : ℚ) * ρ + 1) := by
  have hd := ne_of_gt (denominator_pos hρ k)
  simp only [pathWeight, Fin.val_last]
  field_simp
  ring

lemma pathWeight_step {ρ : ℚ} (hρ : 0 ≤ ρ) (w₀ : ℚ)
    (k : ℕ) (i : Fin k) :
    (1 - pathWeight ρ k w₀ i.castSucc) + pathWeight ρ k w₀ i.succ =
      density ρ k := by
  rw [density_eq hρ]
  simp only [pathWeight, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

structure Allocation {A E : Type*} [Fintype E] [DecidableEq A]
    (left right : E → Option A) (ρ : ℚ) where
  weight : E → ℚ
  nonneg : ∀ e, 0 ≤ weight e
  le_one : ∀ e, weight e ≤ 1
  left_none : ∀ e, left e = none → weight e = 0
  right_none : ∀ e, right e = none → weight e = 1
  row : ∀ a, ∑ e, ((if left e = some a then weight e else 0) +
    (if right e = some a then 1 - weight e else 0)) = ρ

abbrev Vertex (A E : Type*) (k : ℕ) := A ⊕ (E × Fin k)
abbrev Edge (A E : Type*) (k : ℕ) := (E × Fin (k + 1)) ⊕ A

def left {A E : Type*} (k : ℕ) (old : E → Option A) :
    Edge A E k → Option (Vertex A E k)
  | .inl (e, i) => Fin.cases ((old e).map Sum.inl)
      (fun j => some (.inr (e, j))) i
  | .inr a => some (.inl a)

def right {A E : Type*} (k : ℕ) (old : E → Option A) :
    Edge A E k → Option (Vertex A E k)
  | .inl (e, i) => Fin.lastCases ((old e).map Sum.inl)
      (fun j => some (.inr (e, j))) i
  | .inr _ => none

def weight {A E : Type*} (ρ : ℚ) (k : ℕ) (old : E → ℚ) : Edge A E k → ℚ
  | .inl (e, i) => pathWeight ρ k (old e) i
  | .inr _ => 1

@[simp] lemma map_inl_eq_some_inl {A B : Type*} (o : Option A) (a : A) :
    o.map (Sum.inl : A → A ⊕ B) = some (.inl a) ↔ o = some a := by
  cases o <;> simp

@[simp] lemma map_inl_ne_some_inr {A B : Type*} (o : Option A) (b : B) :
    o.map (Sum.inl : A → A ⊕ B) ≠ some (.inr b) := by
  cases o <;> simp

lemma left_old_row {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (k : ℕ) (ρ : ℚ) (old : E → Option A) (w : E → ℚ) (a : A) :
    (∑ e : Edge A E k, if left k old e = some (.inl a) then weight ρ k w e else 0) =
      1 + (∑ e, if old e = some a then w e else 0) / ((k : ℚ) * ρ + 1) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, left, weight,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    map_inl_eq_some_inl, Option.some.injEq, Sum.inl.injEq,
    Sum.inr_ne_inl, pathWeight_zero, ite_false, Finset.sum_const_zero, add_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have he (e : E) : (if old e = some a then w e / ((k : ℚ) * ρ + 1) else 0) =
      (if old e = some a then w e else 0) / ((k : ℚ) * ρ + 1) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_div]
  ring

lemma right_old_row {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (k : ℕ) {ρ : ℚ} (hρ : 0 ≤ ρ) (old : E → Option A) (w : E → ℚ) (a : A) :
    (∑ e : Edge A E k, if right k old e = some (.inl a) then 1 - weight ρ k w e else 0) =
      (∑ e, if old e = some a then 1 - w e else 0) / ((k : ℚ) * ρ + 1) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, right, weight,
    Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
    map_inl_eq_some_inl, Option.some.injEq, reduceCtorEq,
    Sum.inr_ne_inl, pathWeight_last hρ, ite_false, Finset.sum_const_zero, zero_add, add_zero]
  have he (e : E) : (if old e = some a then (1 - w e) / ((k : ℚ) * ρ + 1) else 0) =
      (if old e = some a then 1 - w e else 0) / ((k : ℚ) * ρ + 1) := by
    split_ifs <;> simp
  simp_rw [he]
  exact (Finset.sum_div ..).symm

lemma left_new_row {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (k : ℕ) (ρ : ℚ) (old : E → Option A) (w : E → ℚ) (e₀ : E) (j : Fin k) :
    (∑ e : Edge A E k, if left k old e = some (.inr (e₀, j)) then weight ρ k w e else 0) =
      pathWeight ρ k (w e₀) j.succ := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, left, weight,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, map_inl_ne_some_inr,
    Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, Sum.inl_ne_inr,
    ite_false, Finset.sum_const_zero, zero_add, add_zero]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma right_new_row {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    (k : ℕ) (ρ : ℚ) (old : E → Option A) (w : E → ℚ) (e₀ : E) (j : Fin k) :
    (∑ e : Edge A E k, if right k old e = some (.inr (e₀, j)) then 1 - weight ρ k w e else 0) =
      1 - pathWeight ρ k (w e₀) j.castSucc := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, right, weight,
    Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
    map_inl_ne_some_inr, Option.some.injEq, reduceCtorEq,
    Sum.inr.injEq, Prod.mk.injEq, ite_false, Finset.sum_const_zero, add_zero]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

noncomputable def Allocation.anchored {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A] [DecidableEq E]
    {l r : E → Option A} {ρ : ℚ} (alloc : Allocation l r ρ)
    (hρ : 0 ≤ ρ) (k : ℕ) : Allocation (left k l) (right k r) (density ρ k) where
  weight := Erdos571.AnchoredBalance.weight ρ k alloc.weight
  nonneg := by
    intro e
    rcases e with ⟨e, i⟩ | a
    · exact pathWeight_nonneg hρ (alloc.nonneg e) k i
    · exact zero_le_one
  le_one := by
    intro e
    rcases e with ⟨e, i⟩ | a
    · exact pathWeight_le_one hρ (alloc.le_one e) k i
    · exact le_rfl
  left_none := by
    intro e he
    rcases e with ⟨e, i⟩ | a
    · induction i using Fin.cases with
      | zero =>
        have he' : l e = none := by simpa [left] using he
        simp [Erdos571.AnchoredBalance.weight, alloc.left_none e he']
      | succ i => simp [left] at he
    · simp [left] at he
  right_none := by
    intro e he
    rcases e with ⟨e, i⟩ | a
    · induction i using Fin.lastCases with
      | last =>
        have he' : r e = none := by simpa [right] using he
        have hh := pathWeight_last hρ (alloc.weight e) k
        rw [alloc.right_none e he', sub_self, zero_div] at hh
        change pathWeight ρ k (alloc.weight e) (Fin.last k) = 1
        rw [alloc.right_none e he']
        linarith
      | cast i => simp [right] at he
    · rfl
  row := by
    intro a
    rw [Finset.sum_add_distrib]
    rcases a with a | ⟨e, i⟩
    · rw [left_old_row (A := A) (E := E) k ρ l alloc.weight a,
        right_old_row (A := A) (E := E) k hρ r alloc.weight a]
      rw [add_assoc, ← add_div, ← Finset.sum_add_distrib, alloc.row a]
      exact (density_eq hρ k).symm
    · rw [left_new_row (A := A) (E := E) k ρ l alloc.weight e i,
        right_new_row (A := A) (E := E) k ρ r alloc.weight e i]
      rw [add_comm]
      exact pathWeight_step hρ (alloc.weight e) k i

def Incidence {A E : Type*} (l r : E → Option A) (a : A) (e : E) : Prop :=
  l e = some a ∨ r e = some a

lemma endpoint_sum_le {A : Type*} [DecidableEq A] (o : Option A)
    {w : ℚ} (hw : 0 ≤ w) (S : Finset A) :
    (∑ a ∈ S, if o = some a then w else 0) ≤ w := by
  cases o with
  | none => simpa using hw
  | some a =>
    by_cases ha : a ∈ S <;> simp [ha, hw]

theorem Allocation.balanced {A E : Type*} [Fintype E] [DecidableEq A]
    {l r : E → Option A} {ρ : ℚ} (alloc : Allocation l r ρ) (S : Finset A) :
    ρ * S.card ≤ ((Finset.univ.filter (fun e => ∃ a ∈ S, Incidence l r a e)).card : ℚ) := by
  let N := Finset.univ.filter (fun e => ∃ a ∈ S, Incidence l r a e)
  have he (e : E) :
      (∑ a ∈ S, ((if l e = some a then alloc.weight e else 0) +
        (if r e = some a then 1 - alloc.weight e else 0))) ≤
          if e ∈ N then (1 : ℚ) else 0 := by
    by_cases hn : e ∈ N
    · rw [if_pos hn, Finset.sum_add_distrib]
      have hl := endpoint_sum_le (l e) (alloc.nonneg e) S
      have hr := endpoint_sum_le (r e) (sub_nonneg.mpr (alloc.le_one e)) S
      linarith
    · rw [if_neg hn]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro a ha
      have hl : l e ≠ some a := by
        intro h
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e, a, ha, Or.inl h⟩)
      have hr : r e ≠ some a := by
        intro h
        exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ e, a, ha, Or.inr h⟩)
      simp [hl, hr]
  calc
    ρ * S.card = ∑ a ∈ S, ρ := by simp [mul_comm]
    _ = ∑ a ∈ S, ∑ e, ((if l e = some a then alloc.weight e else 0) +
        (if r e = some a then 1 - alloc.weight e else 0)) := by
      simp only [alloc.row]
    _ = ∑ e, ∑ a ∈ S, ((if l e = some a then alloc.weight e else 0) +
        (if r e = some a then 1 - alloc.weight e else 0)) := Finset.sum_comm
    _ ≤ ∑ e, if e ∈ N then (1 : ℚ) else 0 := Finset.sum_le_sum (fun e _ => he e)
    _ = (N.card : ℚ) := by simp

theorem Allocation.anchored_balanced {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] [DecidableEq E] {l r : E → Option A} {ρ : ℚ}
    (alloc : Allocation l r ρ) (hρ : 0 ≤ ρ) (k : ℕ) (S : Finset (Vertex A E k)) :
    density ρ k * S.card ≤
      ((Finset.univ.filter (fun e => ∃ a ∈ S,
        Incidence (left k l) (right k r) a e)).card : ℚ) :=
  (alloc.anchored hρ k).balanced S

lemma Allocation.card_mass {A E : Type*} [Fintype A] [Fintype E] [DecidableEq A]
    {l r : E → Option A} {ρ : ℚ} (alloc : Allocation l r ρ) :
    ρ * Fintype.card A = (Fintype.card E : ℚ) := by
  have hl (e : E) : (∑ a, if l e = some a then alloc.weight e else 0) = alloc.weight e := by
    cases he : l e with
    | none => simp [alloc.left_none e he]
    | some a => simp
  have hr (e : E) : (∑ a, if r e = some a then 1 - alloc.weight e else 0) = 1 - alloc.weight e := by
    cases he : r e with
    | none => simp [alloc.right_none e he]
    | some a => simp
  calc
    ρ * Fintype.card A = ∑ a : A, ρ := by simp [mul_comm]
    _ = ∑ a : A, ∑ e, ((if l e = some a then alloc.weight e else 0) +
        (if r e = some a then 1 - alloc.weight e else 0)) := by simp only [alloc.row]
    _ = ∑ e, ∑ a : A, ((if l e = some a then alloc.weight e else 0) +
        (if r e = some a then 1 - alloc.weight e else 0)) := Finset.sum_comm
    _ = ∑ _e : E, (1 : ℚ) := by simp [Finset.sum_add_distrib, hl, hr]
    _ = (Fintype.card E : ℚ) := by simp

/-- Convert a vertex-edge fractional allocation into oriented endpoint weights. -/
noncomputable def Allocation.ofFractional {A E : Type*} [Fintype A] [Fintype E]
    [DecidableEq A] {l r : E → Option A} {ρ : ℚ}
    (w : A → E → ℚ) (hw : ∀ a e, 0 ≤ w a e)
    (hsupport : ∀ a e, ¬ Incidence l r a e → w a e = 0)
    (hrow : ∀ a, ∑ e, w a e = ρ) (hcol : ∀ e, ∑ a, w a e = 1)
    (hloop : ∀ e a, l e = some a → r e ≠ some a) : Allocation l r ρ := by
  let L : E → ℚ := fun e => (l e).elim 0 (fun a => w a e)
  let R : E → ℚ := fun e => (r e).elim 0 (fun a => w a e)
  have heq (a : A) (e : E) :
      (if l e = some a then w a e else 0) +
        (if r e = some a then w a e else 0) = w a e := by
    by_cases hl : l e = some a <;> by_cases hr : r e = some a
    · exact (hloop e a hl hr).elim
    · simp [hl, hr]
    · simp [hl, hr]
    · have hz := hsupport a e (not_or.mpr ⟨hl, hr⟩)
      simp [hl, hr, hz]
  have hL (a : A) (e : E) :
      (if l e = some a then L e else 0) = (if l e = some a then w a e else 0) := by
    by_cases hl : l e = some a <;> simp [hl, L]
  have hR (a : A) (e : E) :
      (if r e = some a then R e else 0) = (if r e = some a then w a e else 0) := by
    by_cases hr : r e = some a <;> simp [hr, R]
  have hLn (e : E) : 0 ≤ L e := by
    cases he : l e <;> simp [L, he, hw]
  have hRn (e : E) : 0 ≤ R e := by
    cases he : r e <;> simp [R, he, hw]
  have hcol' (e : E) : L e + R e = 1 := by
    have hls : (∑ a, if l e = some a then w a e else 0) = L e := by
      cases he : l e <;> simp [L, he]
    have hrs : (∑ a, if r e = some a then w a e else 0) = R e := by
      cases he : r e <;> simp [R, he]
    rw [← hls, ← hrs, ← Finset.sum_add_distrib]
    simp only [heq, hcol]
  refine ⟨L, hLn, ?_, ?_, ?_, ?_⟩
  · intro e
    linarith [hcol' e, hRn e]
  · intro e he
    simp [L, he]
  · intro e he
    have hr : R e = 0 := by simp [R, he]
    linarith [hcol' e]
  · intro a
    calc
      (∑ e, ((if l e = some a then L e else 0) +
        (if r e = some a then 1 - L e else 0))) =
          ∑ e, ((if l e = some a then L e else 0) +
            (if r e = some a then R e else 0)) := by
        apply Finset.sum_congr rfl
        intro e _
        have hr : 1 - L e = R e := by linarith [hcol' e]
        rw [hr]
      _ = ∑ e, w a e := by simp only [hL, hR, heq]
      _ = ρ := hrow a

/-- Transport a balancedness certificate through injective vertex and edge encodings. -/
theorem Allocation.balanced_image {A E V : Type*} [Fintype E]
    [DecidableEq A] [DecidableEq V] {l r : E → Option A} {ρ : ℚ}
    (alloc : Allocation l r ρ) (f : A ↪ V) (g : E ↪ Sym2 V)
    (hinc : ∀ a e, Incidence l r a e ↔ f a ∈ g e) (S : Finset A) :
    ρ * (S.map f).card ≤
      (((Finset.univ.map g).filter (fun e => ∃ v ∈ S.map f, v ∈ e)).card : ℚ) := by
  have hi (e : E) : (∃ v ∈ S.map f, v ∈ g e) ↔ ∃ a ∈ S, Incidence l r a e := by
    constructor
    · rintro ⟨v, hv, hve⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨a, ha, (hinc a e).mpr hve⟩
    · rintro ⟨a, ha, hae⟩
      exact ⟨f a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, (hinc a e).mp hae⟩
  rw [Finset.filter_map, Finset.card_map, Finset.card_map]
  simpa only [Function.comp_def, hi] using alloc.balanced S

/-- An edge enumeration and a nonroot vertex enumeration turn endpoint allocations
into the usual finite-graph balance condition. -/
theorem Allocation.graph_balanced {A E V : Type*}
    [Fintype A] [Fintype E] [Fintype V] [DecidableEq A] [DecidableEq V]
    {l r : E → Option A} {ρ : ℚ} (alloc : Allocation l r ρ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    (f : A ↪ V) (g : E ↪ Sym2 V)
    (hvertices : Finset.univ.map f = Finset.univ \ R)
    (hedges : Finset.univ.map g = G.edgeFinset)
    (hinc : ∀ a e, Incidence l r a e ↔ f a ∈ g e) :
    ∀ X : Finset V, X ⊆ Finset.univ \ R →
      ρ * X.card ≤ ((G.edgeFinset.filter (fun e => ∃ v ∈ X, v ∈ e)).card : ℚ) := by
  intro X hX
  rw [← hvertices] at hX
  obtain ⟨S, _, rfl⟩ := Finset.subset_map_iff.mp hX
  simpa only [hedges] using alloc.balanced_image f g hinc S

end Erdos571.AnchoredBalance

