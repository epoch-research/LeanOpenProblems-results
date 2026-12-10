/-
Copyright (c) 2026 Jineon Baek. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jineon Baek

The binomial induction below is adapted from
LeanPool/ErdosTuzaValtr/Main/CapCup.lean. Only the necessary path machinery
is reproduced, in a separate namespace and without a LeanPool dependency.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # The binomial bound for two-coloured consecutive-triple paths -/

namespace ErdosSzekeresUpper
namespace Paths

variable {α : Type*}

/-- A ternary relation along consecutive entries, with the first two entries exposed. -/
inductive TripleChain (R : α → α → α → Prop) : α → α → List α → Prop
  | nil {a b : α} : TripleChain R a b []
  | cons {a b c : α} {l : List α} : R a b c → TripleChain R b c l →
      TripleChain R a b (c :: l)

/-- The relation is required only on consecutive triples. -/
def Consecutive (R : α → α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => TripleChain R a b l

variable {R : α → α → α → Prop}

@[simp] lemma tripleChain_cons {a b c : α} {l : List α} :
    TripleChain R a b (c :: l) ↔ R a b c ∧ TripleChain R b c l :=
  ⟨fun h => by cases h with | cons h h' => exact ⟨h, h'⟩,
   fun ⟨h, h'⟩ => .cons h h'⟩

@[simp] lemma tripleChain_nil {a b : α} : TripleChain R a b [] := .nil
@[simp] lemma consecutive_nil : Consecutive R [] := trivial
@[simp] lemma consecutive_singleton (a : α) : Consecutive R [a] := trivial
@[simp] lemma consecutive_pair (a b : α) : Consecutive R [a, b] := .nil
@[simp] lemma consecutive_cons3 {a b c : α} {l : List α} :
    Consecutive R (a :: b :: c :: l) ↔ R a b c ∧ Consecutive R (b :: c :: l) :=
  tripleChain_cons

lemma tripleChain_split {a b c d : α} {l₁ l₂ : List α} :
    TripleChain R a b (l₁ ++ c :: d :: l₂) ↔
      TripleChain R a b (l₁ ++ [c, d]) ∧ TripleChain R c d l₂ := by
  induction l₁ generalizing a b with
  | nil => simp only [List.nil_append, tripleChain_cons, tripleChain_nil, and_true, and_assoc]
  | cons x l ih => simp only [List.cons_append, tripleChain_cons, ih, and_assoc]

lemma consecutive_split {a b : α} {l₁ l₂ : List α} :
    Consecutive R (l₁ ++ a :: b :: l₂) ↔
      Consecutive R (l₁ ++ [a, b]) ∧ Consecutive R (a :: b :: l₂) := by
  rcases l₁ with _ | ⟨c, _ | ⟨d, l₁⟩⟩
  · simp
  · simp
  · exact tripleChain_split

lemma consecutive_append_cons3 {a b c : α} {l₁ l₂ : List α} :
    Consecutive R (l₁ ++ a :: b :: c :: l₂) ↔
      Consecutive R (l₁ ++ [a, b]) ∧ R a b c ∧ Consecutive R (b :: c :: l₂) := by
  rw [consecutive_split, consecutive_cons3]

lemma Consecutive.tail {l : List α} (h : Consecutive R l) : Consecutive R l.tail := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · trivial
  · trivial
  · trivial
  · exact (consecutive_cons3.mp h).2

/-- All entries of a list lie in the finite set. -/
def Inside (l : List α) (S : Finset α) : Prop := ∀ a ∈ l, a ∈ S

@[simp] lemma inside_nil {S : Finset α} : Inside [] S := by simp [Inside]
@[simp] lemma inside_cons {a : α} {l : List α} {S : Finset α} :
    Inside (a :: l) S ↔ a ∈ S ∧ Inside l S := by simp [Inside]
@[simp] lemma inside_append {l l' : List α} {S : Finset α} :
    Inside (l ++ l') S ↔ Inside l S ∧ Inside l' S := by
  simp [Inside, or_imp, forall_and]

lemma Inside.mono {l : List α} {S T : Finset α} (h : Inside l S) (hst : S ⊆ T) :
    Inside l T := fun a ha => hst (h a ha)

lemma takeHead {l : List α} (h : l ≠ []) : ∃ a t, l = a :: t := by
  cases l with
  | nil => contradiction
  | cons a t => exact ⟨a, t, rfl⟩

lemma takeHead2 {l : List α} (h : 2 ≤ l.length) : ∃ a b t, l = a :: b :: t := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at h
  · simp at h
  · exact ⟨a, b, t, rfl⟩

lemma takeLast2 {l : List α} (h : 2 ≤ l.length) : ∃ a b t, l = t ++ [a, b] := by
  obtain ⟨b, a, t, ht⟩ := takeHead2 (l := l.reverse) (by simpa using h)
  have hh := congrArg List.reverse ht
  simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc,
    List.singleton_append] at hh
  exact ⟨a, b, t.reverse, hh⟩

section Ordered
variable [LinearOrder α]

/-- An increasing list with monochromatic consecutive triples. -/
def Path (R : α → α → α → Prop) (l : List α) : Prop :=
  l.IsChain (· < ·) ∧ Consecutive R l

/-- A path of the given length inside a finite set. -/
def HasPath (R : α → α → α → Prop) (n : ℕ) (S : Finset α) : Prop :=
  ∃ l, (Path R l ∧ l.length = n) ∧ Inside l S

@[simp] lemma path_pair {a b : α} : Path R [a, b] ↔ a < b := by simp [Path]

lemma path_append_cons3 {a b c : α} {l₁ l₂ : List α} :
    Path R (l₁ ++ a :: b :: c :: l₂) ↔
      Path R (l₁ ++ [a, b]) ∧ R a b c ∧ Path R (b :: c :: l₂) := by
  simp only [Path, consecutive_append_cons3, List.isChain_append_cons_cons,
    List.isChain_cons_cons]
  tauto

lemma HasPath.mono {n : ℕ} {S T : Finset α} (h : HasPath R n S) (hst : S ⊆ T) :
    HasPath R n T := by
  obtain ⟨l, hl, hi⟩ := h
  exact ⟨l, hl, hi.mono hst⟩

lemma hasPath_two (R : α → α → α → Prop) {S : Finset α} (hS : 1 < S.card) :
    HasPath R 2 S := by
  set l := S.sort (· ≤ ·) with hl
  obtain ⟨a, b, t, hab⟩ := takeHead2 (l := l) (by rw [hl, Finset.length_sort]; omega)
  have hs : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  rw [hab] at hs
  refine ⟨[a, b], ⟨path_pair.mpr ((List.pairwise_cons.mp hs).1 b (by simp)), rfl⟩, ?_⟩
  have hin : Inside l S := by intro x hx; simpa only [hl, Finset.mem_sort] using hx
  rw [hab] at hin
  simpa only [inside_cons, inside_nil, and_true] using
    (show a ∈ S ∧ b ∈ S from ⟨hin a (by simp), hin b (by simp)⟩)

/-- The classical binomial cups--caps induction works for *any* ternary colouring
when caps and cups are interpreted as increasing consecutive-triple paths. -/
theorem binomial_paths (R : α → α → α → Prop) (a b : ℕ) (S : Finset α)
    (hS : (a + b).choose a < S.card) :
    HasPath (fun x y z => ¬ R x y z) (a + 2) S ∨ HasPath R (b + 2) S := by
  classical
  revert a b S hS
  refine Nat.pincerRecursion ?_ ?_ ?_
  · intro a S hS
    rw [Nat.add_zero, Nat.choose_self] at hS
    exact Or.inr (hasPath_two R hS)
  · intro b S hS
    rw [Nat.zero_add, Nat.choose_zero_right] at hS
    exact Or.inl (hasPath_two _ hS)
  · intro a b ih₁ ih₂ S hS
    let start : α → Prop := fun p =>
      ∃ c, Path (fun x y z => ¬ R x y z) c ∧ Inside c S ∧
        c.length = a + 2 ∧ p ∈ c.head?
    let T := S.filter start
    have hcard : (S \ T).card + T.card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hbin : (a + 1 + (b + 1)).choose (a + 1) =
        (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega,
        show a + 1 + b = a + (b + 1) by omega, Nat.choose_succ_succ]
    change (a + 1 + (b + 1)).choose (a + 1) < S.card at hS
    rw [hbin] at hS
    have hcases : (a + (b + 1)).choose a < (S \ T).card ∨
        (a + 1 + b).choose (a + 1) < T.card := by omega
    rcases hcases with hcases | hcases
    · rcases ih₁ (S \ T) hcases with hcap | hcup
      · obtain ⟨c, ⟨hc, hlen⟩, hi⟩ := hcap
        obtain ⟨ch, ct, heq⟩ := takeHead (l := c) (by intro h; simp [h] at hlen)
        have hch := hi ch (by rw [heq]; simp)
        obtain ⟨hchS, hchT⟩ := Finset.mem_sdiff.mp hch
        exfalso
        apply hchT
        exact Finset.mem_filter.mpr ⟨hchS, c, hc, hi.mono Finset.sdiff_subset,
          hlen, by rw [heq]; simp⟩
      · exact Or.inr (hcup.mono Finset.sdiff_subset)
    · rcases ih₂ T hcases with hcap | hcup
      · exact Or.inl (hcap.mono (Finset.filter_subset _ _))
      · obtain ⟨cl, ⟨hl, hllen⟩, hli⟩ := hcup
        obtain ⟨p, q, cl', heql⟩ := takeLast2 (l := cl) (by omega)
        have hq : q ∈ T := hli q (by rw [heql]; simp)
        obtain ⟨hqS, cr, hr, hri, hrlen, hrhead⟩ := Finset.mem_filter.mp hq
        obtain ⟨q', r, cr', heqr⟩ := takeHead2 (l := cr) (by omega)
        rw [heqr, List.head?_cons, Option.mem_some_iff] at hrhead
        subst q'
        by_cases hpqr : R p q r
        · right
          refine ⟨cl ++ [r], ⟨?_, ?_⟩, ?_⟩
          · rw [heql, List.append_assoc]
            change Path R (cl' ++ p :: q :: r :: [])
            rw [path_append_cons3]
            refine ⟨heql ▸ hl, hpqr, path_pair.mpr ?_⟩
            rw [heqr] at hr
            exact hr.1.rel
          · simp only [List.length_append, List.length_singleton, hllen]
          · rw [inside_append, inside_cons]
            exact ⟨hli.mono (Finset.filter_subset _ _),
              hri r (by rw [heqr]; simp), inside_nil⟩
        · left
          refine ⟨p :: cr, ⟨?_, ?_⟩, ?_⟩
          · rw [heqr]
            change Path _ ([] ++ p :: q :: r :: cr')
            rw [path_append_cons3]
            refine ⟨path_pair.mpr ?_, hpqr, heqr ▸ hr⟩
            rw [heql] at hl
            have hinfix : [p, q] <:+: cl' ++ [p, q] := ⟨cl', [], by simp⟩
            exact List.isChain_pair.mp (hl.1.infix hinfix)
          · simp only [List.length_cons, hrlen]
          · rw [inside_cons]
            exact ⟨(Finset.filter_subset _ _) (hli p (by rw [heql]; simp)), hri⟩

end Ordered
/-- For a transitive ternary relation on ordered quadruples, a consecutive path
satisfies the relation on every increasing triple of its entries. -/
theorem all_triples_of_consecutive {β : Type*} [LinearOrder β] (f : α → β)
    (htrans : ∀ a b c d, f a < f b → f b < f c → f c < f d →
      R a b c → R b c d → R a b d ∧ R a c d)
    {l : List α} (hs : l.Pairwise (fun a b => f a < f b)) (hR : Consecutive R l) :
    ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, f x < f y → f y < f z → R x y z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha_lt := (List.pairwise_cons.mp hs).1
    have hs' := (List.pairwise_cons.mp hs).2
    have hh := ih hs' hR.tail
    rcases l with _ | ⟨b, _ | ⟨c, t⟩⟩
    · intro x hx y hy z hz hxy hyz
      simp only [List.mem_singleton] at hx hy hz
      subst x; subst y
      exact (lt_irrefl _ hxy).elim
    · intro x hx y hy z hz hxy hyz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        rcases hz with rfl | rfl <;> (exfalso; order)
    · have hb_lt := (List.pairwise_cons.mp hs').1
      have hc_lt := (List.pairwise_cons.mp (List.pairwise_cons.mp hs').2).1
      have hab : f a < f b := ha_lt b (by simp)
      have hbc : f b < f c := hb_lt c (by simp)
      have habc : R a b c := (consecutive_cons3.mp hR).1
      have hhead : ∀ z ∈ c :: t, R a b z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact habc
        · have hcz : f c < f z := hc_lt z hz
          exact (htrans a b c z hab hbc hcz habc
            (hh b (by simp) c (by simp) z (by simp [hz]) hbc hcz)).1
      intro x hx y hy z hz hxy hyz
      have hy' : y ∈ b :: c :: t := by
        rcases List.mem_cons.mp hy with rfl | hy
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact (lt_irrefl _ hxy).elim
          · exact (lt_asymm hxy (ha_lt x hx)).elim
        · exact hy
      have hz' : z ∈ b :: c :: t := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (lt_asymm hyz (ha_lt y hy')).elim
        · exact hz
      rcases List.mem_cons.mp hx with hxa | hx
      · subst x
        rcases List.mem_cons.mp hy' with rfl | hy''
        · have hz'' : z ∈ c :: t := by
            rcases List.mem_cons.mp hz' with rfl | hz''
            · exact (lt_irrefl _ hyz).elim
            · exact hz''
          exact hhead z hz''
        · exact (htrans a b y z hab (hb_lt y hy'') hyz (hhead y hy'')
            (hh b (by simp) y hy' z hz' (hb_lt y hy'') hyz)).2
      · exact hh x hx y hy' z hz' hxy hyz

end Paths
end ErdosSzekeresUpper
