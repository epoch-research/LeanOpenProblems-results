import FormalConjecturesUtil

/-! # Simple paths from nested edge intervals -/

namespace Erdos184.Nesting

variable {α : Type*} [LinearOrder α]

/-- The third point is in the open interval with endpoints the first two points. -/
def Between (x y z : α) : Prop := x < z ∧ z < y ∨ y < z ∧ z < x

/-- All triples of consecutive terms satisfy a predicate. -/
def ConsecutiveTriples (R : α → α → α → Prop) : List α → Prop
  | x :: y :: z :: l => R x y z ∧ ConsecutiveTriples R (y :: z :: l)
  | _ => True

lemma between_of_minmax {x y z : α} (hxz : x ≠ z) (hyz : y ≠ z)
    (hlo : min x y ≤ min y z) (hhi : max y z ≤ max x y) : Between x y z := by
  have h₁ := hlo.trans (min_le_right _ _)
  have h₂ := (le_max_right _ _).trans hhi
  rcases le_total x y with h | h
  · rw [min_eq_left h] at h₁
    rw [max_eq_right h] at h₂
    exact Or.inl ⟨lt_of_le_of_ne h₁ hxz, lt_of_le_of_ne h₂ (Ne.symm hyz)⟩
  · rw [min_eq_right h] at h₁
    rw [max_eq_left h] at h₂
    exact Or.inr ⟨lt_of_le_of_ne h₁ hyz, lt_of_le_of_ne h₂ (Ne.symm hxz)⟩

lemma between_nested {x y z w : α} (h : Between x y z) (h' : Between y z w) :
    Between x y w := by
  unfold Between at *
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rcases h' with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact False.elim ((not_lt_of_ge hy.le) (ha.trans hb))
  · exact Or.inl ⟨hx.trans hb, ha⟩
  · exact Or.inr ⟨ha, hb.trans hx⟩
  · exact False.elim ((not_lt_of_ge hy.le) (hb.trans ha))

lemma all_between {x y : α} {l : List α} (ht : ConsecutiveTriples Between (x :: y :: l)) :
    ∀ w ∈ l, Between x y w := by
  induction l generalizing x y with
  | nil => simp
  | cons z q ih =>
    change Between x y z ∧ ConsecutiveTriples Between (y :: z :: q) at ht
    intro w hw
    rcases List.mem_cons.mp hw with eq | hw
    · simpa [eq] using ht.1
    · exact between_nested ht.1 (ih ht.2 w hw)

lemma nodup_of_nested {l : List α} (ha : l.IsChain (· ≠ ·))
    (ht : ConsecutiveTriples Between l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x s ih =>
    cases s with
    | nil => simp
    | cons y q =>
      have hq : ConsecutiveTriples Between (y :: q) := by
        cases q with
        | nil => trivial
        | cons z r => exact ht.2
      have hp := List.isChain_cons_cons.mp ha
      refine List.nodup_cons.mpr ⟨?_, ih hp.2 hq⟩
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact hp.1 he
      · rcases all_between ht x hm with ⟨h, _⟩ | ⟨_, h⟩ <;> exact (lt_irrefl _ h)

omit [LinearOrder α] in
lemma consecutiveTriples_imp {P Q : α → α → α → Prop}
    (h : ∀ {x y z}, P x y z → Q x y z) :
    ∀ {l : List α}, ConsecutiveTriples P l → ConsecutiveTriples Q l
  | _x :: _y :: _z :: _l, hl => ⟨h hl.1, consecutiveTriples_imp h hl.2⟩
  | [], _ | [_], _ | [_,_], _ => trivial

/-- Monotone nesting of closed edge intervals makes the vertex sequence a simple path. -/
theorem nodup_of_minmax {l : List α} (ha : l.IsChain (· ≠ ·))
    (ht : ConsecutiveTriples (fun x y z ↦
        x ≠ z ∧ y ≠ z ∧ min x y ≤ min y z ∧ max y z ≤ max x y) l) : l.Nodup :=
  nodup_of_nested ha (consecutiveTriples_imp (fun ⟨hq, hr, hs, hu⟩ ↦
    between_of_minmax hq hr hs hu) ht)

/-- A run of nested, paired oriented edges has simple vertex support. -/
theorem chain_support_nodup {E V : Type*} [LinearOrder V] (tail head : E → V)
    (l : List E) (hn : l ≠ []) (he : ∀ e, tail e ≠ head e)
    (hc : l.IsChain fun e f ↦ head e = tail f ∧ Between (tail e) (head e) (head f)) :
    (tail (l.head hn) :: l.map head).Nodup := by
  have hall : ∀ (e : E) (q : List E),
      (e :: q).IsChain (fun x y ↦ head x = tail y ∧ Between (tail x) (head x) (head y)) →
      (tail e :: head e :: q.map head).IsChain (· ≠ ·) ∧
      ConsecutiveTriples Between (tail e :: head e :: q.map head) := by
    intro e q
    induction q generalizing e with
    | nil => simp [ConsecutiveTriples, he]
    | cons f r ih =>
      intro hh
      obtain ⟨⟨hw, hb⟩, hh⟩ := List.isChain_cons_cons.mp hh
      obtain ⟨hm, ht⟩ := ih f hh
      rw [← hw] at hm ht
      exact ⟨List.IsChain.cons_cons (he e) hm, hb, ht⟩
  cases l with
  | nil => exact (hn rfl).elim
  | cons e q =>
    obtain ⟨ha, ht⟩ := hall e q hc
    exact nodup_of_nested ha ht
end Erdos184.Nesting
