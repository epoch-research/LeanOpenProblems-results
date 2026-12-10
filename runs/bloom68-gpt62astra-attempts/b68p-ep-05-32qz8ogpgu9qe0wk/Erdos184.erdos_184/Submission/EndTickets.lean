import Submission.Model

/-! A bookkeeping lemma for endpoint rotations. At a pivot `x`, an arm has an
outer endpoint and an inner neighbor (its edge to `x`); these can be exchanged.
A path missing `x` can instead absorb a new edge at either end. -/
namespace EG184.EndRot

open scoped Pointwise
variable {V : Type*} [DecidableEq V]

inductive Ticket (V : Type*)
  | stub                         -- the empty side of a path ending at the pivot
  | arm (outer inner : V)
  | loose (left right : V)

/-- Neighbors used at the pivot, and endpoint incidences, with multiplicity. -/
abbrev Stock (V : Type*) := Multiset V × Multiset V

def Ticket.initial (x : V) : Ticket V → Stock V
  | .stub => (0, {x})
  | .arm a b => ({b}, {a})
  | .loose a b => (0, {a} + {b})

def Ticket.offers (x : V) (t : Ticket V) : Finset (Stock V) :=
  match t with
  | .stub => {t.initial x}
  | .arm a b => {t.initial x, ({a}, {b})}
  | .loose a b => {t.initial x, ({a}, {x} + {b}), ({b}, {a} + {x})}

def stock (x : V) (T : Multiset (Ticket V)) : Stock V := (T.map (Ticket.initial x)).sum

def offers (x : V) (T : Multiset (Ticket V)) : Finset (Stock V) := (T.map (Ticket.offers x)).sum

omit [DecidableEq V] in
@[simp] theorem stock_zero (x : V) : stock x 0 = 0 := by simp [stock]
@[simp] theorem offers_zero (x : V) : offers x 0 = 0 := by simp [offers]
omit [DecidableEq V] in
@[simp] theorem stock_cons (x : V) (t : Ticket V) (T : Multiset (Ticket V)) :
    stock x (t ::ₘ T) = t.initial x + stock x T := by simp [stock]
@[simp] theorem offers_cons (x : V) (t : Ticket V) (T : Multiset (Ticket V)) :
    offers x (t ::ₘ T) = t.offers x + offers x T := by simp [offers]
omit [DecidableEq V] in
@[simp] theorem stock_add (x : V) (T U : Multiset (Ticket V)) :
    stock x (T + U) = stock x T + stock x U := by simp [stock]
@[simp] theorem offers_add (x : V) (T U : Multiset (Ticket V)) :
    offers x (T + U) = offers x T + offers x U := by simp [offers]

lemma initial_mem (x : V) (t : Ticket V) : t.initial x ∈ t.offers x := by cases t <;> simp [Ticket.offers]
lemma stock_mem (x : V) (T : Multiset (Ticket V)) : stock x T ∈ offers x T := by
  induction T using Multiset.induction with
  | empty => simp
  | cons t T ih => simpa only [stock_cons, offers_cons] using Finset.add_mem_add (initial_mem x t) ih

omit [DecidableEq V] in
private lemma find_tip {x y : V} {T : Multiset (Ticket V)} (hy : y ∈ (stock x T).2) :
    ∃ t R, T = t ::ₘ R ∧ y ∈ (t.initial x).2 := by
  induction T using Multiset.induction with
  | empty => simp at hy
  | cons t T ih =>
    rcases Multiset.mem_add.mp (by simpa only [stock_cons, Prod.snd_add] using hy) with h | h
    · exact ⟨t, T, rfl, h⟩
    · obtain ⟨s, R, rfl, hs⟩ := ih h
      exact ⟨s, t ::ₘ R, Multiset.cons_swap .., hs⟩

/-- Route one new edge into a multiset of independent arms and loose paths.
When the selected end belongs to an arm, retire that arm after flipping it;
its freed edge goes to a neighbor which still has an available endpoint. -/
theorem route (x y : V) (T : Multiset (Ticket V)) (hne : y ≠ x)
    (hy : y ∈ (stock x T).2) (hmiss : y ∉ (stock x T).1)
    (hnd : (stock x T).1.Nodup)
    (hnb : ∀ b ∈ (stock x T).1, b ≠ x ∧ b ∈ (stock x T).2) :
    ∃ D : Multiset V, (({y} + (stock x T).1), D) ∈ offers x T ∧
      D + {y} = (stock x T).2 + {x} := by
  obtain ⟨t, R, ht, ht'⟩ := find_tip hy
  cases t with
  | stub => exact (hne (by simpa [Ticket.initial] using ht')).elim
  | loose a b =>
    simp only [ht, stock_cons, offers_cons, Ticket.initial, Prod.fst_add, zero_add, Prod.snd_add]
    rcases (by simpa [Ticket.initial] using ht' : y = a ∨ y = b) with rfl | rfl
    · refine ⟨({x} + {b}) + (stock x R).2, ?_, by ac_rfl⟩
      apply Finset.add_mem_add (a := (({y}, {x}+{b}) : Stock V)) _ (stock_mem x R)
      simp [Ticket.offers]
    · refine ⟨({a} + {x}) + (stock x R).2, ?_, by ac_rfl⟩
      apply Finset.add_mem_add (a := (({y}, {a}+{x}) : Stock V)) _ (stock_mem x R)
      simp [Ticket.offers]
  | arm a b =>
    obtain rfl : y = a := by simpa [Ticket.initial] using ht'
    simp only [ht, stock_cons, Ticket.initial, Prod.fst_add, Prod.snd_add] at hnb hmiss hnd ⊢
    have hby : b ≠ y := fun e => hmiss (by simp [e])
    have hb := hnb b (by simp)
    have hbR : b ∈ (stock x R).2 := by simpa [hby] using hb.2
    rw [Multiset.singleton_add, Multiset.nodup_cons] at hnd
    have hR : ∀ c ∈ (stock x R).1, c ≠ x ∧ c ∈ (stock x R).2 := by
      intro c hc
      have hc' := hnb c (Multiset.mem_add.mpr (Or.inr hc))
      have hcy : c ≠ y := fun e => hmiss (Multiset.mem_add.mpr (.inr (e ▸ hc)))
      exact ⟨hc'.1, by simpa [hcy] using hc'.2⟩
    obtain ⟨D, hD, heq⟩ := route x b R hb.1 hbR hnd.1 hnd.2 hR
    refine ⟨{b} + D, ?_, ?_⟩
    · rw [offers_cons]
      exact Finset.add_mem_add (a := (({y}, {b}) : Stock V)) (by simp [Ticket.offers]) hD
    · calc
        {b} + D + {y} = {y} + (D + {b}) := by ac_rfl
        _ = _ := by rw [heq]; ac_rfl
termination_by T.card
decreasing_by simp [ht]

end EG184.EndRot
