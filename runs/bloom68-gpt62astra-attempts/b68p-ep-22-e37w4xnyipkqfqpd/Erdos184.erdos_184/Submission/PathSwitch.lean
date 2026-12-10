import Submission.Basic

/-! # The local switching argument for path decomposition

At a pivot `u`, a path through `u` has two independently reversible arms.
A nonempty arm gives a `turn w z`: it can use the edge from `u` to its
near end `w` or its far end `z`. A path avoiding `u` is a `free` site: it
can absorb one edge at either end. A zero-length arm pins an end at `u`.
-/
namespace EG.PathDecomp

variable {V : Type*}

/-- Multiset sum indexed by the entries of a list (including repetitions). -/
def total {α β : Type*} (f : α → Multiset β) : List α → Multiset β
  | [] => 0
  | x :: xs => f x + total f xs

@[simp] theorem total_nil {α β : Type*} (f : α → Multiset β) : total f [] = 0 := rfl
@[simp] theorem total_cons {α β : Type*} (f : α → Multiset β) (x xs) :
    total f (x :: xs) = f x + total f xs := rfl
@[simp] theorem total_append {α β : Type*} (f : α → Multiset β) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

inductive Site (V : Type*) where
  | turn (near far : V)
  | free (a b : V)
  | pin (a : V)

namespace Site

def ports : Site V → Multiset V
  | .turn w _ => {w}
  | _ => 0

def tips : Site V → Multiset V
  | .turn _ z => {z}
  | .free a b => {a} + {b}
  | .pin a => {a}

/-- The local port choices, recording whether a new edge has been absorbed. -/
def Choice : Site V → Multiset V → ℕ → Prop
  | .turn w z, p, k => (p = {w} ∨ p = {z}) ∧ k = 0
  | .free a b, p, k => (p = 0 ∧ k = 0) ∨ ((p = {a} ∨ p = {b}) ∧ k = 1)
  | .pin _, p, k => p = 0 ∧ k = 0

end Site

/-- Compatible port choices for an entire list of sites. -/
def Layout : List (Site V) → Multiset V → ℕ → Prop
  | [], p, k => p = 0 ∧ k = 0
  | s :: l, p, k => ∃ p₁ k₁ p₂ k₂, s.Choice p₁ k₁ ∧ Layout l p₂ k₂ ∧
      p = p₁ + p₂ ∧ k = k₁ + k₂

theorem layout_append {l l' : List (Site V)} {p k} (h : Layout (l ++ l') p k) :
    ∃ p₁ k₁ p₂ k₂, Layout l p₁ k₁ ∧ Layout l' p₂ k₂ ∧ p = p₁ + p₂ ∧ k = k₁ + k₂ := by
  induction l generalizing p k with
  | nil => exact ⟨0, 0, p, k, ⟨rfl, rfl⟩, h, by simp, by simp⟩
  | cons s l ih =>
    obtain ⟨q, i, r, j, hs, hl, rfl, rfl⟩ := h
    obtain ⟨a, n, b, m, ha, hb, rfl, rfl⟩ := ih hl
    exact ⟨q + a, i + n, b, m, ⟨_, _, _, _, hs, ha, rfl, rfl⟩, hb, (add_assoc ..).symm,
      (add_assoc ..).symm⟩

theorem layout_one {s : Site V} {p k} (h : Layout [s] p k) : s.Choice p k := by
  obtain ⟨q, i, r, j, hs, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
  simpa using hs

private theorem initial (l : List (Site V)) : Layout l (total Site.ports l) 0 := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons s _ ih =>
    refine ⟨_, 0, _, 0, ?_, ih, rfl, rfl⟩
    cases s <;> simp [Site.Choice, Site.ports]

/-- An unoccupied far end lets us turn this arm in an existing layout. -/
private theorem flip {l : List (Site V)} {p : Multiset V} {w z : V}
    (h : Layout l p 0) (hs : .turn w z ∈ l) (hz : z ∉ p) :
    ∃ q, Layout l q 0 ∧ q + {w} = p + {z} := by
  induction l generalizing p with
  | nil => simp at hs
  | cons s l ih =>
    obtain ⟨a, i, b, j, ha, hb, rfl, hij⟩ := h
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i; subst j
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨rfl | rfl, -⟩ := ha
      · exact ⟨{z} + b, ⟨_, 0, _, 0, ⟨Or.inr rfl, rfl⟩, hb, rfl, rfl⟩, by ac_rfl⟩
      · simp at hz
    · obtain ⟨c, hc, he⟩ := ih hb hs (fun hm => hz (Multiset.mem_add.mpr (.inr hm)))
      exact ⟨a+c, ⟨_, 0, _, 0, ha, hc, rfl, rfl⟩, by simp only [add_assoc, he]⟩

private theorem grow {l : List (Site V)} {p : Multiset V} {a b z : V}
    (h : Layout l p 0) (hs : .free a b ∈ l) (hz : z = a ∨ z = b) : Layout l (p + {z}) 1 := by
  induction l generalizing p with
  | nil => simp at hs
  | cons s l ih =>
    obtain ⟨d, i, c, j, hd, hc, rfl, hij⟩ := h
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i; subst j
    rcases List.mem_cons.mp hs with rfl | hs
    · rcases hd with ⟨rfl, -⟩ | ⟨-, hx⟩
      · refine ⟨{z}, 1, c, 0, Or.inr ⟨?_, rfl⟩, hc, by simp [add_comm], rfl⟩
        rcases hz with rfl | rfl <;> simp
      · omega
    · exact ⟨d, 0, c+{z}, 1, hd, ih hc hs, add_assoc .., rfl⟩

@[local simp] private theorem countP_one (P : V → Prop) [DecidablePred P] (x : V) :
    Multiset.countP P {x} = if P x then 1 else 0 := by
  by_cases hx : P x <;> simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, hx]

variable [DecidableEq V]

/-- Augment a layout at the unused port `v`. One may be missing an endpoint at
`r` provided that the extra endpoint at `v` compensates for this. -/
theorem augment (l : List (Site V)) (S : Finset V) (u v r : V)
    (hv : v ∈ S) (huv : v ≠ u)
    (hinner : ∀ w z, .turn w z ∈ l → w ∈ S ∧ w ≠ u)
    (hpin : ∀ a, .pin a ∈ l → a = u)
    (hd : ((total Site.ports l) + {v}).Nodup)
    (hcover : S.val + {v} ≤ total Site.tips l + {r}) :
    Layout l (total Site.ports l + {v}) 1 := by
  classical
  let rel : V → V → Prop := fun z w => Site.turn w z ∈ l
  let R := S.filter (Relation.ReflTransGen rel v)
  have root : v ∈ R := Finset.mem_filter.mpr ⟨hv, .refl⟩
  have hu : u ∉ R := by
    intro hu
    have h := (Finset.mem_filter.mp hu).2
    cases h with
    | refl => exact huv rfl
    | tail h hs => exact (hinner _ _ hs).2 rfl
  have closed (z w : V) (hz : z ∈ R) (hs : .turn w z ∈ l) : w ∈ R :=
    Finset.mem_filter.mpr ⟨(hinner _ _ hs).1, ((Finset.mem_filter.mp hz).2).tail hs⟩
  have reachable (z : V) (h : Relation.ReflTransGen rel v z) :
      ∃ p, Layout l p 0 ∧ p + {z} = total Site.ports l + {v} := by
    induction h with
    | refl => exact ⟨_, initial l, rfl⟩
    | @tail w z _ hs ih =>
      obtain ⟨p, hp, he⟩ := ih
      have hd' : (p + {w}).Nodup := he ▸ hd
      have hw : w ∉ p := (Multiset.nodup_cons.mp (by simpa [add_comm p] using hd')).1
      obtain ⟨q, hq, h⟩ := flip hp hs hw
      exact ⟨_, hq, h.trans he⟩
  by_contra no
  have nofree (a b : V) (hs : .free a b ∈ l) : a ∉ R ∧ b ∉ R := by
    have aux (z) (hz : z ∈ R) (hz' : z = a ∨ z = b) : False := by
      obtain ⟨p, hp, he⟩ := reachable z (Finset.mem_filter.mp hz).2
      exact no (he ▸ grow hp hs hz')
    exact ⟨fun h => aux a h (.inl rfl), fun h => aux b h (.inr rfl)⟩
  let C := Multiset.countP (fun x => x ∈ R)
  have cmp (t : List (Site V)) (ht : ∀ x ∈ t, x ∈ l) :
      C (total Site.tips t) ≤ C (total Site.ports t) := by
    induction t with
    | nil => rfl
    | cons s t ih =>
      have ih' := ih fun x hx => ht x (List.mem_cons_of_mem _ hx)
      have hs := ht s List.mem_cons_self
      simp only [total_cons, C, Multiset.countP_add] at ih' ⊢
      refine Nat.add_le_add ?_ ih'
      cases s with
      | pin a => simp [Site.tips, Site.ports, hpin a hs, hu]
      | turn w z =>
        by_cases hz : z ∈ R
        · simp [Site.tips, Site.ports, hz, closed z w hz hs]
        · simp [Site.tips, Site.ports, hz]
      | free a b =>
        obtain ⟨ha, hb⟩ := nofree a b hs
        simp [Site.tips, Site.ports, ha, hb]
  have cmp' := cmp l (fun _ h => h)
  have limits : ((total Site.ports l + {v}).filter (· ∈ R)) ≤ R.val := by
    exact (Multiset.le_iff_subset (Multiset.nodup_of_le (Multiset.filter_le ..) hd)).2
      (fun _ h => (Multiset.mem_filter.mp h).2)
  have top := Multiset.card_le_card limits
  have low := Multiset.countP_le_of_le (fun x => x ∈ R) hcover
  have countS : C S.val = R.card := by
    simp only [C, Multiset.countP_eq_card_filter]
    change (S.filter (· ∈ R)).card = R.card
    congr 1
    ext; simp [R]
  change C (S.val + {v}) ≤ C (total Site.tips l + {r}) at low
  rw [← Multiset.countP_eq_card_filter] at top
  change C (total Site.ports l + {v}) ≤ R.card at top
  simp only [C, Multiset.countP_add] at low top countS cmp'
  by_cases hr : r ∈ R <;> simp [root, hr, countS] at low top <;> omega

end EG.PathDecomp
