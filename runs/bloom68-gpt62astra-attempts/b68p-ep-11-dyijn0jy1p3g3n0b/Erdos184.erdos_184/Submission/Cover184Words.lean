import Submission.Basic184

/-! # Words and two-edge paths for the vertex cover argument -/

namespace EG184.CoverPacking

variable {V : Type*}

/-- A path between two ordered ports. `none` is a dummy: it has no footprint. -/
abbrev Token (V : Type*) := (V × V) × Option V

abbrev feet (D : Multiset (List V)) : Multiset (Sym2 V) :=
  D.bind (fun p => (edges p : Multiset (Sym2 V)))

def track (t : Token V) : Multiset (Sym2 V) :=
  match t.2 with
  | none => 0
  | some z => {s(z,t.1.1)} + {s(z,t.1.2)}

abbrev tracks (P : Multiset (Token V)) := P.bind track
abbrev keys (P : Multiset (Token V)) := P.map Prod.fst
abbrev star (z : V) (S : Multiset V) := S.map (fun x => s(z,x))

/-- The footprint of any unused paths can be spent edge by edge. -/
theorem tracks_card_le (P : Multiset (Token V)) : (tracks P).card ≤ 2 * P.card := by
  induction P using Multiset.induction with
  | empty => simp [tracks]
  | cons t P ih =>
    have ht : (track t).card ≤ 2 := by cases h : t.2 <;> simp [track, h]
    simp only [tracks, Multiset.cons_bind, Multiset.card_add, Multiset.card_cons] at ih ⊢
    omega

theorem singles (S : Multiset (Sym2 V)) : ∃ D : Multiset (List V),
    feet D = S ∧ (∀ p ∈ D, good p) ∧ D.card = S.card := by
  induction S using Multiset.induction with
  | empty => exact ⟨0, rfl, by simp, rfl⟩
  | cons e S ih =>
    obtain ⟨D, hD, hg, hc⟩ := ih
    induction e using Sym2.ind with
    | h x y =>
      refine ⟨[x,y] ::ₘ D, ?_, ?_, by simpa only [Multiset.card_cons] using congrArg (·+1) hc⟩
      · rw [feet, Multiset.cons_bind, show (edges [x,y] : Multiset _) = {s(x,y)} from rfl,
          Multiset.singleton_add]; exact congrArg (s(x,y) ::ₘ ·) hD
      · simpa only [Multiset.forall_mem_cons] using And.intro (show good [x,y] from Or.inl rfl) hg

/-- Lay down the two endpoints of each pair in order. -/
def tips : List (V × V) → List V
  | [] => []
  | p :: ps => p.1 :: p.2 :: tips ps

@[simp] theorem length_tips (ps : List (V × V)) : (tips ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [tips, List.length_cons, ih]; omega

/-- Consecutive directed slots, with a final slot to `r`. -/
def chain (r : V) : List V → List (V × V)
  | [] => []
  | x :: xs => (x, xs.headD r) :: chain r xs

def slots : List V → List (V × V)
  | [] => []
  | x :: xs => chain x (x :: xs)

abbrev demand (Q : Multiset (List V)) := Q.bind (fun l => (slots l : Multiset (V × V)))

@[simp] theorem chain_fst (r : V) (l : List V) : (chain r l).map Prod.fst = l := by
  induction l with | nil => rfl | cons x xs ih => simp [chain, ih]

@[simp] theorem length_slots (l : List V) : (slots l).length = l.length := by
  cases l with
  | nil => rfl
  | cons x xs => simpa only [slots, List.length_map] using congrArg List.length (chain_fst x (x::xs))

/-- The bare template is simple on the cover. A two-port template is allowed:
its lift, with distinct intermediates, is a four-cycle. -/
def Pattern (A : Finset V) (l : List V) : Prop :=
  l.Nodup ∧ (∀ x ∈ l, x ∈ A) ∧ (l = [] ∨ 2 ≤ l.length)

theorem Pattern.length_le {A : Finset V} {l : List V} (h : Pattern A l) : l.length ≤ A.card := by
  classical
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card (fun x hx => h.2.1 x (List.mem_toFinset.mp hx))

theorem Pattern.slot_mem {A : Finset V} {l : List V} (h : Pattern A l)
    {p : V × V} (hp : p ∈ slots l) : p ∈ A ×ˢ A := by
  have aux {r : V} (hr : r ∈ A) (xs : List V) (hh : ∀ x ∈ xs, x ∈ A) :
      ∀ p ∈ chain r xs, p ∈ A ×ˢ A := by
    induction xs with
    | nil => simp [chain]
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at hh
      simp only [chain, List.forall_mem_cons]
      refine ⟨Finset.mem_product.mpr ⟨hh.1, ?_⟩, ih hh.2⟩
      cases xs with
      | nil => exact hr
      | cons y ys => exact hh.2 y (List.mem_cons_self ..)
  cases l with
  | nil => simp [slots] at hp
  | cons x xs => exact aux (h.2.1 x (List.mem_cons_self ..)) _ h.2.1 p hp

end EG184.CoverPacking
