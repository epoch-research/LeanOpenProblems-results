import Submission.EG.Basic

/-! Multiset bookkeeping for path decompositions. A singleton vertex list is a
placeholder with two ends and no edges. The edge multiset, not just its support,
is maintained throughout the construction. -/

namespace EG.PathPacking

abbrev Bag := Multiset (List ℕ)
abbrev Arc := ℕ × ℕ
abbrev Fork := List ℕ × List ℕ

def links : List ℕ → Multiset (Sym2 ℕ)
  | [] | [_] => 0
  | x::y::l => {s(x,y)} + links (y::l)

def tips (l : List ℕ) : Multiset ℕ := {l.headD 0} + {l.getLastD 0}

abbrev edges (D : Bag) := D.bind links
abbrev ends (D : Bag) := D.bind tips

def Good (V : Vs) (l : List ℕ) : Prop := l ≠ [] ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ V

def Valid (V : Vs) (D : Bag) : Prop := ∀ l ∈ D, Good V l

theorem Good.perm {V : Vs} {a b : List ℕ} (ha : Good V a) (h : a.Perm b) : Good V b := by
  refine ⟨fun e => ha.1 (List.length_eq_zero_iff.mp (h.length_eq.trans (by simp [e]))), h.nodup_iff.mp ha.2.1, ?_⟩
  exact fun x hx => ha.2.2 x (h.mem_iff.mpr hx)

theorem tips_reverse (l : List ℕ) : tips l.reverse = tips l := by
  simp [tips, add_comm]

theorem links_split (a : List ℕ) (u : ℕ) (b : List ℕ) :
    links (a ++ u :: b) = links (a ++ [u]) + links (u :: b) := by
  induction a with
  | nil => simp [links]
  | cons x xs ih =>
    cases xs with
    | nil => simp [links]
    | cons y ys => simp only [List.cons_append, links] at *; rw [ih, add_assoc]

theorem links_rev_snoc (a : List ℕ) (u : ℕ) : links (a.reverse ++ [u]) = links (u :: a) := by
  induction a generalizing u with
  | nil => rfl
  | cons x a ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, links_split, ih]
    simp [links, Sym2.eq_swap (a := x) (b := u), add_comm]

theorem links_reverse (l : List ℕ) : links l.reverse = links l := by
  cases l with
  | nil => rfl
  | cons x l => rw [List.reverse_cons, links_rev_snoc]

theorem links_support (l : List ℕ) : (links l).toFinset = pedges l := by
  match l with
  | [] | [_] => rfl
  | x::y::t => simp [links, pedges, links_support (y::t)]

theorem links_prepend (u : ℕ) {p : List ℕ} (hp : p ≠ []) :
    links (u::p) = {s(u,p.headD 0)} + links p := by
  cases p <;> simp_all [links]

theorem tips_prepend (u : ℕ) {p : List ℕ} (hp : p ≠ []) :
    tips (u::p) + {p.headD 0} = tips p + {u} := by
  cases p with
  | nil => contradiction
  | cons x p => simp [tips, add_comm, Multiset.cons_swap]

/-- All paths through the pivot are split there into two arms, read outwards. -/
def joinAt (u : ℕ) (f : Fork) := f.1.reverse ++ u :: f.2

theorem split_bag (u : ℕ) (D : Bag) : ∃ (F : Bag) (R : Multiset Fork),
    D = F + R.map (joinAt u) ∧ ∀ l ∈ F, u ∉ l := by
  induction D using Multiset.induction with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons p D ih =>
    obtain ⟨F, R, rfl, hF⟩ := ih
    by_cases hp : u ∈ p
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
      exact ⟨F, (a.reverse,b) ::ₘ R, by simp [joinAt], hF⟩
    · exact ⟨p ::ₘ F, R, by simp, by simpa [hp] using hF⟩

/-- A nonempty arm records its root neighbor and its terminal; the two may
coincide for a one-vertex arm. -/
def arc (a : List ℕ) : Multiset Arc :=
  match a with
  | [] => 0
  | z::t => {(z,t.getLastD z)}

def blank (u : ℕ) (a : List ℕ) : Multiset ℕ := if a = [] then {u} else 0

def arms (R : Multiset Fork) : Multiset Arc := R.bind fun f => arc f.1 + arc f.2

def flip (S : Finset ℕ) (a : List ℕ) : List ℕ := if a.headD 0 ∈ S then a.reverse else a

def rot (u : ℕ) (S : Finset ℕ) (f : Fork) := joinAt u (flip S f.1, flip S f.2)

def near (S : Finset ℕ) (a : Arc) : ℕ := if a.1 ∈ S then a.2 else a.1

def far (S : Finset ℕ) (a : Arc) : ℕ := if a.1 ∈ S then a.1 else a.2

theorem rot_perm (u : ℕ) (S : Finset ℕ) (f : Fork) : (joinAt u f).Perm (rot u S f) := by
  have pf (a : List ℕ) : a.Perm (flip S a) := by
    unfold flip; split <;> simp [List.Perm.refl, (List.reverse_perm a).symm]
  exact ((List.reverse_perm f.1).trans ((pf _).trans (List.reverse_perm _).symm)).append ((pf f.2).cons u)

theorem join_links (u : ℕ) (f : Fork) :
    links (joinAt u f) = links (u::f.1) + links (u::f.2) := by
  rw [joinAt, links_split]
  have h := links_reverse (u :: f.1)
  rw [List.reverse_cons] at h
  rw [h]

theorem join_tips (u : ℕ) (f : Fork) :
    tips (joinAt u f) = {f.1.getLastD u} + {f.2.getLastD u} := by
  rcases f with ⟨a,b⟩
  simp [tips, joinAt, List.head?_append, List.getLast?_append, List.getLast?_cons,
    Option.or, List.head?_reverse, List.getLast?_reverse]
  cases a.getLast? <;> cases b.getLast? <;> rfl

theorem flip_links (u : ℕ) (S : Finset ℕ) (a : List ℕ) :
    links (u :: flip S a) = links a + (arc a).map (fun t => s(u,near S t)) := by
  cases a with
  | nil => simp [flip, links, arc]
  | cons z t =>
    by_cases hz : z ∈ S
    · have hn : (z::t).reverse ≠ [] := by simp
      have hz' : (z::t).headD 0 ∈ S := by simpa using hz
      rw [flip, if_pos hz']
      rw [links_prepend u hn, links_reverse]
      simp [arc, near, hz, add_comm]
    · simp [flip, arc, near, hz, links, add_comm]

theorem flip_tip (u : ℕ) (S : Finset ℕ) (a : List ℕ) :
    ({(flip S a).getLastD u} : Multiset ℕ) = blank u a + (arc a).map (far S) := by
  cases a with
  | nil => simp [flip, blank, arc]
  | cons z t =>
    by_cases hz : z ∈ S <;> simp [flip, hz, blank, arc, far]
    simpa only [← List.getLastD_eq_getLast?] using (List.getLastD_cons (a := u) (b := z) (l := t))

def core (R : Multiset Fork) := R.bind fun f => links f.1 + links f.2

def stubs (u : ℕ) (R : Multiset Fork) := R.bind fun f => blank u f.1 + blank u f.2

theorem edges_rot (u : ℕ) (S : Finset ℕ) (R : Multiset Fork) :
    edges (R.map (rot u S)) = core R + ((arms R).map (near S)).map (fun z => s(u,z)) := by
  induction R using Multiset.induction with
  | empty => simp [core, arms, edges]
  | cons f R ih =>
    simp only [edges, Multiset.map_cons, Multiset.cons_bind, core, arms, Multiset.map_add,
      Multiset.map_map, rot, join_links, flip_links, Function.comp_apply] at *
    rw [ih]; ac_rfl

theorem ends_rot (u : ℕ) (S : Finset ℕ) (R : Multiset Fork) :
    ends (R.map (rot u S)) = stubs u R + (arms R).map (far S) := by
  induction R using Multiset.induction with
  | empty => simp [stubs, arms, ends]
  | cons f R ih =>
    simp only [ends, Multiset.map_cons, Multiset.cons_bind, stubs, arms, Multiset.map_add,
      rot, join_tips, flip_tip] at *
    rw [ih]; ac_rfl

@[simp] theorem rot_empty (u : ℕ) : rot u ∅ = joinAt u := by funext f; simp [rot, flip]
@[simp] theorem near_empty : near ∅ = Prod.fst := by funext a; simp [near]
@[simp] theorem far_empty : far ∅ = Prod.snd := by funext a; simp [far]

theorem mem_stubs {u x : ℕ} {R : Multiset Fork} (hx : x ∈ stubs u R) : x = u := by
  obtain ⟨f,-,h⟩ := Multiset.mem_bind.mp hx
  have aux (a : List ℕ) (hm : x ∈ blank u a) : x = u := by
    by_cases ha : a = [] <;> simp_all [blank]
  exact (Multiset.mem_add.mp h).elim (aux _) (aux _)

end EG.PathPacking
