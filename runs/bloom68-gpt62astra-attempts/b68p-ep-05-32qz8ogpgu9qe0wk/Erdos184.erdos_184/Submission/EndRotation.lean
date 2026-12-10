import Submission.EndTickets

/-! Realization of the ticket calculation by ordinary vertex-simple paths.
Splitting a path at the pivot makes its two arms independent, including when
both of them are flipped during one insertion. -/
namespace EG184.EndRot

open scoped Pointwise
variable {V : Type*}

/-- The edges and ends of a vertex list, with multiplicity. -/
def edgeBag (l : List V) : Multiset (Sym2 V) :=
  (List.zipWith (fun a b => s(a,b)) l l.tail : List (Sym2 V))

def slot : Option V → Multiset V
  | none => 0
  | some a => {a}

def tips (l : List V) := slot l.head? + slot l.getLast?

def spokes (x : V) (N : Multiset V) := N.map fun a => s(x,a)

@[simp] lemma spokes_zero (x : V) : spokes x 0 = 0 := rfl
@[simp] lemma spokes_singleton (x y : V) : spokes x {y} = {s(x,y)} := rfl
@[simp] lemma spokes_add (x : V) (M N : Multiset V) : spokes x (M+N) = spokes x M + spokes x N :=
  Multiset.map_add ..
@[simp] lemma edgeBag_nil : edgeBag ([] : List V) = 0 := rfl
@[simp] lemma edgeBag_single (a : V) : edgeBag [a] = 0 := rfl
@[simp] lemma edgeBag_cons_cons (a b : V) (l : List V) :
    edgeBag (a::b::l) = {s(a,b)} + edgeBag (b::l) := by rw [Multiset.singleton_add]; rfl

lemma edgeBag_cons (x : V) (l : List V) : edgeBag (x::l) = edgeBag l + spokes x (slot l.head?) := by
  cases l <;> simp [slot, add_comm]

lemma edgeBag_snoc (x : V) (l : List V) : edgeBag (l ++ [x]) = edgeBag l + spokes x (slot l.getLast?) := by
  induction l with
  | nil => simp [slot]
  | cons a l ih =>
    cases l with
    | nil => simp [slot, Sym2.eq_swap]
    | cons b l => simpa only [List.cons_append, edgeBag_cons_cons, List.getLast?_cons_cons, add_assoc] using congrArg ({s(a,b)} + ·) ih

@[simp] lemma edgeBag_reverse (l : List V) : edgeBag l.reverse = edgeBag l := by
  induction l with
  | nil => rfl
  | cons x t ih => rw [List.reverse_cons, edgeBag_snoc, ih, List.getLast?_reverse, edgeBag_cons]

private lemma edgeBag_split (u v : List V) (x : V) :
    edgeBag (u ++ x::v) = edgeBag (u ++ [x]) + edgeBag (x::v) := by
  induction u with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t => simpa only [List.cons_append, edgeBag_cons_cons, add_assoc] using congrArg ({s(a,b)} + ·) ih

lemma edgeBag_arms (x : V) (a b : List V) : edgeBag (a.reverse ++ x::b) =
    (edgeBag a + edgeBag b) + spokes x (slot a.head? + slot b.head?) := by
  rw [edgeBag_split, edgeBag_snoc, edgeBag_cons, edgeBag_reverse, List.getLast?_reverse, spokes_add]; ac_rfl

lemma tips_arms (x : V) (a b : List V) : tips (a.reverse ++ x::b) = {a.getLastD x} + {b.getLastD x} := by
  simp only [tips, List.head?_append, List.head?_reverse, List.head?_cons, List.getLast?_append_cons,
    List.getLast?_cons, List.getLastD_eq_getLast?]
  cases a.getLast? <;> cases b.getLast? <;> rfl

/-- A multiset packing avoids choosing names or orientations for the paths. -/
inductive Pack : Multiset (Sym2 V) → Multiset V → Prop
  | empty : Pack 0 0
  | cons (l : List V) (h : l.Nodup) (hlen : 2 ≤ l.length) {E D} :
      Pack E D → Pack (edgeBag l + E) (tips l + D)

lemma Pack.one (l : List V) (h : l.Nodup) (hn : 2 ≤ l.length) : Pack (edgeBag l) (tips l) := by
  simpa using Pack.cons l h hn Pack.empty

lemma Pack.add {E F : Multiset (Sym2 V)} {D S : Multiset V} (p : Pack E D) (q : Pack F S) :
    Pack (E+F) (D+S) := by
  induction p with
  | empty => simpa using q
  | cons l h hn _ ih => simpa only [add_assoc] using Pack.cons l h hn ih

private def armTicket (x : V) : List V → Ticket V
  | [] => .stub
  | h::r => .arm ((h::r).getLastD x) h

private lemma arm_initial (x : V) (a : List V) : (armTicket x a).initial x =
    (slot a.head?, {a.getLastD x}) := by cases a <;> rfl

variable [DecidableEq V]

private lemma realize_arm (x : V) (a : List V) (s : Stock V) (hs : s ∈ (armTicket x a).offers x) :
    ∃ c : List V, c.Perm a ∧ edgeBag c = edgeBag a ∧ slot c.head? = s.1 ∧
      ({c.getLastD x} : Multiset V) = s.2 := by
  cases a with
  | nil =>
    simp only [armTicket, Ticket.offers, Finset.mem_singleton] at hs
    subst s; exact ⟨[], .refl _, rfl, rfl, rfl⟩
  | cons b r =>
    simp only [armTicket, Ticket.offers, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨_, .refl _, rfl, rfl, rfl⟩
    · refine ⟨(b::r).reverse, List.reverse_perm _, edgeBag_reverse _, ?_, ?_⟩
      · rw [List.head?_reverse, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil b r)]; rfl
      · simp

/-- `K` consists of the invariant edges; tickets describe just what can change at `x`. -/
private def Prepared (x : V) (E : Multiset (Sym2 V)) (D : Multiset V) : Prop :=
  ∃ K T, E = K + spokes x (stock x T).1 ∧ D = (stock x T).2 ∧
    ∀ s ∈ offers x T, Pack (K + spokes x s.1) s.2

private lemma prepare_hit (x : V) (a b : List V) (hnd : (a.reverse ++ x::b).Nodup)
    (hlen : 2 ≤ (a.reverse ++ x::b).length) :
    Prepared x (edgeBag (a.reverse ++ x::b)) (tips (a.reverse ++ x::b)) := by
  refine ⟨edgeBag a + edgeBag b, armTicket x a ::ₘ armTicket x b ::ₘ 0, ?_, ?_, ?_⟩
  · simp only [edgeBag_arms, stock_cons, stock_zero, arm_initial, Prod.fst_add, add_zero]
  · simp only [tips_arms, stock_cons, stock_zero, arm_initial, Prod.snd_add, add_zero]
  · intro s hs
    simp only [offers_cons, offers_zero, add_zero] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨c, pc, ec, nc, tc⟩ := realize_arm x a u hu
    obtain ⟨d, pd, ed, nd, td⟩ := realize_arm x b v hv
    have hp : (c.reverse ++ x::d).Perm (a.reverse ++ x::b) :=
      (by simpa using pc : c.reverse.Perm a.reverse).append (pd.cons x)
    simpa only [edgeBag_arms, tips_arms, ec, ed, nc, nd, tc, td, Prod.fst_add, Prod.snd_add] using
      Pack.one (c.reverse ++ x::d) (hp.nodup_iff.mpr hnd) (hp.length_eq ▸ hlen)

private lemma prepare_loose (x : V) (l : List V) (hnd : l.Nodup) (hlen : 2 ≤ l.length) (hx : x ∉ l) :
    Prepared x (edgeBag l) (tips l) := by
  have hn : l ≠ [] := by rintro rfl; simp at hlen
  let a := l.head hn
  let b := l.getLast hn
  have ha : l.head? = some a := List.head?_eq_some_head hn
  have hb : l.getLast? = some b := List.getLast?_eq_some_getLast hn
  refine ⟨edgeBag l, Ticket.loose a b ::ₘ 0, ?_, ?_, ?_⟩
  · simp only [stock_cons, stock_zero, add_zero, Ticket.initial, spokes_zero]
  · simp only [stock_cons, stock_zero, add_zero, Ticket.initial, tips, ha, hb, slot]
  · intro s hs
    simp only [offers_cons, offers_zero, add_zero, Ticket.offers, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · simpa [Ticket.initial, tips, ha, hb, slot] using Pack.one l hnd hlen
    · have := Pack.one (x::l) (List.nodup_cons.mpr ⟨hx, hnd⟩) (by simp; omega)
      simpa [edgeBag_cons, tips, ha, hb, slot, List.getLast?_cons] using this
    · have hnx : (l ++ [x]).Nodup := by simp [List.nodup_append, hnd]; rintro a ha rfl; exact hx ha
      have := Pack.one (l ++ [x]) hnx (by simp; omega)
      simpa [edgeBag_snoc, tips, ha, hb, slot] using this

private lemma prepare_one (x : V) (l : List V) (hnd : l.Nodup) (hlen : 2 ≤ l.length) :
    Prepared x (edgeBag l) (tips l) := by
  by_cases hx : x ∈ l
  · obtain ⟨c, b, rfl, -⟩ := List.eq_append_cons_of_mem hx
    simpa using prepare_hit x c.reverse b (by simpa using hnd) (by simpa using hlen)
  · exact prepare_loose x l hnd hlen hx

private theorem prepare (x : V) {E : Multiset (Sym2 V)} {D : Multiset V} (p : Pack E D) : Prepared x E D := by
  induction p with
  | empty =>
    refine ⟨0, 0, by simp, by simp, ?_⟩
    intro s hs; obtain rfl : s = 0 := by simpa using hs
    simpa using (Pack.empty (V := V))
  | cons l hl hn _ ih =>
    obtain ⟨K, T, he, hd, hp⟩ := prepare_one x l hl hn
    obtain ⟨K', T', he', hd', hp'⟩ := ih
    refine ⟨K+K', T+T', ?_, ?_, ?_⟩
    · rw [he, he', stock_add, Prod.fst_add, spokes_add]; ac_rfl
    · rw [hd, hd', stock_add, Prod.snd_add]
    · intro s hs
      rw [offers_add] at hs
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hs
      simpa only [Prod.fst_add, Prod.snd_add, spokes_add, add_assoc, add_left_comm, add_comm] using
        (hp u hu).add (hp' v hv)

/-- Insert the missing edge `xy`, moving one endpoint incidence from `y` to
`x`, provided every current neighbor of `x` has an endpoint incidence. -/
theorem Pack.insertEdge {E : Multiset (Sym2 V)} {D : Multiset V} (p : Pack E D) (hE : E.Nodup)
    (x y : V) (hxy : y ≠ x) (hy : y ∈ D) (hmiss : s(x,y) ∉ E)
    (hnb : ∀ b, s(x,b) ∈ E → b ≠ x ∧ b ∈ D) :
    ∃ D', Pack ({s(x,y)}+E) D' ∧ D'+{y} = D+{x} := by
  obtain ⟨K, T, he, hd, hp⟩ := prepare x p
  have hm : ∀ b ∈ (stock x T).1, s(x,b) ∈ E := by
    intro b hb; rw [he]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_map_of_mem _ hb))
  have hn : (stock x T).1.Nodup := by
    rw [he] at hE
    exact Multiset.Nodup.of_map _ (Multiset.nodup_add.mp hE).2.1
  obtain ⟨D', hD, heq⟩ := route x y T hxy (hd ▸ hy) (fun h => hmiss (hm _ h)) hn
    (fun b hb => hd ▸ hnb _ (hm _ hb))
  refine ⟨D', ?_, hd ▸ heq⟩
  simpa only [he, spokes_add, spokes_singleton, add_comm, add_left_comm, add_assoc] using hp _ hD

end EG184.EndRot
