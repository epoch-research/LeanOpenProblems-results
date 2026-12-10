import Submission.Basic

/-! # Cutting a list cycle at a private vertex, and splicing in a path

`Visit` is an oriented presentation of a *single* visit. No graph walks or
multigraph conventions are used: `ring` uses exactly the `pedges` in `EG.Good`.
-/
namespace EG.Lift
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- All endpoints of an edge belong to a vertex set. -/
def Internal (S : Finset V) (e : Sym2 V) : Prop := ∀ x ∈ e, x ∈ S

omit [DecidableEq V] in
@[simp] theorem internal_mk {S : Finset V} {x y : V} : Internal S s(x,y) ↔ x ∈ S ∧ y ∈ S := by
  simp [Internal, Sym2.mem_iff]

omit [DecidableEq V] in
theorem Internal.mono {S T : Finset V} {e : Sym2 V} (h : Internal S e) (hs : S ⊆ T) :
    Internal T e := fun x hx => hs (h x hx)

@[simp] theorem pedges_step (x y : V) (l : List V) :
    pedges (x::y::l) = insert s(x,y) (pedges (y::l)) := by simp [pedges]

theorem pedges_ends {l : List V} {e : Sym2 V} (h : e ∈ pedges l) : ∀ x ∈ e, x ∈ l := by
  induction l with
  | nil => simp [pedges] at h
  | cons a t ih =>
    cases t with
    | nil => simp [pedges] at h
    | cons b t =>
      rw [pedges_step] at h
      rcases mem_insert.mp h with rfl | he
      · simp [Sym2.mem_iff]
      · exact fun x hx => List.mem_cons_of_mem _ (ih he x hx)

theorem pedges_append {l r : List V} {x y : V} (hl : l.getLast? = some x)
    (hr : r.head? = some y) : pedges (l ++ r) = pedges l ∪ insert s(x,y) (pedges r) := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hr
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    cases l with
    | nil => simp at hl; subst x; simp [pedges]
    | cons b l =>
      simp only [List.cons_append, pedges_step, insert_union]
      exact congrArg (insert s(a,b)) (ih (by simpa using hl))

def ring : List V → Edges V
  | [] => ∅
  | x :: t => pedges ((x :: t) ++ [x])

theorem ring_eq {l : List V} {x y : V} (hx : l.head? = some x) (hy : l.getLast? = some y) :
    ring l = insert s(y,x) (pedges l) := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hx
  simpa [ring, pedges, union_comm] using (pedges_append hy (show [x].head? = some x from rfl))

theorem ring_join {l r : List V} {a b c d : V} (ha : l.head? = some a)
    (hb : l.getLast? = some b) (hc : r.head? = some c) (hd : r.getLast? = some d) :
    ring (l ++ r) = insert s(d,a) (insert s(b,c) (pedges l ∪ pedges r)) := by
  rw [ring_eq (x := a) (y := d) (by simp [List.head?_append,ha])
      (by simp [List.getLast?_append,hd]), pedges_append hb hc, union_insert]

theorem ring_swap (l r : List V) : ring (l ++ r) = ring (r ++ l) := by
  cases l with
  | nil => simp
  | cons a l =>
    cases r with
    | nil => simp
    | cons c r =>
      have hl : (a::l).getLast? = some (l.getLastD a) := by simp [List.getLast?_cons]
      have hr : (c::r).getLast? = some (r.getLastD c) := by simp [List.getLast?_cons]
      rw [ring_join rfl hl rfl hr, ring_join rfl hr rfl hl, insert_comm, union_comm]

theorem good_ring {l : List V} (hn : l.Nodup) (hl : 3 ≤ l.length) : Good (ring l) := by
  cases l with
  | nil => simp at hl
  | cons x l => exact Or.inr ⟨x,l,hn,by simpa using hl,rfl⟩

theorem ring_ends {l : List V} {e : Sym2 V} (h : e ∈ ring l) : ∀ x ∈ e, x ∈ l := by
  cases l with
  | nil => simp [ring] at h
  | cons a l =>
    intro x hx; have := pedges_ends (l := (a::l) ++ [a]) h x hx
    simp at this ⊢; tauto

theorem ring_incident {l : List V} {x : V} (h : x ∈ l) : ∃ e ∈ ring l, x ∈ e := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  rw [ring_swap]
  change ∃ e ∈ ring (x :: (b ++ a)), x ∈ e
  let t := b ++ a
  rw [ring_eq (x := x) (y := t.getLastD x) rfl (by simp [t,List.getLast?_cons])]
  exact ⟨_, mem_insert_self .., Sym2.mem_mk_right ..⟩

structure Visit (p : V) (P : Edges V) where
  tail : List V
  simple : (p :: tail).Nodup
  long : 2 ≤ tail.length
  eq_ring : P = ring (p :: tail)

theorem visit_of_mem {p : V} {l : List V} (hn : l.Nodup) (hl : 3 ≤ l.length) (hp : p ∈ l) :
    Nonempty (Visit p (ring l)) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  refine ⟨⟨b++a, ?_, ?_, ring_swap _ _⟩⟩
  · exact (List.perm_append_comm (l₁ := a) (l₂ := p::b)).nodup_iff.mp hn
  · simp at hl ⊢; omega

namespace Visit
variable {p : V} {P : Edges V} (w : Visit p P)
def first := w.tail.headD p
def last := w.tail.getLastD p

theorem head : w.tail.head? = some w.first := by
  have h := w.long; cases ht : w.tail with
  | nil => simp [ht] at h
  | cons y t => simp [first,ht]

theorem foot : w.tail.getLast? = some w.last := by
  have h := w.long; cases ht : w.tail with
  | nil => simp [ht] at h
  | cons y t => simp [last,ht,List.getLast?_cons]

theorem first_mem : w.first ∈ w.tail := List.mem_of_mem_head? (by simp [w.head])
theorem last_mem : w.last ∈ w.tail := List.mem_of_mem_getLast? (by simp [w.foot])

theorem first_ne_last : w.first ≠ w.last := by
  have hn := (List.nodup_cons.mp w.simple).2
  have hl := w.long
  cases ht : w.tail with
  | nil => simp [ht] at hl
  | cons y t =>
    cases t with
    | nil => simp [ht] at hl
    | cons z t =>
      have hy : y ∉ z::t := (List.nodup_cons.mp (ht ▸ hn)).1
      simpa [first,last,ht,List.getLast?_cons] using (show y ≠ t.getLastD z from fun he => hy (he ▸
        List.mem_of_mem_getLast? (show t.getLastD z ∈ (z::t).getLast? by simp [List.getLast?_cons])))

theorem edges : P = insert s(p,w.last) (insert s(p,w.first) (pedges w.tail)) := by
  apply w.eq_ring.trans; change ring ([p] ++ w.tail) = _
  rw [ring_join rfl rfl w.head w.foot, Sym2.eq_swap (a := w.last) (b := p)]
  simp [pedges]

/-- Splice even a one-vertex route (coincident original attachments). -/
theorem splice {Q : Finset V} {pool : Edges V} {a b : V} {l : List V}
    (outside : ∀ x ∈ w.tail, x ∉ Q) (path : PathIn pool Q b a l) :
    Good (insert s(b,w.last) (insert s(a,w.first) (pedges w.tail ∪ pedges l))) := by
  have hn : (l ++ w.tail).Nodup := List.nodup_append.mpr ⟨path.2.2.1,
    (List.nodup_cons.mp w.simple).2, fun x hx _ hy he => outside _ hy (he ▸ path.2.2.2.1
      (List.mem_toFinset.mpr hx))⟩
  have hlen : 0 < l.length := by cases l <;> simp_all [PathIn]
  have hgood := good_ring hn (by rw [List.length_append]; have := w.long; omega)
  rwa [ring_join path.1 path.2.1 w.head w.foot, Sym2.eq_swap (a := w.last) (b := b), union_comm] at hgood

end Visit
end
end EG.Lift
