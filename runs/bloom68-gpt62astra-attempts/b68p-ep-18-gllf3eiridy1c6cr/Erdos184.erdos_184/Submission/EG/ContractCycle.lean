import Submission.EG.Interface
import Submission.EG.PeelingCycles

/-! Cutting a quotient cycle at a specified proxy.  The open list remaining
between its two spokes is preserved verbatim when the proxy is expanded. -/

namespace EG.Contract
open Finset

theorem pedges_ends {x y : ℕ} (l : List ℕ) (h : s(x,y) ∈ pedges l) : x ∈ l ∧ y ∈ l := by
  match l with
  | [] | [_] => simp [pedges] at h
  | a :: b :: l =>
    rcases mem_insert.mp h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    · obtain ⟨hx,hy⟩ := pedges_ends (b :: l) h
      exact ⟨List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy⟩

theorem support_of_pedges {S : Vs} {B : Ed} (hB : On S B) {x : ℕ} {l : List ℕ}
    (hx : x ∈ S) (he : pedges (x :: l) ⊆ B) : (x :: l).toFinset ⊆ S := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons y l ih =>
    obtain ⟨hxy,ht⟩ := insert_subset_iff.mp he
    simpa using insert_subset hx (ih (hB x y hxy).2.1 ht)

private theorem pedges_join {a b : List ℕ} {u v : ℕ}
    (ha : a.getLast? = some u) (hb : b.head? = some v) :
    pedges (a ++ b) = pedges a ∪ {s(u,v)} ∪ pedges b := by
  obtain ⟨b,rfl⟩ := List.head?_eq_some_iff.mp hb
  induction a with
  | nil => simp at ha
  | cons x a ih =>
    cases a with
    | nil =>
      have hx : x = u := by simpa using ha
      subst u; simp [pedges]
    | cons y a =>
      change insert s(x,y) (pedges ((y :: a) ++ v :: b)) =
        insert s(x,y) (pedges (y :: a)) ∪ {s(u,v)} ∪ pedges (v :: b)
      rw [ih ha]; simp only [insert_union]

private def ringEdges (l : List ℕ) := pedges (l ++ [l.headD 0])

private theorem ring_append_comm (a b : List ℕ) : ringEdges (a ++ b) = ringEdges (b ++ a) := by
  cases a with
  | nil => simp
  | cons x a =>
    cases b with
    | nil => simp
    | cons y b =>
      let u := (x::a).getLast (by simp)
      let v := (y::b).getLast (by simp)
      have hu : (x::a).getLast? = some u := List.getLast?_eq_some_getLast _
      have hv : (y::b).getLast? = some v := List.getLast?_eq_some_getLast _
      have huv : ((x::a) ++ (y::b)).getLast? = some v := by rw [List.getLast?_append,hv]; rfl
      have hvu : ((y::b) ++ (x::a)).getLast? = some u := by rw [List.getLast?_append,hu]; rfl
      change pedges (((x::a) ++ (y::b)) ++ [x]) = pedges (((y::b) ++ (x::a)) ++ [y])
      rw [pedges_join huv (show [x].head? = some x from rfl),
        pedges_join hvu (show [y].head? = some y from rfl),
        pedges_join hu (show (y::b).head? = some y from rfl),
        pedges_join hv (show (x::a).head? = some x from rfl)]
      simp only [pedges, union_empty]; ac_rfl

/-- Delete the pivot and its two incident edges from a simple cycle, independent
of the starting point of its given list.  In particular the two *exterior*
ends are distinct, even if their later attachments in the group coincide. -/
theorem cut_cycle {e : Ed} {p z x : ℕ} {l : List ℕ}
    (hn : (x::l).Nodup) (hl : 2 ≤ l.length) (he : e = pedges ((x::l) ++ [x]))
    (hp : s(p,z) ∈ e) : ∃ (u v : ℕ) (t : List ℕ),
      t.head? = some u ∧ t.getLast? = some v ∧ t.Nodup ∧ p ∉ t ∧ u ≠ v ∧
        e = pedges t ∪ {s(p,u),s(p,v)} := by
  have hmem := (pedges_ends _ (he ▸ hp)).1
  have hpx : p ∈ x::l := by simpa [or_assoc,or_left_comm,or_comm] using hmem
  obtain ⟨a,b,hab⟩ := List.mem_iff_append.mp hpx
  have hr : e = ringEdges (p :: (b ++ a)) := calc
    e = ringEdges (x :: l) := he
    _ = ringEdges (a ++ p::b) := congrArg ringEdges hab
    _ = ringEdges (p :: (b ++ a)) := ring_append_comm a (p::b)
  have hrot : (p :: (b ++ a)).Nodup := List.nodup_append_comm.mp (hab ▸ hn)
  have hlen := congrArg List.length hab
  have hba : 2 ≤ (b ++ a).length := by simp only [List.length_append,List.length_cons] at *; omega
  generalize h : b ++ a = w at hr hrot hba
  obtain _ | ⟨u,_ | ⟨y,t⟩⟩ := w <;> try simp at hba
  let v := (y::t).getLast (by simp)
  have hlast : (y::t).getLast? = some v := List.getLast?_eq_some_getLast _
  have huv : u ≠ v := fun huv => (List.nodup_cons.mp hrot.of_cons).1
    (huv ▸ List.mem_of_getLast? hlast)
  refine ⟨u,v,u::y::t,rfl,hlast,hrot.of_cons,(List.nodup_cons.mp hrot).1,huv,?_⟩
  rw [hr]; change pedges ((p::u::y::t) ++ [p]) = _
  rw [pedges_join (show (p::u::y::t).getLast? = some v from hlast)
    (show [p].head? = some p from rfl), Sym2.eq_swap (a := v) (b := p)]
  ext f; simp only [pedges, mem_union,mem_insert,mem_singleton,notMem_empty,or_false]; tauto

end EG.Contract
