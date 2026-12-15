import Submission.Line
import Mathlib.Algebra.Group.Pi.Basic

/-!
## Adding an edge to a path decomposition

This file proves an endpoint transfer lemma of the type used in proofs of
path decomposition results of Lovász and Fan. We include a proof, allowing
zero-length paths (both ends counted at the same vertex).

Suppose every vertex has an end of a path. To add `ux`, take a path ending at
`x` and extend it to `u`. The obstacle is if the path already visits `u`. Then
rotate the end at `u`, leaving out `uw` where `w` was the first vertex after
`u` on the way to `x`. We now have to add `uw` instead, taking another path
end at `w`. Each of the two arms of a path at `u` can be used independently.

`Marked` records this argument: `M` is the set of vertices already processed
at `u`, `t` counts all ends, `f` counts fresh ends. The new edges from `u`
to `M` can never be removed by a rotation; consequently the sequence of
omitted edges cannot repeat.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V]

def pt (x : V) : V → ℕ := fun y => if y = x then 1 else 0
@[simp] lemma pt_self (x : V) : pt x x = 1 := by simp [pt]
lemma pt_ne {x y : V} (h : y ≠ x) : pt x y = 0 := if_neg h

/-- A decomposition into `k` paths with endpoint count function `t`. -/
inductive Strings : ES V → ℕ → (V → ℕ) → Prop
  | empty : Strings ∅ 0 0
  | path {a b : V} {A : Finset V} {P : ES V} (p : Line a b A P) :
      Strings P 1 (pt a + pt b)
  | add {G H : ES V} {k l : ℕ} {t s : V → ℕ}
      (g : Strings G k t) (h : Strings H l s) (d : Disjoint G H) :
      Strings (G ∪ H) (k+l) (t+s)

namespace Transfer
/-- An unused path (`both`) has no edges from `u` to `M`. A path rotated
once (`arm`) still has one usable end if its opposite arm is nonempty.
Paths with no fresh ends are retained as `done`. -/
inductive Marked (u : V) (M : Finset V) : ES V → ℕ → (V → ℕ) → (V → ℕ) → Prop
  | done {G k t} (h : Strings G k t) : Marked u M G k t 0
  | both {a b A P} (p : Line a b A P) (h : ∀ z, s(u,z) ∈ P → z ∉ M) :
      Marked u M P 1 (pt a + pt b) (pt a + pt b)
  | arm {a w b L R F G} (p : Line a u L F) (q : Line w b R G) (d : Disjoint L R)
      (fresh : w ∉ M) : Marked u M (insert s(u,w) (F ∪ G)) 1 (pt a + pt b) (pt b)
  | add {G H k l t s f j} (g : Marked u M G k t f) (h : Marked u M H l s j)
      (d : Disjoint G H) : Marked u M (G ∪ H) (k+l) (t+s) (f+j)

variable {u x y a b w : V} {A B M U : Finset V} {P Q E F G H : ES V} {k l : ℕ}
  {f j t s : V → ℕ}

lemma Marked.forget (m : Marked u M E k t f) : Strings E k t := by
  induction m with
  | done h => exact h
  | both p _ => exact .path p
  | arm p q d _ => exact .path (p.join q d)
  | add _ _ d ih ik => exact .add ih ik d

lemma init (h : Strings E k t) (u : V) : Marked u ∅ E k t t := by
  induction h with
  | empty => exact .done .empty
  | path p => exact .both p (by simp)
  | add _ _ d ih ik => exact .add ih ik d

lemma Marked.mark (m : Marked u M E k t f) (h : s(u,x) ∉ E) : Marked u (insert x M) E k t f := by
  induction m with
  | done g => exact .done g
  | both p fresh =>
    apply Marked.both p
    intro z hz hh
    rcases mem_insert.mp hh with rfl | hm
    · exact h hz
    · exact fresh _ hz hm
  | @arm a w b L R F G p q d hw =>
    apply Marked.arm p q d
    intro hh
    rcases mem_insert.mp hh with rfl | hm
    · exact h (mem_insert_self ..)
    · exact hw hm
  | add _ _ d ih ik =>
    rw [mem_union, not_or] at h
    exact .add (ih h.1) (ik h.2) d

/-- Outcome of one move, with `ux` the missing edge. -/
def Move (u x : V) (M : Finset V) (E : ES V) (k : ℕ) (t f : V → ℕ) :=
  (∃ t', Strings (insert s(u,x) E) k t' ∧ t' + pt x = t + pt u) ∨
  (∃ w t' f', s(u,w) ∈ E ∧ w ∉ M ∧
    Marked u (insert x M) (insert s(u,x) (E.erase s(u,w))) k t' f' ∧
    t' + pt x = t + pt w ∧ ∀ z, f z ≤ f' z + pt x z + pt u z)

lemma Move.add (p : Move u x M E k t f) (h : Marked u M H l s j)
    (d : Disjoint E H) (ex : s(u,x) ∉ H) : Move u x M (E ∪ H) (k+l) (t+s) (f+j) := by
  rcases p with ⟨t',g,e⟩|⟨w,t',f',hw,hn,g,e,r⟩
  · left
    refine ⟨t'+s,?_,?_⟩
    · rw [← insert_union]; exact g.add h.forget (disjoint_insert_left.mpr ⟨ex,d⟩)
    · rw [add_right_comm, e, add_right_comm]
  · right
    refine ⟨w,t'+s,f'+j,mem_union_left _ hw,hn,?_,?_,?_⟩
    · rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.mp d hw), ← insert_union]
      exact g.add (h.mark ex) (disjoint_insert_left.mpr ⟨ex,d.mono_left (erase_subset ..)⟩)
    · rw [add_right_comm, e, add_right_comm]
    · intro z
      simp only [Pi.add_apply]
      have := r z; omega

lemma rotate_path (p : Line a u A F) (q : Line w x B G) (d : Disjoint A B) :
    Line a w (A ∪ B)
      (insert s(u,x) ((insert s(u,w) (F ∪ G)).erase s(u,w))) := by
  have h : s(u,w) ∉ F ∪ G := by
    rw [mem_union, not_or]
    exact ⟨p.on.notMem' (disjoint_left.mp d · q.first),q.on.notMem (disjoint_left.mp d p.last)⟩
  rw [erase_insert h]
  exact p.join q.rev d

/-- Rotating one end of a fresh path leaves the arm at its other end fresh. -/
lemma move_both (p : Line a x A P) (fresh : ∀ z, s(u,z) ∈ P → z ∉ M)
    (h : u ≠ x) (ex : s(u,x) ∉ P) : Move u x M P 1 (pt a + pt x) (pt a + pt x) := by
  by_cases hu : u ∈ A
  · obtain ⟨w,L,R,F,G,l,r,d,rfl,rfl⟩ := p.split hu h
    right
    have hw : s(u,w) ∈ insert s(u,w) (F ∪ G) := mem_insert_self ..
    have g := rotate_path l r d
    by_cases ha : u = a
    · subst a
      refine ⟨w,pt u + pt w,0,hw,fresh w hw,.done (.path g),?_,?_⟩
      · ac_rfl
      · intro z; simp [Nat.add_comm]
    · refine ⟨w,pt w + pt a,pt a,hw,fresh w hw,?_,?_,?_⟩
      · obtain ⟨z,I,J,D,T,li,lj,dij,he,hf⟩ := l.rev.split l.last ha
        obtain ⟨rfl,rfl⟩ := li.trivial
        rw [empty_union] at hf
        rw [singleton_union] at he
        subst F L
        have hz : s(u,z) ∈ insert s(u,w) (insert s(u,z) T ∪ G) :=
          mem_insert_of_mem (mem_union_left _ (mem_insert_self ..))
        have mark : z ∉ insert x M := fun m => (mem_insert.mp m).elim
          (fun eq => ex (eq ▸ hz)) (fresh z hz)
        have hr := disjoint_insert_left.mp d
        have hi : u ∉ J := by simpa using dij
        have t1 : s(u,w) ∉ insert s(u,z) T ∪ G := by
          rw [mem_union, not_or]
          exact ⟨l.on.notMem' (disjoint_left.mp d · r.first),r.on.notMem hr.1⟩
        rw [Sym2.eq_swap (a := u) (b := x),erase_insert t1,insert_union,insert_comm,union_comm T,← insert_union]
        exact .arm (r.snoc hr.1) lj (disjoint_insert_left.mpr ⟨hi,hr.2.symm⟩) mark
      · ac_rfl
      · intro z; simp only [Pi.add_apply]; omega
  · left
    refine ⟨pt a + pt u,?_,?_⟩
    · rw [Sym2.eq_swap]; exact .path (p.snoc hu)
    · ac_rfl

lemma Marked.move (m : Marked u M E k t f) (h : u ≠ x) (ex : s(u,x) ∉ E)
    (hf : 0 < f x) : Move u x M E k t f := by
  induction m with
  | done _ => simp at hf
  | @both a b A P p fresh =>
    by_cases xb : x = b
    · subst b; exact move_both p fresh h ex
    have xa : x = a := by by_contra xn; simp [pt_ne xn, pt_ne xb] at hf
    subst a; rw [add_comm (pt x)]; exact move_both p.rev fresh h ex
  | @arm a w b L R F G p q d hw =>
    have xb : x = b := by by_contra xn; simp [pt_ne xn] at hf
    subst b
    right
    refine ⟨w,pt a + pt w,0,mem_insert_self ..,hw,.done (.path (rotate_path p q d)),?_,?_⟩
    · ac_rfl
    · intro z; simp
  | @add G H k l t s f j g o d ih ik =>
    rw [mem_union, not_or] at ex
    by_cases hx : 0 < f x
    · exact (ih ex.1 hx).add o d ex.2
    · rw [union_comm,add_comm k,add_comm t,add_comm f]
      simp only [Pi.add_apply] at hf
      exact (ik ex.2 (by omega)).add g d.symm ex.1

/-- Carry out successive moves. The active count may drop at `x` and `u` but
not anywhere else. The old `x` is then marked, and `u` never needs an end. -/
lemma finish {x : V} {M : Finset V} {E : ES V} {t f : V → ℕ}
    (m : Marked u M E k t f) (g : On (insert s(u,x) E) U)
    (ex : s(u,x) ∉ E) (hx : x ∉ M)
    (act : ∀ z ∈ U, z ≠ u → z ∉ M → 0 < f z) :
    ∃ t', Strings (insert s(u,x) E) k t' ∧ t' + pt x = t + pt u := by
  have h := g (mem_insert_self s(u,x) E)
  rcases m.move h.2.2 ex (act x h.2.1 h.2.2.symm hx) with res|⟨w,t',f',hw,hn,o,e,r⟩
  · exact res
  have hn' : w ≠ x := by rintro rfl; exact ex hw
  have hw' : w ∉ insert x M := by simp [hn', hn]
  have he' : s(u,w) ∉ insert s(u,x) (E.erase s(u,w)) := by simp only [mem_insert, Sym2.congr_right, hn', notMem_erase, or_self, not_false_eq_true]
  have eq : insert s(u,w) (insert s(u,x) (E.erase s(u,w))) = insert s(u,x) E := by
    rw [insert_comm, insert_erase hw]
  have act' : ∀ z ∈ U, z ≠ u → z ∉ insert x M → 0 < f' z := by
    intro z hz n ne
    simp only [mem_insert, not_or] at ne
    have h' := act z hz n ne.2
    have ht := r z
    rw [pt_ne ne.1, pt_ne n] at ht
    omega
  obtain ⟨s,hs,he⟩ := finish o (by rw [eq]; exact g) he' hw' act'
  rw [eq] at hs
  refine ⟨s,hs,?_⟩
  funext z
  have hs' := congrFun he z
  have ht := congrFun e z
  simp only [Pi.add_apply] at hs' ht ⊢
  omega
termination_by (U \ M).card
decreasing_by
  rw [sdiff_insert]
  exact card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨h.2.1,hx⟩))
end Transfer

/-- Transfer one end from `x` to `u` by adding the edge `ux`. -/
theorem Strings.transfer {U : Finset V} {u x : V} {E : ES V} {k : ℕ} {t : V → ℕ}
    (p : Strings E k t) (ht : ∀ z ∈ U, 0 < t z) (g : On (insert s(u,x) E) U)
    (ex : s(u,x) ∉ E) :
    ∃ t', Strings (insert s(u,x) E) k t' ∧ t' + pt x = t + pt u :=
  Transfer.finish (Transfer.init p u) g ex (by simp) (fun z hz _ _ => ht z hz)

end EG
