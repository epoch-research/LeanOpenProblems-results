import Submission.Statements

/-! Closing one packet. A block consists of an optional outside center followed by the
route from the current right end to the next left end. The edge *entering* a block is
therefore an original link edge, including the edge entering the first block. -/

namespace EG.Closing
open Finset

structure Link where
  left : ℕ
  right : ℕ
  center : Option ℕ

namespace Link

def foot (l : Link) : Vert := insert l.left (insert l.right l.center.toList.toFinset)

def edges (l : Link) : Edges := match l.center with
  | none => {s(l.left, l.right)}
  | some c => {s(c, l.left), s(c, l.right)}

def block (l : Link) (p : List ℕ) : List ℕ := l.center.toList ++ p

theorem left_mem (l : Link) : l.left ∈ l.foot := mem_insert_self ..
theorem right_mem (l : Link) : l.right ∈ l.foot := mem_insert_of_mem (mem_insert_self ..)
theorem center_mem {l : Link} {x : ℕ} (h : x ∈ l.center.toList) : x ∈ l.foot :=
  mem_insert_of_mem (mem_insert_of_mem (List.mem_toFinset.mpr h))

theorem edges_nonempty (l : Link) : l.edges.Nonempty := by cases h : l.center <;> simp [edges, h]

private theorem block_steps (l : Link) {p : List ℕ} (h : p.head? = some l.right) :
    (steps l.left (l.block p)).toFinset = l.edges ∪ pathE p := by
  obtain ⟨ps, rfl⟩ := List.head?_eq_some_iff.mp h
  cases hc : l.center with
  | none => simp [edges, block, hc, steps, pathE]
  | some c => simp [edges, block, hc, steps, pathE, Sym2.eq_swap (a := l.left) (b := c)]

end Link

private theorem steps_append (v : ℕ) (l r : List ℕ) :
    steps v (l ++ r) = steps v l ++ steps ((v :: l).getLast (by simp)) r := by
  induction l generalizing v with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append, steps, List.getLast_cons_cons, ih]

private theorem last_append (v : ℕ) (l r : List ℕ) :
    (v :: (l ++ r)).getLast (by simp) = (((v :: l).getLast (by simp)) :: r).getLast (by simp) := by
  cases r with
  | nil => simp
  | cons b bs => exact List.getLast_append_of_ne_nil (l := v :: l) (by simp) (by simp)

private theorem union_fin_succ {n : ℕ} (f : Fin (n+1) → Edges) :
    univ.biUnion f = f 0 ∪ univ.biUnion (fun i : Fin n => f i.succ) := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_union, Fin.exists_fin_succ]

/-- Traverse the blocks linearly, including the edge from each incoming vertex to its
block. Keeping the last vertex as a second invariant allows empty tails in the induction. -/
private theorem chain {n : ℕ} (v : Fin (n+1) → ℕ) (b : Fin n → List ℕ)
    (joins : ∀ i : Fin n, (v i.castSucc :: b i).getLast (by simp) = v i.succ) :
    (steps (v 0) (List.ofFn b).flatten).toFinset =
      univ.biUnion (fun i : Fin n => (steps (v i.castSucc) (b i)).toFinset) ∧
    (v 0 :: (List.ofFn b).flatten).getLast (by simp) = v (Fin.last n) := by
  induction n with
  | zero => simp [steps, Fin.last_zero]
  | succ n ih =>
    have tail := ih (fun j => v j.succ) (fun i => b i.succ) (fun i => joins i.succ)
    have first := joins 0
    simp only [Fin.castSucc_zero] at first
    rw [List.ofFn_succ, List.flatten_cons, steps_append, last_append, first, List.toFinset_append,
      union_fin_succ, tail.1, tail.2]
    exact ⟨rfl, rfl⟩

/-- The successor in `Fin n` wraps at its last position. -/
private theorem snoc_next {n : ℕ} (f : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    Fin.snoc (α := fun _ => ℕ) f (f 0) i.succ = f (finRotate _ i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last]; exact Fin.snoc_last ..
  · rw [show finRotate (n+1) j.castSucc = j.succ from finRotate_of_lt j.isLt]
    exact Fin.snoc_castSucc (α := fun _ => ℕ) (f 0) f j.succ

private theorem cycle_steps {z : ℕ} {l : List ℕ} (hl : l ≠ [])
    (hz : (z :: l).getLast (by simp) = z) : cycE l = (steps z l).toFinset := by
  cases l with
  | nil => contradiction
  | cons v vs =>
    rw [List.getLast_cons (by simp)] at hz
    simp [cycE, steps_append, steps, hz, union_singleton]

/-- Distinct links occupy disjoint footprints. Thus all right ends are distinct, all
left ends are distinct, and no right end is any left end (even on a singleton packet). -/
theorem terminal_injections {ι : Type*} (l : ι → Link)
    (indep : Pairwise (fun i j => Disjoint (l i).foot (l j).foot))
    (distinct : ∀ i, (l i).left ≠ (l i).right) :
    Function.Injective (fun i => (l i).right) ∧ Function.Injective (fun i => (l i).left) ∧
    ∀ i j, (l i).right ≠ (l j).left := by
  have sep {i j : ι} {x y : ℕ} (hij : i ≠ j) (hx : x ∈ (l i).foot) (hy : y ∈ (l j).foot) : x ≠ y :=
    fun e => Finset.disjoint_left.mp (indep hij) (e ▸ hx) hy
  refine ⟨fun i j h => by_contra fun hij => sep hij (l i).right_mem (l j).right_mem h,
    fun i j h => by_contra fun hij => sep hij (l i).left_mem (l j).left_mem h, ?_⟩
  intro i j
  by_cases he : i = j
  · subst j; exact (distinct i).symm
  · exact sep he (l i).right_mem (l j).left_mem

private theorem path_nonempty {F : Edges} {L : Vert} {k u v : ℕ} {p : List ℕ}
    (hp : RoutePath F L k u v p) (hne : u ≠ v) : (pathE p).Nonempty := by
  obtain ⟨xs, rfl⟩ := List.head?_eq_some_iff.mp hp.head_eq
  cases xs with
  | nil => exact (hne (by simpa using hp.last_eq)).elim
  | cons w ws => exact ⟨s(u,w), by simp [pathE, steps]⟩

private theorem three_le_of_edges {l : List ℕ} {e f : Sym2 ℕ}
    (he : e ∈ cycE l) (hf : f ∈ cycE l) (hne : e ≠ f) : 3 ≤ l.length := by
  match l with
  | [] => simp [cycE] at he
  | [a] => simp [cycE, steps] at he hf; exact (hne (he.trans hf.symm)).elim
  | [a,b] =>
    simp [cycE, steps, Sym2.eq_swap (a := b) (b := a)] at he hf
    exact (hne (he.trans hf.symm)).elim
  | a::b::c::xs => simp

/-- All of a nonempty packet, including a singleton actual edge, forms a simple cycle.
The latter cannot close with a two-vertex list: its route uses no original link edge. -/
theorem close_cycle {n k : ℕ} (hn : 0 < n) {L : Vert} {J : Edges}
    (l : Fin n → Link) (p : Fin n → List ℕ)
    (path : ∀ i, RoutePath J L k (l i).right (l (finRotate n i)).left (p i))
    (indep : Pairwise (fun i j => Disjoint (l i).foot (l j).foot))
    (distinct : ∀ i, (l i).left ≠ (l i).right)
    (outside : ∀ i c, c ∈ (l i).center.toList → c ∉ L)
    (dis : Pairwise (fun i j => Disjoint (p i).toFinset (p j).toFinset))
    (fresh : ∀ i, Disjoint (l i).edges (pathE (p i))) :
    ∃ vs, vs.Nodup ∧ 3 ≤ vs.length ∧
      cycE vs = univ.biUnion (fun i => (l i).edges ∪ pathE (p i)) := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    let b (i : Fin (n+1)) := (l i).block (p i)
    let vs := (List.ofFn b).flatten
    let z := (l 0).left
    let v : Fin (n+1+1) → ℕ := Fin.snoc (α := fun _ => ℕ) (fun i => (l i).left) z
    have v0 : v 0 = z := Fin.snoc_castSucc (α := fun _ => ℕ) z (fun i : Fin (n+1) => (l i).left) 0
    have iv (i : Fin (n+1)) : v i.castSucc = (l i).left := Fin.snoc_castSucc ..
    have join (i : Fin (n+1)) : (v i.castSucc :: b i).getLast (by simp) = v i.succ := by
      have h := (path i).last_eq
      obtain ⟨ps, he⟩ := List.head?_eq_some_iff.mp (path i).head_eq
      have hp : p i ≠ [] := by simp [he]
      rw [show v i.succ = (l (finRotate _ i)).left from snoc_next (fun j => (l j).left) i]
      exact (List.getLast_append_of_ne_nil (l := v i.castSucc :: (l i).center.toList)
        (by simp) hp).trans (List.getLast_of_getLast?_eq_some h)
    have c := chain v b join
    change _ = _ ∧ (v 0 :: vs).getLast _ = _ at c
    rw [v0, show v (Fin.last (n+1)) = z from Fin.snoc_last ..] at c
    have ne : vs ≠ [] := by
      intro h
      have hr := List.mem_of_head? (path 0).head_eq
      have hm : (l 0).right ∈ vs := List.mem_flatten.mpr
        ⟨b 0, List.mem_ofFn.mpr ⟨0,rfl⟩, List.mem_append_right _ hr⟩
      simp [h] at hm
    have eqn : cycE vs = univ.biUnion (fun i => (l i).edges ∪ pathE (p i)) := by
      rw [cycle_steps ne c.2, c.1]
      exact biUnion_congr rfl fun i _ => by rw [iv]; exact (l i).block_steps (path i).head_eq
    have low {i j : Fin (n+1)} {x} (hc : x ∈ (l i).center.toList) (hx : x ∈ p j) : False :=
      outside i x hc ((path j).vertices x hx)
    refine ⟨vs, List.nodup_flatten.mpr ⟨?_, List.pairwise_ofFn.mpr ?_⟩, ?_, eqn⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      apply List.nodup_append.mpr
      exact ⟨by cases h : (l i).center <;> simp, (path i).nodup,
        fun x hx y hy he => low hx (he ▸ hy)⟩
    · intro i j hij
      apply List.disjoint_left.mpr
      intro x hi hj
      rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
      · exact Finset.disjoint_left.mp (indep (ne_of_lt hij)) (Link.center_mem hi) (Link.center_mem hj)
      · exact low hi hj
      · exact low hj hi
      · exact Finset.disjoint_left.mp (dis (ne_of_lt hij)) (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
    · obtain ⟨e, he⟩ := (l 0).edges_nonempty
      obtain ⟨f, hf⟩ := path_nonempty (path 0) ((terminal_injections l indep distinct).2.2 0 _)
      apply three_le_of_edges (e := e) (f := f)
      · rw [eqn]; exact mem_biUnion.mpr ⟨0, mem_univ _, mem_union_left _ he⟩
      · rw [eqn]; exact mem_biUnion.mpr ⟨0, mem_univ _, mem_union_right _ hf⟩
      · exact fun h => Finset.disjoint_left.mp (fresh 0) (h ▸ he) hf

end EG.Closing
