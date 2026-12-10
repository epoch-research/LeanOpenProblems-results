import Submission.Interfaces

/-! Reading a core path backwards on the group labels, and deleting loops. -/
namespace EG184.RT
open Finset

abbrev start (p : List ℕ) : ℕ := p.head?.getD 0
abbrev stop (p : List ℕ) : ℕ := p.getLast?.getD 0

theorem layout {p : List ℕ} (hl : 2 ≤ p.length) : ∃ m, p = (start p :: m) ++ [stop p] := by
  cases p with
  | nil => simp at hl
  | cons a l =>
    induction l using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton m b _ =>
      have h : (a :: (m ++ [b])).getLast? = some b := List.getLast?_eq_some_iff.mpr ⟨a::m,rfl⟩
      exact ⟨m, by simp [start, stop, h]⟩

theorem core_info {p : List ℕ} {A : Finset ℕ} (hl : 2 ≤ p.length) (hv : p.toFinset ⊆ A) :
    start p ∈ A ∧ stop p ∈ A ∧ p.head? = some (start p) ∧ p.getLast? = some (stop p) := by
  obtain ⟨m, hm⟩ := layout hl
  generalize start p = a at *
  generalize stop p = b at *
  subst p
  exact ⟨hv (by simp), hv (by simp), by simp, List.getLast?_eq_some_iff.mpr ⟨a::m,rfl⟩⟩

@[simp] theorem pe_single (a : ℕ) : pe [a] = ∅ := rfl
@[simp] theorem pe_nil : pe [] = ∅ := rfl

theorem pe_step (a b : ℕ) (l : List ℕ) : pe (a::b::l) = insert s(a,b) (pe (b::l)) :=
  List.toFinset_cons

theorem pe_cons_sub (a : ℕ) (l : List ℕ) : pe l ⊆ pe (a::l) := by
  cases l <;> simp [pe_step]

theorem pe_suffix (k l : List ℕ) : pe l ⊆ pe (k++l) := by
  induction k with
  | nil => rfl
  | cons a k ih => exact ih.trans (pe_cons_sub _ _)

theorem pe_inc {p : List ℕ} {a b : ℕ} (he : s(a,b) ∈ pe p) : a ∈ p ∧ b ∈ p := by
  induction p with
  | nil => simp at he
  | cons x p ih =>
    cases p with
    | nil => simp at he
    | cons y l =>
      rw [pe_step] at he
      rcases mem_insert.mp he with he | he
      · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

abbrev Reach (U : Edges) := Relation.ReflTransGen (fun a b : ℕ => s(a,b) ∈ U)

/-- Erase loops as the walk is read, retaining certified edges and vertices. -/
theorem simple_of_reach {a b : ℕ} {U : Edges} {D : ℕ → Prop} (h : Reach U a b)
    (hb : D b) (hs : ∀ ⦃u v⦄, s(u,v) ∈ U → D u) :
    ∃ q : List ℕ, q.head? = some a ∧ q.getLast? = some b ∧ q.Nodup ∧
      (∀ x ∈ q, D x) ∧ pe q ⊆ U := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], rfl, rfl, by simp, by simpa, by simp⟩
  | @head a c hac _ ih =>
    obtain ⟨q, hq, hlast, hn, hv, he⟩ := ih
    by_cases hm : a ∈ q
    · obtain ⟨k,l, rfl⟩ := List.append_of_mem hm
      refine ⟨a::l, rfl, ?_, (List.nodup_append.mp hn).2.1, ?_, (pe_suffix ..).trans he⟩
      · simpa [List.getLast?_append, List.getLast?_eq_some_getLast (l := a::l) (by simp)] using hlast
      · exact fun x hx => hv x (List.mem_append_right _ hx)
    · obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp hq
      exact ⟨a::c::l, rfl, by simpa using hlast, hn.cons hm,
        fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hs hac) (hv x),
        by rw [pe_step]; exact insert_subset hac he⟩

private theorem read_back {g : ℕ → ℕ} {U : Edges} {b : ℕ} (a : ℕ) (l : List ℕ)
    (hl : (a::l).getLast? = some b) (he : ∀ e ∈ pe (a::l), Sym2.map g e ∈ U) :
    Reach U (g b) (g a) := by
  induction l generalizing a with
  | nil => obtain rfl : a = b := by simpa using hl
           exact .refl
  | cons c l ih =>
    have h := ih c (by simpa using hl) (fun e h => he e (pe_cons_sub _ _ h))
    apply h.tail
    rw [Sym2.eq_swap]
    exact he s(a,c) (by simp [pe_step])

/-- Indexed simple group trace (one group when both ends have the same label). -/
structure Trace (g : ℕ → ℕ) (I : Finset ℕ) (p : List ℕ) where
  n : ℕ
  lab : ℕ → ℕ
  first : lab 0 = g (stop p)
  last : lab n = g (start p)
  inside : ∀ i ≤ n, lab i ∈ I
  inj : ∀ {i j}, i ≤ n → j ≤ n → lab i = lab j → i = j
  cross : ∀ i < n, s(lab i, lab (i+1)) ∈ (pe p).image (Sym2.map g)

private theorem pe_at (q : List ℕ) (i : ℕ) (hi : i+1 < q.length) :
    s(q[i],q[i+1]) ∈ pe q := by
  have hh : i < (List.zipWith (fun a b => s(a,b)) q q.tail).length := by simp; omega
  exact List.mem_toFinset.mpr (by simpa using List.getElem_mem hh)

theorem make_trace {g : ℕ → ℕ} {I : Finset ℕ} {p : List ℕ} (hl : 2 ≤ p.length)
    (hi : ∀ x ∈ p, g x ∈ I) : Nonempty (Trace g I p) := by
  have ha := core_info hl (Subset.rfl : p.toFinset ⊆ p.toFinset)
  let U := (pe p).image (Sym2.map g)
  have reach : Reach U (g (stop p)) (g (start p)) := by
    obtain ⟨l, eqn⟩ := List.head?_eq_some_iff.mp ha.2.2.1
    apply read_back (start p) l (by rw [← eqn]; exact ha.2.2.2)
    rw [← eqn]; exact fun e h => mem_image_of_mem _ h
  have hs {u v : ℕ} (h : s(u,v) ∈ U) : u ∈ I := by
    obtain ⟨e,he,eqn⟩ := mem_image.mp h
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.eq_iff.mp eqn with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hi x (pe_inc he).1
      · exact hi y (pe_inc he).2
  obtain ⟨q, hq, hq', hn, hv, he⟩ := simple_of_reach reach (hi _ (List.mem_toFinset.mp ha.1)) @hs
  have hpos : 0 < q.length := by cases q <;> simp_all
  let n := q.length - 1
  have bound {i : ℕ} (h : i ≤ n) : i < q.length := by dsimp [n] at h; omega
  let lab (i : ℕ) := (q[i]?).getD 0
  have val {i : ℕ} (h : i ≤ n) : lab i = q[i]'(bound h) := by simp [lab, List.getElem?_eq_getElem (bound h)]
  refine ⟨⟨n, lab, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [lab, ← List.head?_eq_getElem?, hq, Option.getD_some]
  · simp only [lab, n, ← List.getLast?_eq_getElem?, hq', Option.getD_some]
  · intro i hi; rw [val hi]; exact hv _ (List.getElem_mem _)
  · intro i j hi hj eqn
    exact congrArg Fin.val (hn.injective_get (show q.get ⟨i,bound hi⟩ = q.get ⟨j,bound hj⟩ by simpa [val hi,val hj] using eqn))
  · intro i hi
    rw [val hi.le, val (Nat.succ_le_of_lt hi)]
    exact he (pe_at q _ (bound (Nat.succ_le_of_lt hi)))

end EG184.RT
