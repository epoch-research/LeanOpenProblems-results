import Submission.Interfaces

/-! Path operations for the packing argument. We keep edge multiplicities so that
rotating a suffix is an exact exchange of one edge for another. -/
namespace EG184.PP

/-- Consecutive unordered pairs, with multiplicity. -/
def links (l : List ℕ) : Multiset (Sym2 ℕ) :=
  ↑(List.zipWith (fun a b => s(a,b)) l l.tail)

@[simp] theorem links_nil : links [] = 0 := rfl
@[simp] theorem links_single (x : ℕ) : links [x] = 0 := rfl
@[simp] theorem links_cons (x y : ℕ) (l : List ℕ) :
    links (x :: y :: l) = s(x,y) ::ₘ links (y :: l) := rfl

theorem links_append {l r : List ℕ} {a b : ℕ} (ha : l.getLast? = some a)
    (hb : r.head? = some b) :
    links (l ++ r) = s(a,b) ::ₘ (links l + links r) := by
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hb
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    cases l with
    | nil => obtain rfl : x = a := by simpa using ha
             simp
    | cons y l =>
      have h := ih (by simpa using ha)
      change s(x,y) ::ₘ links ((y :: l) ++ b :: r) = _
      rw [h, links_cons, Multiset.cons_add, Multiset.cons_swap s(x,y) s(a,b)]

@[simp] theorem links_reverse (l : List ℕ) : links l.reverse = links l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [List.reverse_cons, links_append (a := y) (b := x) (by simp) rfl,
        ih, links_single, add_zero, links_cons, Sym2.eq_swap (a := y) (b := x)]

theorem links_toFinset (l : List ℕ) : (links l).toFinset = pe l := rfl

/-- Nonempty oriented simple paths, including the one-vertex paths. -/
structure Piece (V : Finset ℕ) where
  word : List ℕ
  start : ℕ
  stop : ℕ
  first : word.head? = some start
  last : word.getLast? = some stop
  nodup : word.Nodup
  verts : ∀ x ∈ word, x ∈ V

namespace Piece
variable {V : Finset ℕ}

def trivial (x : ℕ) (hx : x ∈ V) : Piece V :=
  ⟨[x], x, x, rfl, rfl, by simp, by simpa⟩

/-- Extend at the stop if the new vertex is missing. -/
theorem extend (p : Piece V) {v : ℕ} (hv : v ∈ V) (hm : v ∉ p.word) :
    ∃ q : Piece V, q.start = p.start ∧ q.stop = v ∧
      links q.word = s(v,p.stop) ::ₘ links p.word := by
  let q : Piece V := {
    word := p.word ++ [v], start := p.start, stop := v
    first := by simp [p.first]
    last := by simp
    nodup := by
      simp only [List.nodup_append, p.nodup, List.nodup_singleton, true_and,
        List.mem_singleton]
      rintro x hx y rfl he
      exact hm (he ▸ hx)
    verts := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact p.verts _ hx
      · simpa [List.mem_singleton.mp hx] using hv }
  refine ⟨q, rfl, rfl, ?_⟩
  change links (p.word ++ [v]) = _
  rw [links_append p.last rfl, links_single, add_zero, Sym2.eq_swap]

/-- With `v` in the path, reverse the nonempty suffix after `v`. This replaces
`vz` by the edge from `v` to the old stop and makes `z` the new stop. -/
theorem turn (p : Piece V) {v : ℕ} (hm : v ∈ p.word) (hne : p.stop ≠ v) :
    ∃ (z : ℕ) (q : Piece V) (m : Multiset (Sym2 ℕ)), z ≠ v ∧
      q.start = p.start ∧ q.stop = z ∧ links p.word = s(v,z) ::ₘ m ∧
      links q.word = s(v,p.stop) ::ₘ m := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem hm
  cases r with
  | nil =>
    exact (hne (by simpa [hr] using p.last.symm)).elim
  | cons z r =>
    let a := l ++ [v]
    let b := z :: r
    have hw : p.word = a ++ b := by simpa [a, b] using hr
    have ha : a.getLast? = some v := by simp [a]
    have hb : b.head? = some z := rfl
    have hlast : b.getLast? = some p.stop := by
      rw [← p.last, hw, List.getLast?_append,
        List.getLast?_eq_some_getLast (l := b) (by simp [b])]; rfl
    have equi : (a ++ b.reverse).Perm p.word := hw ▸ (List.reverse_perm b).append_left a
    have hstart : a.head? = some p.start := by
      rw [← p.first, hw, List.head?_append (l := a) (l' := b),
        List.head?_eq_some_head (l := a) (by simp [a])]; rfl
    let q : Piece V := {
      word := a ++ b.reverse, start := p.start, stop := z
      first := by simp [hstart]
      last := by simp [hb]
      nodup := equi.nodup_iff.mpr p.nodup
      verts := fun x hx => p.verts x (equi.mem_iff.mp hx) }
    have hz : z ≠ v := by
      have hd := p.nodup
      rw [hr] at hd
      exact fun he => (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1 (by simp [he])
    refine ⟨z, q, links a + links b, hz, rfl, rfl, hw ▸ links_append ha hb, ?_⟩
    change links (a ++ b.reverse) = _
    rw [links_append ha (by simpa using hlast : b.reverse.head? = some p.stop), links_reverse]

end Piece
end EG184.PP
