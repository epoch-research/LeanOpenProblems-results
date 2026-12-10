import Submission.Core

/-! # Paying for cycles in a bipartite trail

A cyclic word lists edge sources; its initial vertex is *not* repeated at the end.
The two-step descent count is invariant under the choice of initial vertex. On
popping an even simple cycle, one parity chain closes nontrivially and pays for
the cycle; the other pays for the new turn in the remaining trail.
-/
namespace EG.Pop

/-- The undirected edges in cyclic order, including the edge across the seam. -/
def closedEdges (l : List ℕ) := links (l ++ [l.headD 0])

/-- Charge for passing from neighbor `a` to neighbor `b` through a vertex. -/
def jump (a b : ℕ) : ℕ := if b < a then 1 else 0

/-- Total two-step descents on a cyclic word. -/
def descents (l : List ℕ) := (List.zipWith jump l (l.rotate 2)).sum

theorem descents_rotate (l : List ℕ) (n : ℕ) : descents (l.rotate n) = descents l := by
  have h : (l.rotate n).rotate 2 = (l.rotate 2).rotate n := by simp [Nat.add_comm]
  rw [descents, h, ← List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  exact (List.rotate_perm _ _).sum_eq

private theorem descents_swap (u v : List ℕ) : descents (u ++ v) = descents (v ++ u) := by
  simpa only [List.rotate_append_length_eq] using (descents_rotate (u ++ v) u.length).symm

private theorem jump_triangle (a b c : ℕ) : jump a c ≤ jump a b + jump b c := by
  unfold jump; split_ifs <;> omega

private theorem jump_return {x y : ℕ} (h : x ≠ y) : 1 ≤ jump x y + jump y x := by
  unfold jump; split_ifs <;> omega

/-- Count linear turns, with the previous two vertices already in hand. -/
private def scan (a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: t => jump a c + scan b c t

private theorem scan_zip (a b : ℕ) (t : List ℕ) (c d : ℕ) :
    scan a b (t ++ [c,d]) = (List.zipWith jump (a :: b :: t) (t ++ [c,d])).sum := by
  induction t generalizing a b with
  | nil => rfl
  | cons e t ih => simp [scan, ih]

private theorem descents_scan (a b : ℕ) (t : List ℕ) :
    descents (a :: b :: t) = scan a b (t ++ [a,b]) := by
  rw [scan_zip]; simp [descents, List.rotate_cons_succ]

/-- On an even prefix, the two parity chains each dominate the direct comparison
of their endpoints. -/
private theorem compress (u : List ℕ) (he : u.length % 2 = 0) (a b c d : ℕ) :
    jump a c + jump b d ≤ scan a b (u ++ [c,d]) := by
  match u with
  | [] => simp [scan]
  | [_] => simp at he
  | e :: f :: u =>
    simp only [List.length_cons] at he
    have hu := compress u (by omega) e f c d
    have h₁ := jump_triangle a e c
    have h₂ := jump_triangle b f d
    simp only [List.cons_append, scan]; omega

/-- The removed even word is `x,b,y,c,...` with `y ≠ x`. Align the old and new
scans at its end (`x,d`). The chain via `y` makes a nonconstant return to `x`;
the chain through `b,c` dominates the comparison from the predecessor to `d`. -/
private theorem splice_scan (x b y c d : ℕ) (m : List ℕ) (he : m.length % 2 = 0)
    (hxy : x ≠ y) (r : List ℕ) (a e : ℕ) :
    1 + scan a e (r ++ [x,d]) ≤ scan a e (r ++ x :: b :: y :: c :: (m ++ [x,d])) := by
  induction r generalizing a e with
  | nil =>
    have hc := compress m he y c x d
    have hx := jump_return hxy
    have h₁ := jump_triangle e b d
    have h₂ := jump_triangle b c d
    simp only [List.nil_append, scan]; omega
  | cons z r ih =>
    have h := ih e z
    simp only [List.cons_append, scan]; omega

private theorem splice_descents (x b y c d : ℕ) (m r : List ℕ) (he : m.length % 2 = 0)
    (hxy : x ≠ y) :
    1 + descents (x :: d :: r) ≤ descents ((x :: b :: y :: c :: m) ++ (x :: d :: r)) := by
  rw [descents_swap]
  simp only [List.cons_append, descents_scan, List.append_assoc]
  exact splice_scan x b y c d m he hxy r x d

private theorem whole_descents (x b y c : ℕ) (m : List ℕ) (he : m.length % 2 = 0)
    (hxy : x ≠ y) : 1 ≤ descents (x :: b :: y :: c :: m) := by
  have hc := compress m he y c x b
  have hx := jump_return hxy
  simp only [descents_scan, List.cons_append, scan]; omega

private theorem bool_return {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : c = a := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A path whose ends have the same color has even edge length. -/
private theorem path_even (χ : ℕ → Bool) (z : ℕ) (u : List ℕ) (a : ℕ) (haz : χ a = χ z)
    (hc : ∀ i j, s(i,j) ∈ links (a :: (u ++ [z])) → χ i ≠ χ j) : (u.length + 1) % 2 = 0 := by
  match u with
  | [] => exact (hc a z (by simp [links]) haz).elim
  | [_] => simp
  | b :: c :: u =>
    have hab := hc a b (by simp [links])
    have hbc := hc b c (by simp [links])
    have hu := path_even χ z u c ((bool_return hab hbc).trans haz)
      (fun i j h => hc i j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    simp only [List.length_cons]; omega

/-- Neither loops nor undirected backtracks are legal. Thus a nonempty properly
colored trail has even length at least four. -/
private theorem cycle_shape (χ : ℕ → Bool) (x : ℕ) (t : List ℕ)
    (hn : (closedEdges (x :: t)).Nodup)
    (hc : ∀ i j, s(i,j) ∈ closedEdges (x :: t) → χ i ≠ χ j) :
    ∃ b y c m, t = b :: y :: c :: m ∧ m.length % 2 = 0 := by
  have he := path_even χ x t x rfl hc
  match t with
  | [] => simp at he
  | [b] => simp [closedEdges, links, Sym2.eq_swap] at hn
  | [b,y] => simp at he
  | b :: y :: c :: m =>
    refine ⟨b,y,c,m,rfl,?_⟩
    simp only [List.length_cons] at he; omega

/-- A simple block can be bought for one. It earns that unit both as a whole word
and when cut out before a remaining word `x :: d :: r` (the latter word need not
itself be simple). -/
theorem cycle_charge (χ : ℕ → Bool) {x : ℕ} {t : List ℕ} (hs : (x :: t).Nodup)
    (hn : (closedEdges (x :: t)).Nodup)
    (hc : ∀ i j, s(i,j) ∈ closedEdges (x :: t) → χ i ≠ χ j) :
    Pay (closedEdges (x :: t)).toFinset 1 ∧ 1 ≤ descents (x :: t) ∧
      ∀ d r, 1 + descents (x :: d :: r) ≤ descents ((x :: t) ++ (x :: d :: r)) := by
  obtain ⟨b,y,c,m,rfl,he⟩ := cycle_shape χ x t hn hc
  have hxy : x ≠ y := fun h => (List.nodup_cons.mp hs).1 (by simp [h])
  exact ⟨Pay.cycle x _ hs (by simp), whole_descents x b y c m he hxy,
    fun d r => splice_descents x b y c d m r he hxy⟩

private theorem links_cut (u : List ℕ) (z : ℕ) (w : List ℕ) :
    links (u ++ z :: w) = links (u ++ [z]) ++ links (z :: w) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u => exact congrArg (s(a,b) :: ·) ih

private theorem edges_cut (x : ℕ) (u : List ℕ) (y : ℕ) (v : List ℕ) :
    closedEdges ((x :: u) ++ (y :: v)) =
      links ((x :: u) ++ [y]) ++ links ((y :: v) ++ [x]) := by
  change links (((x :: u) ++ (y :: v)) ++ [x]) = _
  rw [List.append_assoc]
  exact links_cut (x :: u) y (v ++ [x])

private theorem edges_swap (p q : List ℕ) :
    (closedEdges (p ++ q)).Perm (closedEdges (q ++ p)) := by
  cases p with
  | nil => simp
  | cons x p =>
    cases q with
    | nil => simp
    | cons y q => rw [edges_cut, edges_cut]; exact List.perm_append_comm

private theorem edges_glue (x : ℕ) (t r : List ℕ) :
    closedEdges ((x :: t) ++ (x :: r)) = closedEdges (x :: t) ++ closedEdges (x :: r) :=
  edges_cut x t x r

/-- In a nonsimple word, take a repeated vertex with a simple block between its
occurrences. Looking first in the tail leaves a nodup tail in the other case. -/
private theorem find_block (l : List ℕ) (hn : ¬ l.Nodup) :
    ∃ p x s t, l = p ++ ((x :: s) ++ (x :: t)) ∧ (x :: s).Nodup := by
  induction l with
  | nil => simp at hn
  | cons x l ih =>
    by_cases hl : l.Nodup
    · have hx : x ∈ l := by simpa [hl] using hn
      obtain ⟨s,t,rfl⟩ := List.append_of_mem hx
      obtain ⟨hs,_,hd⟩ := List.nodup_append.mp hl
      exact ⟨[],x,s,t,rfl,List.nodup_cons.mpr ⟨fun h => hd x h x (by simp) rfl, hs⟩⟩
    · obtain ⟨p,y,s,t,rfl,hs⟩ := ih hl
      exact ⟨x :: p,y,s,t,rfl,hs⟩

/-- **Bipartite cycle erasure.** Every edge-nodup, properly two-colored closed
trail can be paid for by its cyclic two-step descents. For the empty word the
statement is `Pay ∅ 0`. Only cycles, never singleton edges, are purchased. -/
theorem pay (l : List ℕ) (χ : ℕ → Bool) (hn : (closedEdges l).Nodup)
    (hc : ∀ a b, s(a,b) ∈ closedEdges l → χ a ≠ χ b) :
    Pay (closedEdges l).toFinset (descents l) := by
  by_cases hs : l.Nodup
  · cases l with
    | nil => exact Pay.empty
    | cons x t =>
      obtain ⟨buy,whole,_⟩ := cycle_charge χ hs hn hc
      exact buy.weaken whole
  · obtain ⟨p,x,s,t,eq,hsx⟩ := find_block l hs
    let r := t ++ p
    have rot : ((x :: s) ++ (x :: t)) ++ p = (x :: s) ++ (x :: r) := List.append_assoc ..
    have perm : (closedEdges l).Perm (closedEdges (x :: s) ++ closedEdges (x :: r)) := by
      rw [eq, ← edges_glue, ← rot]; exact edges_swap ..
    have cost : descents l = descents ((x :: s) ++ (x :: r)) := by
      rw [eq, descents_swap p, rot]
    obtain ⟨hn₁,hn₂,hd⟩ := List.nodup_append'.mp (perm.nodup_iff.mp hn)
    have hc₁ (a b) (h : s(a,b) ∈ closedEdges (x :: s)) : χ a ≠ χ b :=
      hc a b (perm.mem_iff.mpr (List.mem_append_left _ h))
    have hc₂ (a b) (h : s(a,b) ∈ closedEdges (x :: r)) : χ a ≠ χ b :=
      hc a b (perm.mem_iff.mpr (List.mem_append_right _ h))
    obtain ⟨buy,_,cut⟩ := cycle_charge χ hsx hn₁ hc₁
    have drop : 1 + descents (x :: r) ≤ descents l := by
      rw [cost]
      cases hr : r with
      | nil => exact (hc₂ x x (by simp [hr, closedEdges, links]) rfl).elim
      | cons d v => exact cut d v
    have smaller : (x :: r).length < l.length := by
      simp only [eq, r, List.length_append, List.length_cons]; omega
    have rest := pay (x :: r) χ hn₂ hc₂
    rw [List.toFinset_eq_of_perm _ _ perm, List.toFinset_append]
    exact (Pay.add (List.disjoint_toFinset_iff_disjoint.mpr hd) buy rest).weaken drop
termination_by l.length
decreasing_by assumption

/-- Apply erasure to an edge-disjoint family. This uses the same `flatMap`
edge list and sum of budgets as in the output of the trail orientation. -/
theorem pay_trails (L : List (List ℕ)) (χ : ℕ → Bool) (hn : (L.flatMap closedEdges).Nodup)
    (hc : ∀ a b, s(a,b) ∈ L.flatMap closedEdges → χ a ≠ χ b) :
    Pay (L.flatMap closedEdges).toFinset (L.map descents).sum := by
  induction L with
  | nil => exact Pay.empty
  | cons l L ih =>
    rw [List.flatMap_cons] at hn hc ⊢
    obtain ⟨h₁,h₂,hd⟩ := List.nodup_append'.mp hn
    rw [List.toFinset_append, List.map_cons, List.sum_cons]
    exact Pay.add (List.disjoint_toFinset_iff_disjoint.mpr hd)
      (pay l χ h₁ fun a b h => hc a b (List.mem_append_left _ h))
      (ih h₂ fun a b h => hc a b (List.mem_append_right _ h))

end EG.Pop
