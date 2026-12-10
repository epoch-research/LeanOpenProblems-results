import Mathlib
import Submission.HN8.TwoList

/-!
# A winding obstruction on a triangulated grid

Horizontal edge `(x,y) → (x+1,y)`, vertical edge `(x,y) → (x,y+1)`, and
slanted edge `(x+1,y) → (x,y+1)` form the lower-left triangles of the integer
mesh `x+y ≤ n`.  Integrals on the slanted edges and vertical left boundary
vanish.  A nonzero integral along the horizontal bottom boundary thus forces
nonzero circulation on at least one elementary triangle. This elementary
version does not require any theorem about topological dimension.
-/

namespace HNGrid
open Finset

theorem grid_winding {n : ℕ} (h v d : ℕ → ℕ → ℤ)
    (hb : (∑ x ∈ range n, h x 0) ≠ 0)
    (hl : ∀ y < n, v 0 y = 0)
    (hd : ∀ x y, x+y+1 = n → d x y = 0) :
    (∃ x y, x+y < n ∧ h x y + d x y ≠ v x y) ∨
    (∃ x y, x+y+1 < n ∧ v (x+1) y ≠ d x y + h x (y+1)) := by
  by_contra! hflat
  obtain ⟨hlo, hhi⟩ := hflat
  let P : ℕ → ℕ → ℤ := fun x y ↦ (∑ i ∈ range x, h i 0) + ∑ j ∈ range y, v x j
  have vp (x y : ℕ) : P x (y+1) = P x y + v x y := by
    simp [P, Finset.sum_range_succ, add_assoc]
  have hp (x y : ℕ) (hxy : x+y < n) : P (x+1) y = P x y + h x y := by
    induction y with
    | zero => simp [P, Finset.sum_range_succ]
    | succ j ih =>
      have h0 := hlo x j (by omega)
      have h1 := hhi x j (by omega)
      have h2 := ih (by omega)
      rw [vp, vp x]
      omega
  have hpD (x y : ℕ) (hxy : x+y+1 = n) : P (x+1) y = P x (y+1) := by
    rw [vp, hp x y (by omega)]
    have := hlo x y (by omega)
    rw [hd x y hxy, add_zero] at this
    rw [this]
  have hdiag (x y : ℕ) (hxy : x+y = n) : P x y = P 0 n := by
    induction x generalizing y with
    | zero => simp_all
    | succ x ih =>
      calc
        P (x+1) y = P x (y+1) := hpD x y (by omega)
        _ = P 0 n := ih (y+1) (by omega)
  have hbad := hdiag n 0 (by omega)
  have hsum : ∑ j ∈ range n, v 0 j = 0 := Finset.sum_eq_zero fun j hj ↦ hl j (Finset.mem_range.mp hj)
  exact hb (by simpa [P, hsum] using hbad)

/-- `along w a ns` sums an oriented edge weight along the vertex sequence `a::ns`.
`ns` stores the subsequent vertices, including the endpoint when nonempty. -/
def along {α : Type*} (w : α → α → ℤ) (a : α) : List α → ℤ
  | [] => 0
  | b::xs => w a b + along w b xs

/-- Edge walk with a prescribed endpoint and arbitrary symmetric or directed edge relation. -/
def Chain {α : Type*} (r : α → α → Prop) (a : α) : List α → α → Prop
  | [], b => a = b
  | x::xs, b => r a x ∧ Chain r x xs b

namespace EdgeIntegral
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

def walk (w : V → V → ℤ) : {a b : V} → G.Walk a b → ℤ
  | _, _, .nil => 0
  | a, _, @Walk.cons _ _ _ b _ _ p => w a b + walk w p

@[simp] theorem walk_concat (w : V → V → ℤ) {a b c : V} (p : G.Walk a b) (e : G.Adj b c) :
    walk w (p.concat e) = walk w p + w b c := by
  induction p with
  | nil => simp [Walk.concat, walk]
  | cons _ _ ih => simp only [Walk.concat_cons, walk, ih, add_assoc]

/-- Antisymmetric weights are exact on a forest: their sums along arbitrary walks are
controlled by the unique simple path. This is the only fact about fundamental groups
needed in the fine-grid argument. -/
theorem path_weight_step (hG : G.IsAcyclic) (w : V → V → ℤ)
    (hw : ∀ a b, w a b = -w b a) {s a b : V} (p : G.Path s a) (q : G.Path s b)
    (e : G.Adj a b) : walk w p.1 + w a b = walk w q.1 := by
  classical
  by_cases ha : a ∈ q.1.support
  · rw [hG.path_concat p.2 q.2 e ha, walk_concat]
  · have hb := hG.mem_support_of_ne_mem_support_of_adj_of_isPath p.2 q.2 e ha
    rw [hG.path_concat q.2 p.2 e.symm hb, walk_concat, hw a b]
    omega

theorem chain_from_path (hG : G.IsAcyclic) (w : V → V → ℤ)
    (hw : ∀ a b, w a b = -w b a) {s a b : V} (p : G.Path s a) (q : G.Path s b)
    (xs : List V) (hxs : Chain G.Adj a xs b) :
    walk w p.1 + along w a xs = walk w q.1 := by
  classical
  induction xs generalizing a with
  | nil =>
    have hab : a = b := hxs
    subst a
    have h := (hG.subsingleton_path s b).elim p q
    simp [h, along]
  | cons c xs ih =>
    obtain ⟨hac,hcb⟩ := hxs
    let r : G.Path s c := (p.1.concat hac).toPath
    have h := path_weight_step hG w hw p r hac
    have h' := ih r hcb
    simp only [along]
    omega

theorem chain_to_walk {a b : V} {xs : List V} (hxs : Chain G.Adj a xs b) :
    Nonempty (G.Walk a b) := by
  induction xs generalizing a with
  | nil => have hab : a = b := hxs; subst a; exact ⟨.nil⟩
  | cons c xs ih => obtain ⟨e,h⟩ := hxs; obtain ⟨p⟩ := ih h; exact ⟨p.cons e⟩

theorem triangle_integral (hG : G.IsAcyclic) (w : V → V → ℤ)
    (hw : ∀ a b, w a b = -w b a) {a b c : V} {p q s : List V}
    (hp : Chain G.Adj a p b) (hq : Chain G.Adj b q c) (hs : Chain G.Adj a s c) :
    along w a p + along w b q = along w a s := by
  classical
  obtain ⟨wp⟩ := chain_to_walk hp
  obtain ⟨ws⟩ := chain_to_walk hs
  let zero : G.Path a a := ⟨.nil, Walk.IsPath.nil⟩
  have hh1 := chain_from_path hG w hw zero wp.toPath p hp
  have hh2 := chain_from_path hG w hw wp.toPath ws.toPath q hq
  have hh3 := chain_from_path hG w hw zero ws.toPath s hs
  omega
end EdgeIntegral
/-- Net number of crossings of the oriented side `0→1` in a triangle of three labels. -/
def step (a b : Fin 3) : ℤ :=
  (if a=0 ∧ b=1 then 1 else 0) - (if b=0 ∧ a=1 then 1 else 0)

theorem step_skew (a b : Fin 3) : step a b = -step b a := by unfold step; ring

def isOne (a : Fin 3) : ℤ := if a = 1 then 1 else 0

theorem step_pot (s a b : Fin 3) (ha : a ≠ s) (hb : b ≠ s) :
    step a b = if s = 2 then isOne b - isOne a else 0 := by
  revert ha hb
  fin_cases s <;> fin_cases a <;> fin_cases b <;> decide

def Cross {A : Type*} (f : A → Fin 3) (a : A) (xs : List A) : ℤ :=
  along (fun u v ↦ step (f u) (f v)) a xs

/-- If an edge path misses a side-label, its winding depends just on its endpoints. -/
theorem cross_boundary {A : Type*} {f : A → Fin 3} {a b : A} {xs : List A} (s : Fin 3)
    (hc : Chain (fun _ _ ↦ True) a xs b) (hs : ∀ u ∈ a::xs, f u ≠ s) :
    Cross f a xs = if s = 2 then isOne (f b) - isOne (f a) else 0 := by
  induction xs generalizing a with
  | nil =>
    have := (show a=b from hc)
    simp [Cross, along, this]
  | cons u xs ih =>
    obtain ⟨_,hc'⟩ := hc
    have hu := ih hc' (fun v hv ↦ hs v (List.mem_cons_of_mem _ hv))
    change step (f a) (f u) + Cross f u xs = _
    rw [hu, step_pot s _ _ (hs a (by simp)) (hs u (by simp))]
    split <;> omega

/-- The data of a labeled triangulated grid, with an edge path for each type of edge.
Outside the finite domain `x+y ≤ n` the data may be dummy. -/
structure Labels (A : Type*) where
  start : ℕ → ℕ → A
  horiz : ℕ → ℕ → List A
  vert  : ℕ → ℕ → List A
  diag  : ℕ → ℕ → List A

namespace Labels
variable {A : Type*} (L : Labels A)

structure Boundary (n : ℕ) (f : A → Fin 3) : Prop where
  bot : ∀ x < n, ∀ t ∈ L.start x 0 :: L.horiz x 0, f t ≠ 2
  left : ∀ y < n, ∀ t ∈ L.start 0 y :: L.vert 0 y, f t ≠ 1
  slant : ∀ x y, x+y+1=n → ∀ t ∈ L.start (x+1) y :: L.diag x y, f t ≠ 0
  source : f (L.start 0 0) = 0
  target : f (L.start n 0) = 1

structure Ends (n : ℕ) : Prop where
  horiz : ∀ x y, x+y < n → Chain (fun _ _ ↦ True) (L.start x y) (L.horiz x y) (L.start (x+1) y)
  vert : ∀ x y, x+y < n → Chain (fun _ _ ↦ True) (L.start x y) (L.vert x y) (L.start x (y+1))
  diag : ∀ x y, x+y < n → Chain (fun _ _ ↦ True) (L.start (x+1) y) (L.diag x y) (L.start x (y+1))

/-- Local nonzero winding using side omission only. -/
theorem has_winding {n : ℕ} {f : A → Fin 3} (hE : L.Ends n) (hB : L.Boundary n f) :
    (∃ x y, x+y<n ∧ Cross f (L.start x y) (L.horiz x y) +
          Cross f (L.start (x+1) y) (L.diag x y) ≠ Cross f (L.start x y) (L.vert x y)) ∨
    (∃ x y, x+y+1<n ∧ Cross f (L.start (x+1) y) (L.vert (x+1) y) ≠
          Cross f (L.start (x+1) y) (L.diag x y) + Cross f (L.start x (y+1)) (L.horiz x (y+1))) := by
  apply grid_winding
  · have htel (m : ℕ) (hm : m ≤ n) :
        (∑ x ∈ range m, Cross f (L.start x 0) (L.horiz x 0))
        = isOne (f (L.start m 0)) - isOne (f (L.start 0 0)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hc := cross_boundary 2 (hE.horiz m 0 (by omega)) (hB.bot m (by omega))
        rw [sum_range_succ, ih (by omega), hc]
        simp only [ite_true]
        omega
    simp [htel n le_rfl, hB.source, hB.target, isOne]
  · intro y hy
    simpa using cross_boundary 1 (hE.vert 0 y (by omega)) (hB.left y hy)
  · intro x y hxy
    simpa using cross_boundary 0 (hE.diag x y (by omega)) (hB.slant x y hxy)
end Labels

/-- A face carries paths in a graph on hues `V`. Each hue on this face has a consistent
side-label. Different faces are allowed to realize the same hue in different components
and with different side-labels. This separation is essential in the application. -/
structure LocalFace {A V : Type*} (hue : A → V) (f : A → Fin 3)
    (a b c : A) (p q t : List A) where
  graph : SimpleGraph V
  dye   : V → Fin 3
  ab : Chain graph.Adj (hue a) (p.map hue) (hue b)
  bc : Chain graph.Adj (hue b) (q.map hue) (hue c)
  ac : Chain graph.Adj (hue a) (t.map hue) (hue c)
  codeAB : ∀ z ∈ a::p, f z = dye (hue z)
  codeBC : ∀ z ∈ b::q, f z = dye (hue z)
  codeAC : ∀ z ∈ a::t, f z = dye (hue z)

private theorem cross_project {A V : Type*} {hue : A → V} {f : A → Fin 3}
    {g : V → Fin 3} {a : A} {xs : List A}
    (hh : ∀ z ∈ a::xs, f z = g (hue z)) :
    Cross f a xs = Cross g (hue a) (xs.map hue) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih =>
    change step (f a) (f b) + Cross f b xs =
        step (g (hue a)) (g (hue b)) + Cross g (hue b) (xs.map hue)
    rw [hh a (by simp), hh b (by simp), ih (fun z hz ↦ hh z (List.mem_cons_of_mem _ hz))]

theorem LocalFace.flat {A V : Type*} {hue : A → V} {f : A → Fin 3} {a b c : A}
    {p q t : List A} (F : LocalFace hue f a b c p q t) (hG : F.graph.IsAcyclic) :
    Cross f a p + Cross f b q = Cross f a t := by
  rw [cross_project F.codeAB, cross_project F.codeBC, cross_project F.codeAC]
  exact EdgeIntegral.triangle_integral hG (fun u v ↦ step (F.dye u) (F.dye v))
    (fun _ _ ↦ step_skew _ _) F.ab F.bc F.ac

/-- Contact-cycle extraction on a finite triangular mesh. Each oriented mesh edge has a
chosen path of hues. On either of its incident faces, actual steps must be edges in the
respective local graph. Thus we can take those graphs to consist solely of good-normal
contact edges of the profile. The outer side-color assumptions force a cycle in one of
the face graphs, with no topological dimension theorem or hypotheses on the faraway
occurrences of labels. -/
theorem Labels.exists_cyclic_face {A V : Type*} (L : Labels A) {n : ℕ}
    {hue : A → V} {f : A → Fin 3} (hE : L.Ends n) (hB : L.Boundary n f)
    (lower : (x y : ℕ) → x+y < n → LocalFace hue f (L.start x y)
      (L.start (x+1) y) (L.start x (y+1)) (L.horiz x y) (L.diag x y) (L.vert x y))
    (upper : (x y : ℕ) → x+y+1 < n → LocalFace hue f (L.start (x+1) y)
      (L.start x (y+1)) (L.start (x+1) (y+1))
      (L.diag x y) (L.horiz x (y+1)) (L.vert (x+1) y)) :
    (∃ x y, ∃ h : x+y < n, ¬ (lower x y h).graph.IsAcyclic) ∨
    (∃ x y, ∃ h : x+y+1 < n, ¬ (upper x y h).graph.IsAcyclic) := by
  rcases L.has_winding hE hB with ⟨x,y,h,nh⟩ | ⟨x,y,h,nh⟩
  · left
    exact ⟨x,y,h, fun hacyc ↦ nh ((lower x y h).flat hacyc)⟩
  · right
    exact ⟨x,y,h, fun hacyc ↦ nh ((upper x y h).flat hacyc).symm⟩

end HNGrid
