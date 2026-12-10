import Submission.Power

/-! # Vertices and edges of the rooted subdivision step

A path vertex has a height: zero at an old `src`, `l+1` at an old `dst`,
with consecutive heights along each path. The parity of this height gives the
new bipartition. We use the height before orienting the edges, so that the
path-step index can also be read off from the endpoints.
-/
namespace E571.Tile.StepModel

variable (T : Tile)

/-- Only colors represented among the nonroots receive a fresh root. -/
abbrev Shade := {c : Bool // ∃ u : T.U, T.net.col (.inr u) = c}

def shade (u : T.U) : Shade T := ⟨T.net.col (.inr u), u, rfl⟩

abbrev Root := T.R ⊕ Shade T
abbrev Node (l : ℕ) := T.U ⊕ (T.E × Fin l)
abbrev Edge (l : ℕ) := T.U ⊕ (T.E × Fin (l+1))
abbrev Vertex (l : ℕ) := Root T ⊕ Node T l

variable (l : ℕ)

def oldV : T.R ⊕ T.U → Vertex T l
  | .inl r => .inl (.inl r)
  | .inr u => .inr (.inl u)

def anchor (c : Shade T) : Vertex T l := .inl (.inr c)

def mid (e : T.E) (j : Fin l) : Vertex T l := .inr (.inr (e,j))

def route (e : T.E) : Fin (l+2) → Vertex T l :=
  Net.along (oldV T l (T.net.src e)) (oldV T l (T.net.dst e)) (mid T l e)

@[simp] theorem route_zero (e : T.E) : route T l e 0 = oldV T l (T.net.src e) := rfl
@[simp] theorem route_last (e : T.E) :
    route T l e (Fin.last (l+1)) = oldV T l (T.net.dst e) := Net.along_last ..
@[simp] theorem route_mid (e : T.E) (j : Fin l) :
    route T l e j.castSucc.succ = mid T l e j := Net.along_mid ..

/-- The two ends in construction order (not necessarily in color order). -/
def ends : Edge T l → Vertex T l × Vertex T l
  | .inl u => (anchor T l (shade T u), oldV T l (.inr u))
  | .inr (e,i) => (route T l e i.castSucc, route T l e i.succ)

private def level (l : ℕ) (b : Bool) : ℕ := if b then l+1 else 0

def height : Vertex T l → ℕ
  | .inl (.inl r) => level l (T.net.col (.inl r))
  | .inl (.inr c) => level l c.val + 1
  | .inr (.inl u) => level l (T.net.col (.inr u))
  | .inr (.inr (_,j)) => j.val + 1

@[simp] private theorem height_old (v : T.R ⊕ T.U) :
    height T l (oldV T l v) = level l (T.net.col v) := by cases v <;> rfl

@[simp] theorem height_route (e : T.E) (i : Fin (l+2)) :
    height T l (route T l e i) = i.val := by
  refine Fin.cases ?_ (Fin.lastCases ?_ (fun j => ?_)) i
  · simp [T.net.color_src, level]
  · change height T l (route T l e (Fin.last (l+1))) = l+1
    simp [T.net.color_dst, level]
  · rw [route_mid]; rfl

private def bit (n : ℕ) : Bool := decide (n % 2 = 1)

private theorem bit_ne_succ (n : ℕ) : bit n ≠ bit (n+1) := by
  by_cases h : n % 2 = 1
  · have h' : (n+1) % 2 ≠ 1 := by omega
    simp [bit, h, h']
  · have h' : (n+1) % 2 = 1 := by omega
    simp [bit, h, h']

def color (x : Vertex T l) : Bool := bit (height T l x)

theorem colors_ne (d : Edge T l) : color T l (ends T l d).1 ≠ color T l (ends T l d).2 := by
  rcases d with u | ⟨e,i⟩
  · exact (bit_ne_succ (level l (T.net.col (.inr u)))).symm
  · simpa [ends, color] using bit_ne_succ i.val

/-- Project an interior vertex back to a chosen endpoint of its old edge.
Using `src` on the first end of a step and `dst` on the second end recovers
both old endpoints, even when the path has just one step. -/
def back (endpoint : T.E → T.R ⊕ T.U) : Vertex T l → Option (T.R ⊕ T.U)
  | .inl (.inl r) => some (.inl r)
  | .inl (.inr _) => none
  | .inr (.inl u) => some (.inr u)
  | .inr (.inr (e,_)) => some (endpoint e)

@[simp] private theorem back_old (endpoint : T.E → T.R ⊕ T.U) (v : T.R ⊕ T.U) :
    back T l endpoint (oldV T l v) = some v := by cases v <;> rfl

@[simp] theorem back_first (e : T.E) (i : Fin (l+1)) :
    back T l T.net.src (route T l e i.castSucc) = some (T.net.src e) := by
  cases i using Fin.cases with
  | zero => simp only [Fin.castSucc_zero, route_zero, back_old]
  | succ j => change back T l T.net.src (route T l e j.castSucc.succ) = _
              rw [route_mid]; rfl

@[simp] theorem back_second (e : T.E) (i : Fin (l+1)) :
    back T l T.net.dst (route T l e i.succ) = some (T.net.dst e) := by
  cases i using Fin.lastCases with
  | last => change back T l T.net.dst (route T l e (Fin.last (l+1))) = _
            rw [route_last, back_old]
  | cast j => rw [route_mid]; rfl

private theorem star_ne_path (u : T.U) (e : T.E) (i : Fin (l+1)) :
    s(anchor T l (shade T u), oldV T l (.inr u)) ≠
      s(route T l e i.castSucc, route T l e i.succ) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨ha,_⟩ | ⟨ha,_⟩
  · have := congrArg (back T l T.net.src) ha
    rw [back_first] at this
    cases this
  · have := congrArg (back T l T.net.dst) ha
    rw [back_second] at this
    cases this

private theorem path_inj {e f : T.E} {i j : Fin (l+1)}
    (h : s(route T l e i.castSucc, route T l e i.succ) =
         s(route T l f j.castSucc, route T l f j.succ)) : (e,i) = (f,j) := by
  rcases Sym2.eq_iff.mp h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · apply Prod.ext
    · apply T.net.unique
      exact Prod.ext (by simpa using congrArg (back T l T.net.src) ha)
        (by simpa using congrArg (back T l T.net.dst) hb)
    · apply Fin.ext
      simpa using congrArg (height T l) ha
  · have ha' := congrArg (height T l) ha
    have hb' := congrArg (height T l) hb
    simp at ha' hb'
    omega

theorem ends_inj : Function.Injective (fun d : Edge T l => s((ends T l d).1, (ends T l d).2)) := by
  rintro (u | ⟨e,i⟩) (v | ⟨f,j⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_,hb⟩ | ⟨ha,_⟩
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj hb))
    · cases ha
  · exact (star_ne_path T l u f j h).elim
  · exact (star_ne_path T l v e i h.symm).elim
  · exact congrArg Sum.inr (path_inj T l h)

/-- Reverse exactly the construction edges whose first end has color `true`. -/
private def ordered (d : Edge T l) : Vertex T l × Vertex T l :=
  if color T l (ends T l d).1 then (ends T l d).swap else ends T l d

private theorem ordered_pair (d : Edge T l) :
    s((ordered T l d).1, (ordered T l d).2) = s((ends T l d).1, (ends T l d).2) := by
  unfold ordered
  split
  · exact Sym2.eq_swap
  · rfl

def net : Net (Vertex T l) (Edge T l) where
  col := color T l
  src d := (ordered T l d).1
  dst d := (ordered T l d).2
  color_src d := by
    have h := colors_ne T l d
    cases ha : color T l (ends T l d).1 <;> cases hb : color T l (ends T l d).2 <;>
      simp_all [ordered]
  color_dst d := by
    have h := colors_ne T l d
    cases ha : color T l (ends T l d).1 <;> cases hb : color T l (ends T l d).2 <;>
      simp_all [ordered]
  unique := by
    intro d f h
    change ordered T l d = ordered T l f at h
    apply ends_inj T l
    dsimp only
    rw [← ordered_pair T l d, ← ordered_pair T l f, h]

theorem net_pair (d : Edge T l) :
    s((net T l).src d, (net T l).dst d) = s((ends T l d).1, (ends T l d).2) := ordered_pair T l d

end E571.Tile.StepModel
