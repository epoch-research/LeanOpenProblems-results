import Submission.E713.PPRConflict

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Lifting a clean cyclic tuple. The Boolean side of an arc gives its
orientation; cyclic continuity identifies its opposite mover with the next
source, including at index 63. Thus no choice of a starting parity is needed. -/
namespace Erdos713Partial.Prism.PPR
variable {V I : Type} {G : SimpleGraph V} (s : Entries G I) (f : Cycles (graph s))

private def moving (b : Branch) := coord s ((graph s).src (f.1 b.2)) b.1
private def entry (b : Branch) := idx s (f.1 b.2) b.1
private def rung : Option Ix → V
  | none => s.w (entry s f (true,63))
  | some i => letter s (f.1 i)
private def rowName : Row → V := Sum.elim (moving s f) (rung s f)
private def special (b : Branch) : Bool := decide (b = (true,63))
private def witness (t : Branch × Bool) := s.pal (entry s f t.1) (special t.1) t.2

private theorem moving_color (b : Branch) : (s.color (moving s f b)).val ≤ 1 := by
  change (s.color (move s (f.1 b.2).1 (entry s f b))).val ≤ 1
  cases (f.1 b.2).1 <;> simp [move,s.cx,s.cy]

private theorem rung_color (o : Option Ix) : 2 ≤ (s.color (rung s f o)).val ∧
    (s.color (rung s f o)).val ≤ 3 := by
  cases o <;> simp [rung,letter,s.cw,s.cz]

private theorem moving_ne_rung (b : Branch) (o : Option Ix) : moving s f b ≠ rung s f o := by
  intro he; have hm := moving_color s f b; rw [he] at hm; have := (rung_color s f o).1; omega

private theorem row_ne_witness (r : Row) (a : Branch × Bool) : rowName s f r ≠ witness s f a := by
  intro he
  have hr : (s.color (rowName s f r)).val ≤ 3 := by
    rcases r with b | o
    · exact (moving_color s f b).trans (by decide)
    · exact (rung_color s f o).2
  rw [he] at hr; simp [witness,s.cp] at hr

private theorem adj_move (t : Bool) (i : I) (b e : Bool) : G.Adj (move s t i) (s.pal i b e) := by
  cases t
  · exact s.ax i b e
  · exact s.ay i b e

private theorem pal_inj (i : I) (b : Bool) : Function.Injective (s.pal i b) := by
  intro a e he
  cases a <;> cases e <;> try rfl
  · exact (s.pal_ne i b he).elim
  · exact (s.pal_ne i b he.symm).elim

variable [Fintype I] {h A B C : ℕ} {cap : EntryCap s h A B C} (hf : Clean (conflicts s cap) f)
include hf

private theorem moving_inj : Function.Injective (moving s f) := by
  intro a b he
  have hi : a.2 = b.2 := by
    by_contra hn; exact (hf _ _ hn).2 ⟨a.1,b.1,he⟩
  apply Prod.ext _ hi
  apply side_inj s (f.1 a.2).1 (f.1 a.2).2
  simpa only [moving, graph, ← hi] using he

private theorem rung_inj : Function.Injective (rung s f) := by
  rintro (_|i) (_|j) he
  · rfl
  · have hc := congrArg s.color he
    simp [rung,letter,s.cw,s.cz] at hc
  · have hc := congrArg s.color he
    simp [rung,letter,s.cw,s.cz] at hc
  · apply congrArg some; by_contra hn; exact (hf i j hn).1 (Or.inl he)

private theorem row_inj : Function.Injective (rowName s f) := by
  rintro (b|o) (b'|o') he
  · exact congrArg Sum.inl (moving_inj s f hf he)
  · exact (moving_ne_rung s f b o' he).elim
  · exact (moving_ne_rung s f b' o he.symm).elim
  · exact congrArg Sum.inr (rung_inj s f hf he)

private theorem witness_inj : Function.Injective (witness s f) := by
  rintro ⟨⟨r,i⟩,a⟩ ⟨⟨q,j⟩,b⟩ he
  have hit : Touch s (idx s (f.1 i) r) (idx s (f.1 j) q) :=
    ⟨special (q,j),b,special (r,i),a,he⟩
  have hij : i = j := by by_contra hn; exact (hf i j hn).1 (Or.inr ⟨r,q,hit⟩)
  subst j
  have hrq : r = q := by by_contra hn; exact separate s (f.1 i) hn hit
  subst q
  exact congrArg (fun e ↦ ((r,i),e)) (pal_inj s _ _ he)

/-- Both rails use the common letter except the last branch of the second
rail. That branch alone uses its private `w` and its other witness palette. -/
def placement : Placement G where
  row := ⟨rowName s f,row_inj s f hf⟩
  col := ⟨witness s f,witness_inj s f hf⟩
  ne_rc := row_ne_witness s f
  on0 b e := adj_move s (f.1 b.2).1 (entry s f b) (special b) e
  on1 b e := by
    change G.Adj (coord s ((graph s).src (f.1 (b.2+1))) b.1) (witness s f (b,e))
    rw [← f.2 b.2]; exact adj_move s (!(f.1 b.2).1) _ _ _
  on2 b e := by
    by_cases hs : b = (true,63)
    · subst b; exact s.aw _ _
    · change G.Adj (rung s f (if b = (true,63) then none else some b.2)) (witness s f (b,e))
      rw [if_neg hs]
      change G.Adj (letter s (f.1 b.2)) (s.pal (entry s f b) (special b) e)
      rw [← rail_letter s (f.1 b.2) b.1, show special b = false by simp [special, hs]]
      exact s.az _ _

end Erdos713Partial.Prism.PPR
