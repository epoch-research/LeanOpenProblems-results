import Submission.BuildBox

/-! Certified intersections of the sender circle with a second circle. We use a
rational parametrization so that testing either side of the desired intersection
requires only signs of integer-enclosed polynomials. -/

namespace Polygon97.FrameBuild

section Polynomials
variable {A : Type} [Add A] [Sub A] [Neg A] [Mul A] [OfNat A 2] [OfNat A 3]
  [OfNat A 6] [OfNat A 12]

def prodC (a b : Vec A) : Vec A := (a.1*b.1 - 3*a.2*b.2, a.1*b.2 + a.2*b.1)
def sqN (a : Vec A) := a.1*a.1 + 3*a.2*a.2

/-- If the parent has scaled coordinates `a`, the sender has scaled coordinates
`num s a t / den s t`, componentwise. This is the parametrization of the
sender circle through the parent, with parameter `t/s`. -/
def num (s : A) (a : Vec A) (t : A) : Vec A :=
  prodC a (2*s*s - 3*s*t - 3*t*t, 3*s*t - 3*t*t)

def den (s t : A) := 2*s*s + 6*t*t

/-- The second center is `b/h` and its squared radius is `f/h²`.
This polynomial clears all denominators from its circle equation. -/
def circlePoly (s h : A) (a b : Vec A) (f t : A) : A :=
  let n := num s a t
  let d := s * den s t
  sqN (h*n.1 - d*b.1, h*n.2 - d*b.2) - d*d*f

def twiceR1 (a : Vec A) : Vec A := (-a.1-3*a.2, a.1-a.2)
def twiceR2 (a : Vec A) : Vec A := (-a.1+3*a.2, -a.1-a.2)
def back (two : Bool) (a : Vec A) : Vec A := if two then twiceR1 a else twiceR2 a

def leafF (a o : Vec A) := sqN (2*a.1-(twiceR1 o).1, 2*a.2-(twiceR1 o).2)
def braceB (u g : Vec A) := let p := prodC u g; twiceR2 (p.1, -p.2)
def braceF (u g : Vec A) := 12 * sqN (prodC u g)
end Polynomials

def brackets (l u : Ball) : Bool := decide
  ((l.hi ≤ 0 ∧ 0 ≤ u.lo) ∨ (u.hi ≤ 0 ∧ 0 ≤ l.lo))

/-- A change of sign, and a bound on both coordinates throughout the bracket. -/
def meetCheck (s h : ℤ) (a b : Vec Ball) (f t : Ball) (out : Vec Ball) : Bool :=
  let p := circlePoly (Ball.single s) (Ball.single h) a b f
  let n := num (Ball.single s) a t
  let w := den (Ball.single s) t
  decide (0 ≤ t.rad ∧ brackets (p (.single t.lo)) (p (.single t.hi)) ∧
    fits n.1 w out.1 ∧ fits n.2 w out.2)

noncomputable section

private theorem zero_in_bracket (b : Ball) (hr : 0 ≤ b.rad) (f : ℝ → ℝ) (hf : Continuous f)
    (l u : Tracked) (hl : l.val = f b.lo) (hu : u.val = f b.hi) (hc : brackets l.box u.box) :
    ∃ t : ℝ, b.Holds t ∧ f t = 0 := by
  have hlu : (b.lo : ℝ) ≤ b.hi := by exact_mod_cast (show b.lo ≤ b.hi by
    unfold Ball.lo Ball.hi; omega)
  have him : 0 ∈ f '' Set.Icc (b.lo : ℝ) b.hi := by
    have L := l.bounds
    have U := u.bounds
    rcases of_decide_eq_true hc with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply intermediate_value_Icc hlu hf.continuousOn
      rw [← hl, ← hu]
      exact ⟨L.2.trans (by exact_mod_cast h1), (by exact_mod_cast h2 : (0:ℝ) ≤ u.box.lo).trans U.1⟩
    · apply intermediate_value_Icc' hlu hf.continuousOn
      rw [← hl, ← hu]
      exact ⟨U.2.trans (by exact_mod_cast h1), (by exact_mod_cast h2 : (0:ℝ) ≤ l.box.lo).trans L.1⟩
  obtain ⟨t, ⟨h1,h2⟩, ht⟩ := him
  refine ⟨t, abs_le.mpr ⟨?_,?_⟩, ht⟩ <;>
    simp only [Ball.lo, Ball.hi, Int.cast_sub, Int.cast_add] at h1 h2 <;> linarith

private theorem den_pos (s t : ℝ) (hs : 0 < s) : 0 < den s t := by
  unfold den
  nlinarith [mul_self_pos.mpr hs.ne', sq_nonneg t]

private theorem sender_eq (s : ℤ) (hs : 0 < (s:ℝ)) (a : Pt) (t : ℝ) :
    let n := num (s:ℝ) a t
    let w := den (s:ℝ) t
    let z := world s (n.1/w, n.2/w)
    d2 z (rot 1 (world s a)) = 3 * norm2 z := by
  dsimp only
  have hw := (den_pos (s:ℝ) t hs).ne'
  simp [d2, norm2, rot, world]
  field_simp [hs.ne', hw]
  simp only [num, prodC, den]
  ring

private theorem on_second (s h : ℤ) (hs : 0 < (s:ℝ)) (hh : 0 < (h:ℝ))
    (a b : Pt) (f t : ℝ) (hc : circlePoly (s:ℝ) (h:ℝ) a b f t = 0) :
    let n := num (s:ℝ) a t
    let w := den (s:ℝ) t
    d2 (world s (n.1/w, n.2/w)) (world h b) = f/(h:ℝ)^2 := by
  dsimp only
  have hw := (den_pos (s:ℝ) t hs).ne'
  simp only [world, d2]
  field_simp [hs.ne', hh.ne', hw]
  simp only [circlePoly, sqN] at hc
  linear_combination hc

theorem meet (s h : ℤ) (hs : 0 < s) (hh : 0 < h) (a b : Vec Tracked) (f : Tracked)
    (t : Ball) (out : Vec Ball) (hc : meetCheck s h (boxes a) (boxes b) f.box t out) :
    ∃ z : Cell out, d2 (z.pt s) (rot 1 (world s (vals a))) = 3 * norm2 (z.pt s) ∧
      d2 (z.pt s) (world h (vals b)) = f.val / (h:ℝ)^2 := by
  let F := circlePoly (s:ℝ) (h:ℝ) (vals a) (vals b) f.val
  let P := circlePoly (Tracked.int s) (Tracked.int h) a b f
  have hF : Continuous F := by unfold F circlePoly sqN num prodC den; fun_prop
  obtain ⟨hr, hb, h1, h2⟩ := of_decide_eq_true hc
  obtain ⟨r, hmem, he⟩ := zero_in_bracket t hr F hF (P (.int t.lo)) (P (.int t.hi)) rfl rfl hb
  let x : Tracked := ⟨t, r, hmem⟩
  let n := num (Tracked.int s) a x
  let w := den (Tracked.int s) x
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hw : 0 < w.val := den_pos _ r hs'
  let z : Cell out := ⟨(n.1.val/w.val,n.2.val/w.val), fit_sound n.1 w out.1 hw h1,
    fit_sound n.2 w out.2 hw h2⟩
  exact ⟨z, sender_eq s hs' (vals a) r, on_second s h hs' (by exact_mod_cast hh) (vals a) (vals b) f.val r he⟩


def leafCheck (s : ℤ) (two : Bool) (a o : Vec Ball) (t : Ball) (out : Vec Ball) :=
  meetCheck s (2*s) a (back two a) (leafF a o) t out

def braceCheck (s : ℤ) (a u g : Vec Ball) (t : Ball) (out : Vec Ball) :=
  meetCheck s (2*s*s) a (braceB u g) (braceF u g) t out

private theorem back_eq (s : ℤ) (hs : (s:ℝ) ≠ 0) (two : Bool) (a z : Pt) :
    d2 z (world (2*s) (back two a)) = d2 (world s a) (rot (if two then 2 else 1) z) := by
  cases two <;> norm_num [world, d2, rot, back, twiceR1, twiceR2,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> field_simp <;> ring

private theorem leafF_eq (s : ℤ) (hs : (s:ℝ) ≠ 0) (a o : Pt) :
    leafF a o / ((2*s:ℤ):ℝ)^2 = d2 (world s a) (rot 1 (world s o)) := by
  norm_num [leafF, sqN, twiceR1, d2, world, rot]
  field_simp

private theorem braceB_eq (s : ℤ) (hs : (s:ℝ) ≠ 0) (u g : Pt) :
    world (2*s*s) (braceB u g) = rot 2 (cj (cmul (world s u) (world s g))) := by
  ext <;> norm_num [world, braceB, twiceR2, cj, rot, cmul, prodC,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> field_simp

private theorem braceF_eq (s : ℤ) (hs : (s:ℝ) ≠ 0) (u g : Pt) :
    braceF u g / ((2*s*s:ℤ):ℝ)^2 = 3 * norm2 (cmul (world s u) (world s g)) := by
  norm_num [world, braceF, sqN, norm2, cmul, prodC]
  field_simp
  ring

theorem leafStep (s : ℤ) (hs : 0 < s) (two : Bool) {a o : Vec Ball} (p : Cell a) (v : Cell o)
    (t : Ball) (out : Vec Ball) (hc : leafCheck s two a o t out) :
    ∃ z : Cell out, d2 (z.pt s) (rot 1 (p.pt s)) = 3 * norm2 (z.pt s) ∧
      d2 (p.pt s) (rot (if two then 2 else 1) (z.pt s)) = d2 (p.pt s) (rot 1 (v.pt s)) := by
  have hb : boxes (back two p.trk) = back two a := by cases two <;> rfl
  have he : vals (back two p.trk) = back two p.raw := by cases two <;> rfl
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨z,hz,hz'⟩ := meet s (2*s) hs (by omega) p.trk (back two p.trk) (leafF p.trk v.trk)
    t out (by rw [hb]; exact hc)
  rw [he, back_eq s hs'] at hz'
  exact ⟨z, hz, hz'.trans (leafF_eq s hs' p.raw v.raw)⟩

theorem braceStep (s : ℤ) (hs : 0 < s) {a u g : Vec Ball} (p : Cell a) (v : Cell u) (g' : Cell g)
    (t : Ball) (out : Vec Ball) (hc : braceCheck s a u g t out) :
    ∃ z : Cell out, d2 (z.pt s) (rot 1 (p.pt s)) = 3 * norm2 (z.pt s) ∧
      d2 (z.pt s) (rot 2 (cj (cmul (v.pt s) (g'.pt s)))) = 3 * norm2 (cmul (v.pt s) (g'.pt s)) := by
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨z,hz,hz'⟩ := meet s (2*s*s) hs (by positivity) p.trk (braceB v.trk g'.trk)
    (braceF v.trk g'.trk) t out hc
  change d2 (z.pt s) (world (2*s*s) (braceB v.raw g'.raw)) =
    braceF v.raw g'.raw / ((2*s*s:ℤ):ℝ)^2 at hz'
  rw [braceB_eq s hs', braceF_eq s hs'] at hz'
  exact ⟨z,hz,hz'⟩

end
end Polygon97.FrameBuild
