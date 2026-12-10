import Mathlib

/-! A finite binary tree can route all successful paths to signed displacement
+2, while making the total fair weight of the failed leaves arbitrarily small. -/
namespace Erdos1.Walk

inductive Tree : Type where
  | leaf (success : Bool)
  | split (plus minus : Tree)
deriving Repr

namespace Tree

def successProb : Tree → ℚ
  | .leaf b => if b then 1 else 0
  | .split p m => (successProb p + successProb m) / 2

def GoodAt : Tree → ℤ → Prop
  | .leaf b, h => b = true → h = 0
  | .split p m, h => p.GoodAt (h-1) ∧ m.GoodAt (h+1)

def andThen : Tree → Tree → Tree
  | .leaf b, t => if b then t else .leaf false
  | .split p m, t => .split (p.andThen t) (m.andThen t)

@[simp] theorem successProb_andThen (u v : Tree) :
    (u.andThen v).successProb = u.successProb * v.successProb := by
  induction u with
  | leaf b => cases b <;> simp [andThen, successProb]
  | split p m hp hm => simp [andThen, successProb, hp, hm]; ring

theorem GoodAt.andThen {u v : Tree} {a b : ℤ} (hu : u.GoodAt a) (hv : v.GoodAt b) :
    (u.andThen v).GoodAt (a+b) := by
  induction u generalizing a with
  | leaf ok =>
    cases ok with
    | false => simp [Tree.andThen, GoodAt]
    | true =>
      have ha : a = 0 := hu rfl
      simpa [Tree.andThen, ha] using hv
  | split p m ihp ihm =>
    obtain ⟨hp,hm⟩ := hu
    exact ⟨by simpa only [show a+b-1 = a-1+b by ring] using ihp hp,
           by simpa only [show a+b+1 = a+1+b by ring] using ihm hm⟩

def gadget : ℕ → Tree
  | 0 => .leaf false
  | n+1 => .split (.leaf true) ((gadget n).andThen (gadget n))

theorem good_gadget (n : ℕ) : (gadget n).GoodAt 1 := by
  induction n with
  | zero => simp [gadget, GoodAt]
  | succ n ih =>
    exact ⟨by intro _; rfl, ih.andThen ih⟩

def p (n : ℕ) : ℚ := 1 - (gadget n).successProb

theorem p_succ (n : ℕ) : p (n+1) = p n - p n ^ 2 / 2 := by
  simp [p, gadget, successProb]; ring

theorem p_bounds (n : ℕ) : 0 < p n ∧ p n ≤ 1 := by
  induction n with
  | zero => norm_num [p,gadget,successProb]
  | succ n ih =>
    rw [p_succ]
    obtain ⟨h,h'⟩ := ih
    constructor
    · nlinarith [mul_nonneg h.le (sub_nonneg.mpr h')]
    · nlinarith [sq_nonneg (p n)]

theorem reciprocal_step (n : ℕ) : 2 / p n + 1 ≤ 2 / p (n+1) := by
  have h := (p_bounds n).1
  apply (le_div_iff₀ (p_bounds (n+1)).1).2
  rw [p_succ]
  field_simp
  nlinarith [sq_nonneg (p n)]

theorem reciprocal_lb (n : ℕ) : (n : ℚ) + 2 ≤ 2 / p n := by
  induction n with
  | zero => norm_num [p,gadget,successProb]
  | succ n ih =>
    push_cast
    linarith [reciprocal_step n]

theorem exists_good_tree (R : ℕ) :
    ∃ t : Tree, t.GoodAt 2 ∧ 0 < 1 - t.successProb ∧ (R : ℚ) * (1-t.successProb) < 1 := by
  let n := 4*R+1
  let t := (gadget n).andThen (gadget n)
  refine ⟨t,(good_gadget n).andThen (good_gadget n),?_⟩
  have he : 1 - t.successProb = 2 * p n - p n ^ 2 := by
    simp [t,p]; ring
  rw [he]
  obtain ⟨hpos, hone⟩ := p_bounds n
  have hmul := (le_div_iff₀ hpos).mp (reciprocal_lb n)
  have hcast : (n:ℚ) = 4*R+1 := by dsimp [n]; push_cast; ring
  rw [hcast] at hmul
  constructor
  · nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hone)]
  · nlinarith [mul_nonneg (by positivity : 0 ≤ (R:ℚ)) (sq_nonneg (p n))]

def lastSuccess : Tree → Bool
  | .leaf b => b
  | .split _ m => m.lastSuccess

theorem lastSuccess_false_of_goodAt {u : Tree} {h : ℤ} (hu : u.GoodAt h) (hh : 0 < h) :
    u.lastSuccess = false := by
  induction u generalizing h with
  | leaf b => cases b with
              | false => rfl
              | true => have hzero : h = 0 := hu rfl; omega
  | split p m _ ihm => exact ihm hu.2 (by omega)

end Tree
end Erdos1.Walk
