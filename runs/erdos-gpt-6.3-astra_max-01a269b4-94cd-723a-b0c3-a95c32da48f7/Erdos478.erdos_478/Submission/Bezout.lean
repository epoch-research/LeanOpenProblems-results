import Submission.GoodFibres
import Submission.Interpolate
import Submission.Elimination

/-!
# Bézout bound for two projected curves

A bound for *points*, not just for their base coordinates. The preliminary
finiteness check is allowed to have arbitrarily high degree.
-/
namespace Erdos478
noncomputable section
open Finset

/-- A type of extended pair: the two inner gaps and the two extension lengths. -/
structure Shape where
  d : ℕ
  h : ℕ
  i : ℕ
  k : ℕ
  deriving DecidableEq

namespace Shape
variable {K : Type*} [Field K] {a b : Shape} {D N p : ℕ}

def ok (D N : ℕ) (a : Shape) : Prop :=
  0 < a.h ∧ a.h ≤ a.d ∧ a.d ≤ D ∧ a.i < N ∧ a.k < N ∧ 4*D^2 < a.k

def par (a : Shape) := (a.i,a.k)

def eqn (a : Shape) (x y : K) : Prop := rise a.h y 1 = rise a.d (x+a.i) 1

def valid (a : Shape) (x y : K) : Prop := curve a.d a.h a.i x y

def coeff (a : Shape) (x y : K) : K := if a.d = a.h then y-(x+a.i) else 1

lemma coeff_ne {x y : K} (h : a.valid x y) : a.coeff x y ≠ 0 := by
  unfold coeff
  split
  · exact sub_ne_zero.mpr (h.2 ‹_›)
  · exact one_ne_zero

lemma valid_coeff {x y : K} (h : a.eqn x y) (hc : a.coeff x y ≠ 0) : a.valid x y := by
  refine ⟨h,fun he => ?_⟩
  simpa [coeff,he,sub_eq_zero] using hc

def meets (a b : Shape) (x : K) : Prop :=
  ∃ y z : K, a.valid x y ∧ b.valid x z ∧ ratio a.par x y = ratio b.par x z

def separate (K : Type*) [Field K] (a b : Shape) : Prop :=
  ∃ T : Finset K, ∀ x, meets a b x → x ∈ T

end Shape

namespace Win
variable {Ω K : Type*} [Field K] {x y z e f : Ω → K} {n h g D N p d i : ℕ}
    {a b : Shape}

lemma coeff_mul (hh : 0 < a.h) (hy : P a.h y = P a.d (fun t => x t + (a.i:K)))
    (hf : f ∈ win x y z e n a.h g) :
    (fun t => a.coeff (x t) (y t)) * f ∈ win x y z e (n+a.d*(1/a.h+1)+1) a.h g := by
  by_cases he : a.d = a.h
  · rw [show (fun t => a.coeff (x t) (y t)) * f =
        y*f - (fun t => x t + (a.i:K))*f by ext; simp only [Shape.coeff,if_pos he,Pi.mul_apply,
          Pi.sub_apply,sub_mul]]
    exact Submodule.sub_mem _ (mono (Nat.le_succ _) (mul_y hf hh hy))
      (mono (by omega) (mul_add_x hf _))
  · rw [show (fun t => a.coeff (x t) (y t)) = 1 by ext; simp [Shape.coeff,he],one_mul]
    exact mono (by omega) hf

lemma without_mask (hh : 0 < a.h) (hg : 0 < b.h)
    (hy : P a.h y = P a.d (fun t => x t + (a.i:K)))
    (hz : P b.h z = P b.d (fun t => x t + (b.i:K)))
    (hf : f ∈ win x y z (fun u => a.coeff (x u) (y u) * b.coeff (x u) (z u)) n a.h b.h) :
    ∃ m, f ∈ win x y z 1 m a.h b.h := by
  let A := fun t => a.coeff (x t) (y t)
  let B := fun t => b.coeff (x t) (z t)
  have ht : f ∈ win x y z ((A*B)*1) n a.h b.h := by rw [mul_one]; exact hf
  obtain ⟨u,hu,rfl⟩ := change_mask ht
  rw [mul_assoc]
  rw [flip] at hu
  exact ⟨_,coeff_mul hh hy (flip.le (coeff_mul hg hz hu))⟩

private lemma estimate (hd : h ≤ D) (hd' : g ≤ D) (hN : D ≤ N) :
    (N+D*(N/h+1)+D*(N/g+1))*h*g ≤ 5*N*D^2 := by
  have hh' : N/h*h + h ≤ 2*N := (Nat.add_le_add (Nat.div_mul_le_self _ _) (hd.trans hN)).trans
    (two_mul _).symm.le
  have hg' : N/g*g + g ≤ 2*N := (Nat.add_le_add (Nat.div_mul_le_self _ _) (hd'.trans hN)).trans
    (two_mul _).symm.le
  calc
    _ = N*h*g+D*(N/h*h+h)*g+D*(N/g*g+g)*h := by ring
    _ ≤ N*D*D+D*(2*N)*D+D*(2*N)*D := by gcongr
    _ = _ := by ring

/-- A list of distinct simultaneous solutions with the same projected value. -/
theorem bezout [IsAlgClosed K] [CharP K p] (ha : a.ok D N) (hb : b.ok D N) (hN : D ≤ N)
    (hp : D < p) (hs : Shape.separate K a b) {α : Type*} [Fintype α]
    (u v w : α → K) (hi : ∀ t t', u t = u t' → v t = v t' → w t = w t' → t = t')
    (hu : ∀ t, a.valid (u t) (v t) ∧ b.valid (u t) (w t) ∧
      ratio a.par (u t) (v t) = ratio b.par (u t) (w t)) :
    Fintype.card α ≤ 5*N*D^2 := by
  let V := {q : K × K × K // a.eqn q.1 q.2.1 ∧ b.eqn q.1 q.2.2}
  let x : V → K := fun q => q.val.1
  let y : V → K := fun q => q.val.2.1
  let z : V → K := fun q => q.val.2.2
  let e : V → K := fun q => a.coeff (x q) (y q) * b.coeff (x q) (z q)
  let Q : V → K := P a.i x * P a.k y - P b.i x * P b.k z
  let points : α → V := fun t => ⟨(u t,v t,w t),(hu t).1.1,(hu t).2.1.1⟩
  have hI : Function.Injective points := fun t t' ht =>
    hi _ _ (congrArg x ht) (congrArg y ht) (congrArg z ht)
  have hE : ∀ t, e (points t) ≠ 0 := fun t =>
    mul_ne_zero (Shape.coeff_ne (hu t).1) (Shape.coeff_ne (hu t).2.1)
  have hQ : ∀ t, Q (points t) = 0 := fun t => sub_eq_zero.mpr (hu t).2.2
  have hy : P a.h y = P a.d (fun t => x t + (a.i:K)) := funext fun q => q.prop.1
  have hz : P b.h z = P b.d (fun t => x t + (b.i:K)) := funext fun q => q.prop.2
  have h₁ := ha.2.2.1
  have h₂ := hb.2.2.1
  have h₃ := ha.2.1.trans h₁
  have h₄ := hb.2.1.trans h₂
  refine le_trans (count ha.1 hb.1 hy hz (fun _ _ h₁ h₂ h₃ =>
    Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))) hI hE hQ ?_ ?_)
    (estimate h₃ h₄ hN)
  · intro n f hf
    have h₅ := ha.2.2.2
    have h₆ := hb.2.2.2
    have h₇ := Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.div_le_div_right h₅.2.1.le (c := a.h)) 1)
    have h₈ := Nat.mul_le_mul_left D (Nat.add_le_add_right (Nat.div_le_div_right h₆.2.1.le (c := b.h)) 1)
    unfold Q
    rw [sub_mul,mul_assoc,mul_assoc (P b.i _)]
    exact Submodule.sub_mem _
      (mono (by omega) (mul_px (mul_py hf ha.1 h₁ hy a.k) a.i))
      (mono (by omega) (mul_px (mul_pz hf hb.1 h₂ hz b.k) b.i))
  intro n f hf he
  obtain ⟨m,hm⟩ := without_mask ha.1 hb.1 hy hz hf
  obtain ⟨T,hT⟩ := hs
  refine no_torsion ha.1 hb.1 (char_small ha.1 (h₃.trans_lt hp))
    (char_small hb.1 (h₄.trans_lt hp)) (ha.1.trans_le ha.2.1) (hb.1.trans_le hb.2.1)
    (i := a.i) (j := b.i) (fun a b c ha hb => ⟨⟨(a,b,c),ha,hb⟩,rfl,rfl,rfl⟩) hm T ?_
  intro q hq
  by_contra hn
  have hmask : e q ≠ 0 := by
    have hf' : f ∈ win x y z (e*1) n a.h b.h := by rwa [mul_one]
    obtain ⟨g,_,rfl⟩ := change_mask hf'
    exact left_ne_zero_of_mul hn
  have hq' : Q q = 0 := (mul_eq_zero.mp (congrFun he q)).resolve_right hn
  exact hq (hT _ ⟨y q,z q,Shape.valid_coeff q.prop.1 (left_ne_zero_of_mul hmask),
    Shape.valid_coeff q.prop.2 (right_ne_zero_of_mul hmask),sub_eq_zero.mp hq'⟩)

end Win
end
end Erdos478
