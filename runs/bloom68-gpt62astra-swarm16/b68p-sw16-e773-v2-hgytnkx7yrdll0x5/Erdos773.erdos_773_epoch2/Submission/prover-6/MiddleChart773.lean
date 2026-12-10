import Mathlib
import Submission.Bias

/-! # Original labels for the middle two derivative slots
The signed chart is `u=(m+n)/2`, `v=(m−n)/2`, with the shift unchanged. The
arithmetic and peak predicates do not quotient by units or by swapping labels. -/
namespace Erdos773.MiddleInput
open Finset
noncomputable section

abbrev Triple := ℤ × ℤ × ℤ
abbrev m (x : Triple) : ℤ := x.1
abbrev n (x : Triple) : ℤ := x.2.1
abbrev a (x : Triple) : ℤ := x.2.2

def eMinus (m n : ℤ) := (m^2-n^2)/2
def ePlus (m n : ℤ) := (m^2+n^2)/2
def lagMinus (x : Triple) := eMinus (m x) (n x) * a x
def lagPlus (x : Triple) := ePlus (m x) (n x) * a x

def u (x : Triple) := (m x+n x)/2
def v (x : Triple) := (m x-n x)/2
def chart (x : Triple) : Triple := (u x,v x,a x)
def unchart (x : Triple) : Triple := (m x+n x,m x-n x,a x)

theorem chart_coords {x : Triple} (hp : m x % 2 = n x % 2) :
    u x + v x = m x ∧ u x - v x = n x := by dsimp [u,v]; omega

theorem unchart_chart {x : Triple} (hp : m x % 2 = n x % 2) : unchart (chart x) = x :=
  Prod.ext (chart_coords hp).1 (Prod.ext (chart_coords hp).2 rfl)

theorem chart_injOn (R : Finset Triple) (hp : ∀ x ∈ R, m x % 2 = n x % 2) : Set.InjOn chart R := by
  intro x hx y hy h
  simpa only [unchart_chart (hp x hx), unchart_chart (hp y hy)] using congrArg unchart h

/-- All three CRT minors, plus the exact doubling formulas of the ray-host chart. -/
theorem chart_minors {x : Triple} (hp : m x % 2 = n x % 2) :
    u x^2 - v x^2 = m x * n x ∧
    2*u x*v x = eMinus (m x) (n x) ∧ u x^2 + v x^2 = ePlus (m x) (n x) ∧
    2*eMinus (m x) (n x) = m x^2-n x^2 ∧ 2*ePlus (m x) (n x) = m x^2+n x^2 := by
  obtain ⟨hm,hn⟩ := chart_coords hp
  have h₁ : m x^2 - n x^2 = 2*(2*u x*v x) := by rw [← hm, ← hn]; ring
  have h₂ : m x^2 + n x^2 = 2*(u x^2 + v x^2) := by rw [← hm, ← hn]; ring
  refine ⟨?_,?_⟩
  · rw [← hm, ← hn]; ring
  · simp only [eMinus,ePlus,h₁,h₂,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0),and_self]

/-- Casting natural labels does not merge any triples. Keep a dyadic / off-diagonal
selection as the original finite set `S`, and use `S.map natLabel` on the integer side. -/
def natLabel : (ℕ × ℕ × ℤ) ↪ Triple where
  toFun x := (x.1,x.2.1,x.2.2)
  inj' := by rintro ⟨i,j,z⟩ ⟨k,l,w⟩ H; simpa using H

@[simp] theorem natLabel_apply (i j : ℕ) (z : ℤ) : natLabel (i,j,z) = ((i:ℤ),(j:ℤ),z) := rfl

theorem sum_natLabel (S : Finset (ℕ × ℕ × ℤ)) (p : Triple → ℝ) :
    ∑ x ∈ S.map natLabel, p x = ∑ x ∈ S, p (natLabel x) := sum_map ..

/-- Primitivity is not automatic for arbitrary distinct odd labels: one needs
coprimality, e.g. supplied by distinct primes. No assumption on the shift here. -/
structure Good (x : Triple) : Prop where
  mpos : 0 < m x
  npos : 0 < n x
  mOdd : Odd (m x)
  nOdd : Odd (n x)
  cop : IsCoprime (m x) (n x)
  offDiag : m x ≠ n x

theorem Good.parity {x : Triple} (hx : Good x) : m x % 2 = n x % 2 :=
  (Int.odd_iff.mp hx.mOdd).trans (Int.odd_iff.mp hx.nOdd).symm

theorem good_of_oddPrimes {i j : ℕ} (z : ℤ) (hi : i.Prime) (hj : j.Prime)
    (hi2 : i ≠ 2) (hj2 : j ≠ 2) (hne : i ≠ j) : Good (natLabel (i,j,z)) := by
  refine ⟨?_, ?_, ?_, ?_, ((Nat.coprime_primes hi hj).mpr hne).isCoprime, ?_⟩
  all_goals dsimp [natLabel,m,n]
  · exact_mod_cast hi.pos
  · exact_mod_cast hj.pos
  · exact_mod_cast hi.odd_of_ne_two hi2
  · exact_mod_cast hj.odd_of_ne_two hj2
  · exact_mod_cast hne

theorem Good.primitive {x : Triple} (hx : Good x) :
    IsCoprime (u x) (v x) ∧ Odd (u x^2+v x^2) ∧ u x^2-v x^2 ≠ 0 ∧ 2*u x*v x ≠ 0 := by
  obtain ⟨hm,hn⟩ := chart_coords hx.parity
  have hmpos := hx.mpos
  have hnpos := hx.npos
  have hne := hx.offDiag
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨s,t,h⟩ := hx.cop
    refine ⟨s+t,s-t,?_⟩
    rw [← hm, ← hn] at h; linear_combination h
  · have he : u x^2 + v x^2 = m x^2 - 2*(u x*v x) := by rw [← hm]; ring
    rw [he]; exact (hx.mOdd.pow (n := 2)).sub_even (even_two_mul _)
  · rw [(chart_minors hx.parity).1]; exact mul_ne_zero hmpos.ne' hnpos.ne'
  · exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)

theorem Good.lags_ne {x : Triple} (hx : Good x) (ha : a x ≠ 0) : lagMinus x ≠ 0 ∧ lagPlus x ≠ 0 := by
  obtain ⟨_,he₁,he₂,_,_⟩ := chart_minors hx.parity
  refine ⟨mul_ne_zero (he₁ ▸ hx.primitive.2.2.2) ha, mul_ne_zero ?_ ha⟩
  have h := Int.odd_iff.mp hx.primitive.2.1
  rw [he₂] at h; omega

/-- The unnormalized, *unmasked* last two f253 hits, on the original integer
triples. `freq` is the (unsigned) common CRT branch in turns, BEFORE the
conversion from the negative-exponential convention. Window and normalization
are separate here; the ordinary `N`-normalized matching adapter takes `W=N`. -/
def Raw (R : Finset Triple) (W N : ℕ) (g h : ℤ → ℂ) (τ : ℝ) (freq : Triple → ℝ) : Prop :=
  ∀ x ∈ R, let ω := -2*Real.pi*freq x
    (N:ℝ)*τ ≤ ‖Bias.derivSum W g (lagMinus x) ((eMinus (m x) (n x) : ℝ)*ω)‖ ∧
    (N:ℝ)*τ ≤ ‖Bias.derivSum W h (lagPlus x) (-(ePlus (m x) (n x) : ℝ)*ω)‖

end
end Erdos773.MiddleInput
