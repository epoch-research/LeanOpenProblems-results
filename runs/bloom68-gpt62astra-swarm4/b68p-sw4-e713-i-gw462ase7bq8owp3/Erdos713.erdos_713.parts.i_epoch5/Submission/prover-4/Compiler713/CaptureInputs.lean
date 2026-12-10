import Submission.Compiler713.OpenBound
import Submission.Compiler713.PathDensity
import Submission.Compiler713.BareMacro

/-! # Uniform inputs for macroscopic common-neighborhood capture

A single fixed order cutoff works for all port sets of degrees above the
specified threshold. Terminal pairs are oriented, with the port second. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare
universe v

/-- The dense-open compiler and the pin-path counting arguments count the same pairs. -/
theorem openPairs_card {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    (Pinned.openPairs G 57 5000 X).card = ∑ p∈X,(incoming G p).card := by
  classical
  rw [card_eq_sum_ones, Pinned.openPairs, sum_filter, Fintype.sum_prod_type_right]
  calc _ = ∑ p : V, if p∈X then (incoming G p).card else 0 := by
         apply sum_congr rfl
         intro p _
         by_cases hp : p∈X
         · simp only [hp,true_and,if_true]
           rw [incoming,card_eq_sum_ones,sum_filter]
         · simp [hp]
       _ = _ := by rw [←sum_filter]; simp

/-- Dense-open compiler in the same real precision/degree convention as the
uniform pinned-path estimates. In particular the maximum degree is not rounded
up to the next √n multiple before testing the port lower bound. -/
theorem open_uniform (D η δ : ℝ) (hD : 0<D) (hη : 0<η) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      S.Free G → N ≤ Fintype.card V → (∀ x, (G.degree x : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      ∀ X : Finset V, (∀ p∈X,(14+η)*(Fintype.card V : ℝ) ≤ (G.degree p : ℝ)^2) →
        ((Pinned.openPairs G 57 5000 X).card : ℝ) ≤ δ*(Fintype.card V : ℝ)^2 := by
  classical
  let K := ⌈1/δ⌉₊ + 1
  let Q := ⌈1/η⌉₊ + 1
  let d := ⌈D⌉₊ + 1
  have hk : 0<K := Nat.succ_pos _
  have hq : 0<Q := Nat.succ_pos _
  have hd : 0<d := Nat.succ_pos _
  have hkr : 0<(K:ℝ) := Nat.cast_pos.mpr hk
  have prek : 1 ≤ (K:ℝ)*δ := (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  have preq : 1 ≤ (Q:ℝ)*η := (div_le_iff₀ hη).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))
  obtain ⟨N,H⟩ := open_pairs_eventual.{v} K d Q hk hd hq
  refine ⟨N,?_⟩
  intro V _ G _ free hn deg X good
  let n : ℝ := Fintype.card V
  let x := Real.sqrt n
  let Δ := ⌊D*x⌋₊
  have nx : 0≤n := Nat.cast_nonneg _
  have hx : 0≤x := Real.sqrt_nonneg _
  have hxx : x^2=n := Real.sq_sqrt nx
  have cap (p : V) : G.degree p ≤ Δ := Nat.le_floor (deg p)
  have dx : (Δ:ℝ) ≤ (d:ℝ)*x := (Nat.floor_le (mul_nonneg hD.le hx)).trans
    (mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))) hx)
  have maxD : Δ^2 ≤ d^2*Fintype.card V := by
    have sq : (Δ:ℝ)^2 ≤ (d:ℝ)^2*n := (pow_le_pow_left₀ (Nat.cast_nonneg Δ) dx 2).trans_eq (by rw [mul_pow,hxx])
    dsimp only [n] at sq
    exact_mod_cast sq
  have integerGood (p : V) (hp : p∈X) : (14*Q+1)*Fintype.card V ≤ Q*(G.degree p)^2 := by
    have lo : (14*(Q:ℝ)+1)*n ≤ (Q:ℝ)*((14+η)*n) := by nlinarith only [mul_le_mul_of_nonneg_right preq nx]
    have m := lo.trans (mul_le_mul_of_nonneg_left (good p hp) (Nat.cast_nonneg Q))
    dsimp only [n] at m
    exact_mod_cast m
  have pp := H G free hn Δ cap maxD X integerGood
  rw [←openPairs_card] at pp
  have pr : (K:ℝ)*((Pinned.openPairs G 57 5000 X).card:ℝ) < n^2 := by dsimp only [n]; exact_mod_cast pp
  apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ hkr
  nlinarith only [pr,mul_le_mul_of_nonneg_right prek (sq_nonneg n)]

/-- The low, nonopen terminal pairs are uniformly negligible without assuming
UI. Only the constant `K` bounding the corner diagonal occurs as an input. -/
theorem low_nonopen_uniform (K : ℕ) (D δ : ℝ) (hD : 0<D) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      S.Free G → N ≤ Fintype.card V → (∀ x, (G.degree x : ℝ) ≤ D*Real.sqrt (Fintype.card V)) →
      ∀ X : Finset V, ((Pinned.lowNonopenPairs G 57 5000 K X).card : ℝ) ≤ δ*(Fintype.card V : ℝ)^2 := by
  obtain ⟨τ,hτ,H⟩ := Pinned.low_open_small_tail.{v} 57 5000 5061 K (by decide) D δ hD.le hδ
  obtain ⟨R,A,T⟩ := pinned_tail_uniform.{v} D τ hD hτ
  obtain ⟨B,HB⟩ := H R
  refine ⟨max A B,?_⟩
  intro V _ G _ free hn deg X
  exact (HB G ((le_max_right ..).trans hn) deg (T G free ((le_max_left ..).trans hn) deg) X).1

/-- A cutoff `m=ceil(γ√n)` remains compatible with a fixed degree cap for
the macroscopic relation while making its intermediate-scale errors small.
No hidden choice of γ after seeing the host or its vertex count. -/
theorem capture_scale (H : ℕ) (hH : 0<H) (D δ : ℝ) (hD : 0<D) (hδ : 0<δ) :
    ∃ γ : ℝ, 0<γ ∧ ∃ L N : ℕ, ∀ n : ℕ, N≤n →
      2*H ≤ ⌈γ*Real.sqrt n⌉₊ ∧
      2*(H:ℝ)*(⌈γ*Real.sqrt n⌉₊:ℕ)*((n:ℝ)*(D*Real.sqrt n)) ≤ δ*(n:ℝ)^2 ∧
      ∀ a b : ℕ, (b:ℝ) ≤ D*Real.sqrt n → ⌈γ*Real.sqrt n⌉₊*a ≤ 2*H*b → a≤L := by
  have hc : 0<(H:ℝ) := Nat.cast_pos.mpr hH
  let γ := δ/(4*(H:ℝ)*D)
  have hden : 0<4*(H:ℝ)*D := by positivity
  have hg : 0<γ := div_pos hδ hden
  have geq : γ*(4*(H:ℝ)*D)=δ := div_mul_cancel₀ _ hden.ne'
  use γ,hg,⌈2*(H:ℝ)*D/γ⌉₊,⌈(2*(H:ℝ)/γ)^2⌉₊+1
  intro n hn
  let x := Real.sqrt n
  let m := ⌈γ*x⌉₊
  have xn : 0≤x := Real.sqrt_nonneg _
  have hxx : x^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have hcut : 2*(H:ℝ) ≤ x*γ := (div_le_iff₀ hg).mp (Real.le_sqrt_of_sq_le
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans hn))))
  have rH : 1≤(H:ℝ) := Nat.one_le_cast.mpr hH
  have hlow : γ*x ≤ (m:ℝ) := Nat.le_ceil _
  have hu : (m:ℝ) ≤ 2*γ*x := by linarith [Nat.ceil_lt_add_one (mul_nonneg hg.le xn)]
  have cut : 2*(H:ℝ) ≤ (m:ℝ) := by linarith
  refine ⟨by exact_mod_cast cut,?_,?_⟩
  · calc 2*(H:ℝ)*m*(n*(D*x)) ≤ 2*(H:ℝ)*(2*γ*x)*(n*(D*x)) := by gcongr
         _ = (γ*(4*(H:ℝ)*D))*(n:ℝ)*x^2 := by ring
         _ = _ := by rw [hxx,geq]; ring
  · intro a b hb hm
    have hm' : (m:ℝ)*a ≤ 2*(H:ℝ)*b := by exact_mod_cast hm
    have ix : 0<x := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((Nat.succ_pos _).trans_le hn))
    have left : γ*x*(a:ℝ) ≤ 2*(H:ℝ)*(D*x) := (mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg a)).trans
      (hm'.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    have bnd : (a:ℝ)*γ ≤ 2*(H:ℝ)*D := le_of_mul_le_mul_right (a:=x) (by nlinarith only [left]) ix
    exact Nat.cast_le.mp (((le_div_iff₀ hg).mpr bnd).trans (Nat.le_ceil _))

end Compiler713.Bare
