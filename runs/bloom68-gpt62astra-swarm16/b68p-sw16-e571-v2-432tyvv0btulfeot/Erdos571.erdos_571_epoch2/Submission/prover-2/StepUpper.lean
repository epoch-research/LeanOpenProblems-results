import Submission.LowLift
import Submission.LightWindow
import Submission.FreeMoments
import Submission.Regularize
import Submission.PowerBound

/-! # Upper exponent for the apexed edge-subdivision operation -/

namespace Erdos571.Step

open SimpleGraph Finset Filter Asymptotics
open Fintype (card)

private lemma extremal_bound_all {W : Type*} (F : SimpleGraph W) {y : ℝ}
    (hf : (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^y)) :
    ∃ C > (0:ℝ), ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n:ℝ)^y := by
  obtain ⟨C,hC,h⟩ := bound_of_isBigO_nat_atTop hf
  refine ⟨C,hC,fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · have hz : extremalNumber 0 F = 0 := by
      classical
      apply Nat.eq_zero_of_le_zero
      rw [← Fintype.card_fin 0, extremalNumber_le_iff]
      intro G _ _
      simp [Subsingleton.elim G ⊥]
    rw [hz,Nat.cast_zero]
    positivity
  · have hp := Real.rpow_pos_of_pos (show (0:ℝ)<n by exact_mod_cast hn) y
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hp.le] using h hp.ne'

variable {X Y : Type*} [Fintype X] [Fintype Y] (R : X → Y → Prop)

private theorem swap_card {t : Type*} {a b : Fintype t} : @Fintype.card t a = @Fintype.card t b := by
  rw [Subsingleton.elim a b]

private theorem windowLight_of_lowLight {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s L : ℕ} {a b : V} {p : Low.Fixed G (s+2) a b}
    (h : Low.Light G s L p.val) : Window.Light L p := by
  intro i l hi hi' hl
  exact (le_of_eq swap_card).trans (h i l hi hi' hl)

/-- In an almost-regular free host there is a large light window bounded by the old extremal
number. Constants are uniform in the vertex type and the degree scale. -/
private lemma window_count (k : ℕ) (hconn : (incidenceGraph R).Connected) (K : ℕ) :
    ∃ Z : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      2*((k+1)+2) ≤ d → (∀v, d ≤ G.degree v) → (∀v, G.degree v ≤ K*d) →
      (graph R k).Free G → ∃ q ≤ 2*K*d,
      d^((k+1)+2) ≤ Z * card V * extremalNumber q (incidenceGraph R) := by
  classical
  obtain ⟨A,hA⟩ := HighLift.exists_moment_constant R k
  let s := k+1
  let L := Low.thresh s K (A*K)
  let W := Window.loss s L
  refine ⟨2^(s+3)*W, ?_⟩
  intro V _ _ _ G _ d hd hmin hmax hfree
  have hpos (v:V) : 0 < G.degree v := lt_of_lt_of_le (by omega : 0<d) (hmin v)
  obtain ⟨a,b,T,hI,hL,hnum⟩ := Low.good_window G s K (A*K) d hd hmin hmax (by
    intro j hj
    have hb := hA (V:=V) G (K*d) hpos hmax hfree j hj
    rw [← Nat.mul_assoc] at hb
    refine le_trans ?_ hb
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    exact le_of_eq (congrArg (fun c : ℕ => c^2) swap_card))
  obtain ⟨q,hq,hT⟩ := Window.low_window_bound R hconn hfree T L hI (fun p hp => windowLight_of_lowLight (hL p hp))
  refine ⟨q, le_trans hq ?_, le_trans hnum ?_⟩
  · have := Nat.add_le_add (hmax a) (hmax b)
    simpa [two_mul, add_mul] using this
  · calc
      _ ≤ 2^(s+3) * card V * (W * extremalNumber q (incidenceGraph R)) := Nat.mul_le_mul_left _ hT
      _ = _ := by ring

/-- Passing from the relation graph to the two-apex subdivision acts on the excess above the
linear exponent by `x ↦ 1/(k+2-x)`. -/
theorem upper (k : ℕ) (hconn : (incidenceGraph R).Connected) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hf : (fun n : ℕ => (extremalNumber n (incidenceGraph R) : ℝ))
        =O[atTop] (fun n : ℕ => (n:ℝ)^(1+x))) :
    (fun n : ℕ => (extremalNumber n (graph R k) : ℝ))
        =O[atTop] (fun n : ℕ => (n:ℝ)^(1+1/((k:ℝ)+2-x))) := by
  classical
  obtain ⟨C,hC,hbound⟩ := extremal_bound_all _ hf
  let s := k+1
  let γ : ℝ := 1/((s:ℝ)+1-x)
  have hy : 0 < γ := by dsimp [γ]; apply one_div_pos.mpr; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hgam : 1/((k:ℝ)+2-x) = γ := by dsimp [γ,s]; push_cast; ring
  simp_rw [hgam]
  apply Reg.isBigO_of_almostRegular _ hy
  intro K hK
  let K' := ⌈2*K⌉₊
  obtain ⟨Z,hZ⟩ := window_count R k hconn K'
  let C' : ℝ := (Z:ℝ)*C
  let A : ℝ := (C' * (2*(K':ℝ))^(1+x))^γ
  let N : ℝ := 2*((s:ℝ)+2)+1
  let W := max N (2*A+1)
  have hN : 0 < N := by dsimp [N]; positivity
  have hW : 0 < W := hN.trans_le (le_max_left _ _)
  refine ⟨W,hW,?_⟩
  intro n G hn _ δ hδ hdeg
  let _ : NeZero n := ⟨hn.ne'⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (1:ℝ) ≤ (n:ℝ)^γ := Real.one_le_rpow hn1 hy.le
  let d := ⌊δ⌋₊
  have hWδ : W < δ := lt_of_le_of_lt (le_mul_of_one_le_right hW.le hnp) hδ
  have hδ' : N < δ := lt_of_le_of_lt (le_max_left _ _) hWδ
  have hd : 2*(s+2) ≤ d := Nat.le_floor (by dsimp [N] at hδ'; push_cast; linarith)
  have hdpos : 0 < d := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hdpos
  have hδpos : 0 < δ := hN.trans hδ'
  have hδd : δ ≤ 2*(d:ℝ) := by linarith [Nat.lt_floor_add_one δ]
  have hmin (v : Fin n) : d ≤ G.degree v := by
    exact_mod_cast (Nat.floor_le hδpos.le).trans (hdeg v).1
  have hmax (v : Fin n) : G.degree v ≤ K'*d := by
    exact_mod_cast ((hdeg v).2.trans ((mul_le_mul_of_nonneg_left hδd (by linarith : 0≤K)).trans
      (show K*(2*(d:ℝ)) ≤ (K':ℝ)*(d:ℝ) by have := Nat.le_ceil (2*K); dsimp [K']; nlinarith [mul_le_mul_of_nonneg_right this (Nat.cast_nonneg d)])))
  by_contra hfree
  obtain ⟨q,hq,hcnt⟩ := hZ G d hd hmin hmax hfree
  simp only [Fintype.card_fin] at hcnt
  have hc : (d:ℝ)^(s+2) ≤ (Z:ℝ)*n*(extremalNumber q (incidenceGraph R):ℝ) := by exact_mod_cast hcnt
  have hq' : (q:ℝ) ≤ (2*(K':ℝ))*(d:ℝ) := by exact_mod_cast hq
  have hf' : (d:ℝ)^(s+2) ≤ C' * n * ((2*(K':ℝ))*(d:ℝ))^(1+x) := by
    calc
      _ ≤ (Z:ℝ)*n*(C * (q:ℝ)^(1+x)) := hc.trans (by gcongr; exact hbound q)
      _ ≤ (Z:ℝ)*n*(C * ((2*(K':ℝ))*(d:ℝ))^(1+x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hC.le
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hq' (by linarith)
      _ = _ := by dsimp [C']; ring
  have hfin : (d:ℝ) ≤ A * (n:ℝ)^γ := pow_bound s (by dsimp [s]; omega)
    (Nat.cast_pos.mpr hdpos) (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hC.le)
    (by positivity) hx₁ hf'
  have h2 : 2*A ≤ W := by dsimp [W]; linarith [le_max_right N (2*A+1)]
  linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (n:ℝ)^γ by positivity)]

end Erdos571.Step
