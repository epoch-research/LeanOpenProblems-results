import Submission.E713.PortLiveLoad
import Submission.E713.PortLiveReach

/-! # Finite few-live-pairs inequality, including the square-root-order specialization -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port
open LiveProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Finite macro-live inequality. The macro degree `B` is evaluated at `T`,
not at the finer screening scale `t`. The finer near bound only reduces `A`
by an additive constant. The parameters `s` (wedge cutoff) and `u` (taboo
codegree cutoff) can be chosen independently. -/
theorem live_budget {T k t B Q : ℕ} (s : ℕ) (hB : ∀ v, (nearF G v T).card ≤ B)
    (hQ : ∀ v, (LiveProof.close G t v).card ≤ Q) {lo hi A L u : ℝ}
    (hreg : SemiRegular G lo hi) (hher : HereditaryBound G L) (hL : 0 ≤ L)
    (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hA : A+53*Q ≤ T) (hcoef : 2*hi ≤ A*lo)
    (hu : 0 < u) (hk : 2*(M:ℝ)*(1+u) < k) :
    (A*lo-2*hi)*A*(Live G T k).card ≤ hi*B*tailW G s + s *
      ((Fintype.card V : ℝ)^2*(M*B*(2+t+(L*(2*hi)*Real.sqrt (2*hi))/u)) + arcCount G*(B*hi)) :=
  (lower s hB hQ hreg hlo hhi hA hcoef).trans <| add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (upper hB hu hk hL hhi hher hreg.2) (Nat.cast_nonneg _))

/-- Normalized finite bound: after the two small terms (UI tail and `θ`),
the remaining terms vanish at fixed `s,B,Q`. Here `D=√n`. -/
theorem live_budget_sqrt_order (G : SimpleGraph V) (s B Q : ℕ) {γ θ c C₀ L R : ℝ}
    (hn : 0 < Fintype.card V) (hγ : 0 < γ) (hθ : 0 ≤ θ) (hc : 0 < c) (hC : 0 ≤ C₀) (hL : 0 ≤ L)
    (hreg : SemiRegular G (c*Real.sqrt (Fintype.card V)) (C₀*Real.sqrt (Fintype.card V)))
    (hher : HereditaryBound G L) (hArc : (arcCount G : ℝ) ≤ R*(Fintype.card V : ℝ)^(5/3:ℝ))
    (hB : ∀ v, (nearF G v ⌈γ*Real.sqrt (Fintype.card V)⌉₊).card ≤ B)
    (hQ : ∀ v, (nearF G v ⌈θ*Real.sqrt (Fintype.card V)⌉₊).card ≤ Q)
    (hcut : 53*((Q:ℝ)+1) ≤ γ*Real.sqrt (Fintype.card V)/2)
    (hdeg : 2*C₀ ≤ γ*c*Real.sqrt (Fintype.card V)/4)
    (hpin : 4*(M:ℝ) < (Real.sqrt (Fintype.card V))^(3/4:ℝ)) :
    let n : ℝ := Fintype.card V
    let d := Real.sqrt n
    γ^2*c/8 * ((Live G ⌈γ*d⌉₊ ⌈d^(3/4:ℝ)⌉₊).card/n) ≤
      C₀*B*(tailW G s/n^2) + s*(M*B*(θ + 3/d + (L*(2*C₀)*Real.sqrt (2*C₀)*(4*M))/d^(1/4:ℝ))
        + R*B*C₀/n^(1/3:ℝ)) := by
  classical
  intro n d
  have hn' : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have hd : 0 < d := Real.sqrt_pos.mpr hn'
  have hd2 : d^2 = n := Real.sq_sqrt hn'.le
  let T := ⌈γ*d⌉₊
  let t := ⌈θ*d⌉₊
  let k := ⌈d^(3/4:ℝ)⌉₊
  let P := Live G T k
  let A := γ*d/2
  let u := d^(3/4:ℝ)/(4*M)
  have hu : 0 < u := by dsimp only [u,M,taboo]; positivity
  have hA : A+53*((Q+1:ℕ):ℝ) ≤ T := by
    have h := Nat.le_ceil (γ*d); dsimp only [A,T]; push_cast; linarith
  have hk : 2*(M:ℝ)*(1+u) < k := by
    apply lt_of_lt_of_le _ (Nat.le_ceil _)
    dsimp only [u,M,taboo] at hpin ⊢
    change 4*(502:ℝ) < d^(3/4:ℝ) at hpin
    norm_num; linarith
  have hr : (γ*c*d^2/4) ≤ A*(c*d)-2*(C₀*d) := by
    dsimp only [A]
    nlinarith only [mul_le_mul_of_nonneg_right hdeg hd.le]
  have hcoef : 2*(C₀*d) ≤ A*(c*d) := by linarith [show 0 ≤ γ*c*d^2/4 by positivity]
  have hQ' (v : V) : (LiveProof.close G t v).card ≤ Q+1 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (hQ v))
  have H := live_budget s hB hQ' hreg hher hL (mul_nonneg hc.le hd.le)
    (mul_nonneg hC hd.le) hA hcoef hu hk
  change (A*(c*d)-2*(C₀*d))*A*P.card ≤ (C₀*d)*B*tailW G s + s*(n^2*
    (M*B*(2+t+(L*(2*(C₀*d))*Real.sqrt (2*(C₀*d)))/u)) + arcCount G*(B*(C₀*d))) at H
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hlow : (γ^2*c/8*(P.card/n))*(n^2*d) ≤ (A*(c*d)-2*(C₀*d))*A*P.card := calc
    _ = (γ*c*d^2/4)*A*P.card := by rw [← hd2]; dsimp only [A]; field_simp [hd.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hA0) (Nat.cast_nonneg _)
  have h24 : Real.sqrt d * d^(1/4:ℝ) = d^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hd]; norm_num
  have hn13 : n^(5/3:ℝ)*n^(1/3:ℝ) = n^2 := by rw [← Real.rpow_add hn']; norm_num
  have hdq : 0 < d^(1/4:ℝ) := Real.rpow_pos_of_pos hd _
  have hd3 : 0 < d^(3/4:ℝ) := Real.rpow_pos_of_pos hd _
  have hnq : 0 < n^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  let Z := L*(2*C₀)*Real.sqrt (2*C₀)*(4*M)
  have her_eq : L*(2*(C₀*d))*Real.sqrt (2*(C₀*d))/u = d*(Z/d^(1/4:ℝ)) := by
    rw [← mul_assoc (2:ℝ),Real.sqrt_mul (mul_nonneg (by norm_num) hC)]
    dsimp only [u,Z]; field_simp [hdq.ne',hd3.ne',show (4*(M:ℝ)) ≠ 0 by norm_num [M,taboo]]
    rw [← h24]; ring
  have arc_eq : R*n^(5/3:ℝ)*(B*(C₀*d)) = n^2*d*(R*B*C₀/n^(1/3:ℝ)) := by
    field_simp [hnq.ne']; rw [← hn13]; ring
  have hct : (t:ℝ) ≤ θ*d+1 := (Nat.ceil_lt_add_one (mul_nonneg hθ hd.le)).le
  have htop : (C₀*d)*B*tailW G s + s*(n^2*(M*B*(2+t+(L*(2*(C₀*d))*Real.sqrt (2*(C₀*d)))/u))
      + arcCount G*(B*(C₀*d))) ≤ (C₀*B*(tailW G s/n^2) + s*(M*B*(θ+3/d+Z/d^(1/4:ℝ)) +
        R*B*C₀/n^(1/3:ℝ)))*(n^2*d) := by
    rw [her_eq]
    calc
      _ ≤ (C₀*d)*B*tailW G s + s*(n^2*(M*B*(2+(θ*d+1)+d*(Z/d^(1/4:ℝ)))) + R*n^(5/3:ℝ)*(B*(C₀*d))) := by
        gcongr
      _ = _ := by rw [arc_eq]; field_simp [hd.ne',hn'.ne',hdq.ne',hnq.ne']; ring
  exact le_of_mul_le_mul_right (hlow.trans (H.trans htop)) (by positivity : 0 < n^2*d)

end E713.Port
