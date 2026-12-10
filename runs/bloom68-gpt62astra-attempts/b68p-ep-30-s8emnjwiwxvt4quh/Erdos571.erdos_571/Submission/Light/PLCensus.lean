import Submission.Light.PLCensusHost
import Submission.Light.PLCensusGrow

/-! # An oriented full-page lower count on canonical finite restrictions -/
namespace PP.PL
open Finset Filter
noncomputable section
open Classical

/-- No lightness hypothesis enters this part of the estimate. Linear first-hub
supply survives on either prescribed side. At the scale q=floor(d/(16L)),
all other e positions can be grown in parent-before-child order. -/
theorem census {β : ℝ} (hb : 0≤β) (T : Page) (h : T.lo<T.hi) (hk : 2≤T.k) (K : ℕ)
    (c : ℝ) (hc : 0<c) : ∃ A : ℕ, ∀ᶠ w in regime β K, w.Dense c → w.n*w.d^T.e ≤ A*(pages T h w).card := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/c)
  let L := j+1
  have hL : 0<L := Nat.succ_pos j
  have hLc : 1 ≤ (L:ℝ)*c := by have := (div_lt_iff₀ hc).mp hj; dsimp [L]; push_cast; linarith
  refine ⟨(2*L*K)*(32*L)^T.e,?_⟩
  filter_upwards [eventually_degree hb K (fun _ => 16*L*(T.vertices.card+1))] with w hd
  intro den
  let q := w.d/(16*L)
  have hD : 0<16*L := by positivity
  have hs : T.vertices.card+1≤q := (Nat.le_div_iff_mul_le hD).mpr (by simpa [mul_comm] using hd)
  have hm : 16*L*q≤w.d := Nat.mul_div_le ..
  have hq : 1≤q := by omega
  have hdq : w.d≤32*L*q := by
    have h := Nat.lt_mul_div_succ w.d hD
    have h' := Nat.mul_le_mul_left (16*L) hq; change w.d < 16*L*(q+1) at h; nlinarith only [h,h']
  have he : w.n*w.d ≤ L*w.G.edgeFinset.card := by
    unfold Host.Dense at den
    have h₁ := mul_le_mul_of_nonneg_left den (Nat.cast_nonneg L)
    have h₂ := mul_le_mul_of_nonneg_right hLc (show 0≤(w.n:ℝ)*w.d by positivity)
    exact_mod_cast (show (w.n:ℝ)*w.d ≤ L*w.G.edgeFinset.card by linarith only [h₁,h₂])
  obtain ⟨U,hU,hh⟩ := thick w (by nlinarith only [hD,hq,hm,Nat.mul_le_mul_left (16*L) hq]) hm he
  have grow := greedy_grow (h := h) hk w U (by omega : T.vertices.card≤q) hh
  calc w.n*w.d^T.e ≤ ((2*L*K)*(U.filter (fun v => w.col v=w.b)).card)*(32*L*q)^T.e := Nat.mul_le_mul hU (Nat.pow_le_pow_left hdq _)
       _ = ((2*L*K)*(32*L)^T.e)*((U.filter (fun v => w.col v=w.b)).card*q^T.e) := by rw [mul_pow]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ grow

end
end PP.PL
