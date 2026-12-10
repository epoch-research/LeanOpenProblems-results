import Submission.E713.PrismUpperDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The normalized flux scale has a strict power saving, uniformly in the
integer cutoff, on the already-trimmed hosts. -/
noncomputable section
open Filter Topology SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PBD

private theorem scale {x D u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u)
    (thin : D ≤ x^(1/2+1/100 : ℝ)) (cap : u ≤ 2*x^(1/3 : ℝ)) :
    x*D*u + x^(3/2+1/32 : ℝ)*Real.sqrt (D*u) ≤ 4*x^(49/25 : ℝ) := by
  have hp : 0 < x := by linarith
  have prod : D*u ≤ 2*x^(17/20 : ℝ) := calc
    _ ≤ x^(1/2+1/100 : ℝ)*(2*x^(1/3 : ℝ)) := mul_le_mul thin cap hu (by positivity)
    _ = 2*(x^(1/2+1/100 : ℝ)*x^(1/3 : ℝ)) := by ring
    _ ≤ _ := by rw [← Real.rpow_add hp]; gcongr; norm_num
  have root : Real.sqrt (D*u) ≤ 2*x^(17/40 : ℝ) := by
    apply Real.sqrt_le_iff.mpr; refine ⟨by positivity,prod.trans ?_⟩
    rw [mul_pow, ← Real.rpow_mul_natCast hp.le]
    norm_num; exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hp.le _)
  have lin : x*x^(17/20 : ℝ) ≤ x^(49/25 : ℝ) := calc
    _ = x^(1+17/20 : ℝ) := by rw [Real.rpow_add hp,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have quad : x^(3/2+1/32 : ℝ)*x^(17/40 : ℝ) ≤ x^(49/25 : ℝ) := by
    rw [← Real.rpow_add hp]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [mul_assoc]
  calc
    _ ≤ x*(2*x^(17/20 : ℝ)) + x^(3/2+1/32 : ℝ)*(2*x^(17/40 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left prod hp.le) (mul_le_mul_of_nonneg_left root (by positivity))
    _ ≤ _ := by linarith only [lin,quad]

lemma scaled_flux (hb : FluxBound) (hs : Hosts) (ht : Thin hs) (hc : Capped hs) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ a : ℕ, 2 ≤ a →
      (flux (hs.G i) a : ℝ) ≤ a*(K*(hs.n i : ℝ)^(49/25 : ℝ)) := by
  obtain ⟨L,hL,bound⟩ := hb
  refine ⟨4*L,by positivity,?_⟩
  filter_upwards [hs.grows.eventually_ge_atTop 1,ht,hc] with i hn hD hu
  intro a ha
  have h := bound (hs.G i) (hs.free i) a ha
  rw [Nat.card_fin] at h
  have hh := scale (x := (hs.n i : ℝ)) (D := (Dmax (hs.G i) : ℝ)) (u := (umax (hs.G i) : ℝ))
    (by exact_mod_cast hn) (by positivity) hD hu
  exact h.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ L*(a:ℝ) by positivity)).trans_eq (by ring))

/-- A power smaller than two vanishes when normalized by the square order. -/
lemma power_over_square (hs : Hosts) {r : ℝ} (hr : r < 2) :
    Tendsto (fun i ↦ (hs.n i : ℝ)^r / (hs.n i : ℝ)^2) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hr)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hs.grows)
  apply h.congr'
  filter_upwards [hs.grows.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub (Nat.cast_pos.mpr hi : 0 < (hs.n i : ℝ)), Real.rpow_two]

end Erdos713Partial.Prism.PBD
