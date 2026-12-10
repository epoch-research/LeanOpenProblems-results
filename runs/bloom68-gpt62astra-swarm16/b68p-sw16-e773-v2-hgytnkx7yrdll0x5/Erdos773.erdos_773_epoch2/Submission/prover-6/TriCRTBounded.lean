import Submission.TriCRTTransfer

/-! Global selection from the original first moment when all slots are bounded.
The input count identity has a factor of modulus ≤1. No target truncation is needed. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

/-- The three squared-amplitude budgets in the quotient grid. -/
def GridRow.budget (X : GridRow) (L : ℝ) : Prop := (∑ t,l2 (X.A₁ t)^2) ≤ L ∧
    (∑ t,l2 (X.A₂ t)^2) ≤ L ∧ (∑ t,l2 (X.A₃ t)^2) ≤ L

/-- Each `T i` is the weighted count before selecting any bin; `hc` is supplied
by (5). hE is the grid Parseval budget, *not* a pointwise peak premise. -/
theorem transfer_mean {I : Type*} (S : Finset I) (X : I → GridRow) (p : I → ℝ) (T : I → ℂ)
    {L r τ ρ E₁ E₂ E₃ : ℝ} (hL : 0 < L) (hr : 2 ≤ r) (hLr : L ≤ r^10) (hρ : 0 ≤ ρ)
    (hρr : 1/r ≤ ρ/2) (hp : ∀ i ∈ S, 0 ≤ p i) (hsub : ∑ i ∈ S,p i ≤ 1)
    (hc : ∀ i ∈ S, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ T i = w*∑ t,(X i).C t)
    (hE : ∀ i ∈ S, (X i).budget L) (hT : ρ ≤ ∑ i ∈ S,p i*‖T i‖)
    (tails : ∀ t : (i : I) → ZMod (X i).B,
      (∑ i ∈ S,p i*((X i).T₁ τ (t i))^2) ≤ E₁ ∧ (∑ i ∈ S,p i*((X i).T₂ τ (t i))^2) ≤ E₂ ∧
      (∑ i ∈ S,p i*((X i).T₃ τ (t i))^2) ≤ E₃) :
    ∃ t : (i : I) → ZMod (X i).B, ∃ U ⊆ S,
      ρ^2/(4*L^3) - (E₁+E₂+E₃)*r^106 ≤ (∑ i ∈ U,p i) ∧
      ∀ i ∈ U, ρ/2 ≤ ‖T i‖ ∧ ∃ j : ZMod (X i).row.Q, let v := (X i).row.freq (grid (t i)) j
        τ ≤ ‖hat (X i).S (X i).N (X i).f ((X i).row.w₁*v)‖ ∧
        τ ≤ ‖hat (X i).S (X i).N (X i).g ((X i).row.w₂*v)‖ ∧
        τ ≤ ‖hat (X i).S (X i).N (X i).h ((X i).row.w₃*v)‖ := by
  have h (i) (hi : i ∈ S) : ‖T i‖ ≤ ‖∑ t,(X i).C t‖ := by
    obtain ⟨w,hw,he⟩ := hc i hi; rw [he,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hw
  have h2 (i) (hi : i ∈ S) : ‖T i‖^2 ≤ L^3 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2).trans
    apply (triple_sq_le (X i).C (fun t => l2 ((X i).A₁ t)) (fun t => l2 ((X i).A₂ t))
      (fun t => l2 ((X i).A₃ t)) (fun _ => (X i).row.norm_triangle_le ..)).trans
    rw [pow_succ,sq]; obtain ⟨h1,h2,h3⟩ := hE i hi; gcongr
  have ht2 : ∑ i ∈ S,p i*‖T i‖^2 ≤ L^3 := by
    calc
      _ ≤ ∑ i ∈ S,p i*L^3 := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h2 i hi) (hp i hi)
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hsub
  let G := S.filter fun i => ρ/2 ≤ ‖T i‖
  have hlarge (i) (hi : i ∈ G) : (X i).Large r := by
    obtain ⟨hiS,hiT⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3⟩ := hE i hiS
    exact ⟨hρr.trans (hiT.trans ((h i hiS).trans (norm_sum_le ..))),h1.trans hLr,h2.trans hLr,h3.trans hLr⟩
  obtain ⟨t,U,hU,hm,H⟩ := transfer S G X p (filter_subset ..) hp hr hlarge tails
  have hm' := mass_large S p T hp hsub hρ (pow_pos hL 3) hT ht2
  refine ⟨t,U,hU.trans (filter_subset ..),(sub_le_sub_right hm' _).trans hm,fun i hi => ?_⟩
  exact ⟨(mem_filter.mp (hU hi)).2,H i hi⟩

namespace Row
variable (R : Row)

/-- Elementary scale conversion: from D/K ≤ d_i ≤ K D to s_i/s_min ≤ K².
The numerical upper bound (KD)² ≤ N suffices for s_i ≤ N. -/
theorem scale_geometry (N : ℕ) (D K : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) (hN : (K*D)^2 ≤ N)
    (hd : ∀ d ∈ ({R.a,R.b,R.c}:Finset ℕ), D ≤ K*d ∧ (d:ℝ) ≤ K*D) :
    ∀ s ∈ ({R.s₁,R.s₂,R.s₃}:Finset ℕ), s ≤ N ∧ (s:ℝ) ≤ K^2*R.smin := by
  have A := hd R.a (by simp); have B := hd R.b (by simp); have C := hd R.c (by simp)
  have ratio {d e s t : ℕ} (hd : d ≠ 0) (ds : d*s=R.Q) (et : e*t=R.Q)
      (hl : D ≤ K*d) (hu : (e:ℝ) ≤ K*D) : (s:ℝ) ≤ K^2*t := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<d by exact_mod_cast Nat.pos_of_ne_zero hd)
    have he : (d:ℝ)*s = (e:ℝ)*t := by exact_mod_cast ds.trans et.symm
    have hb := hu.trans (mul_le_mul_of_nonneg_left hl hK)
    calc
      _ = _ := he
      _ ≤ (K*(K*d))*t := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
      _ = _ := by ring
  have H {d s : ℕ} (hn : d≠0) (hc : d*s=R.Q) (hl : D ≤ K*d) : (s:ℝ) ≤ K^2*R.smin := by
    have a := ratio hn hc R.q_eq.1 hl A.2
    have b := ratio hn hc R.q_eq.2.1 hl B.2
    have c := ratio hn hc R.q_eq.2.2 hl C.2
    have hh : R.smin = R.s₁ ∨ R.smin = R.s₂ ∨ R.smin = R.s₃ := by
      rcases min_choice R.s₁ (min R.s₂ R.s₃) with h|h
      · exact Or.inl h
      · rw [show R.smin=min R.s₂ R.s₃ from h]; exact Or.inr (min_choice ..)
    rcases hh with he|he|he <;> rw [he] <;> assumption
  have cap {x y : ℕ} (hx : (x:ℝ) ≤ K*D) (hy : (y:ℝ) ≤ K*D) : x*y ≤ N := by
    exact_mod_cast (mul_le_mul hx hy (Nat.cast_nonneg _) (mul_nonneg hK hD)).trans (sq (K*D) ▸ hN)
  intro s hs; simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl
  · exact ⟨cap B.2 C.2,H R.ha R.q_eq.1 A.1⟩
  · exact ⟨cap A.2 C.2,H R.hb R.q_eq.2.1 B.1⟩
  · exact ⟨cap A.2 B.2,H R.hc R.q_eq.2.2 C.1⟩

end Row
end
end Erdos773.TriCRT
