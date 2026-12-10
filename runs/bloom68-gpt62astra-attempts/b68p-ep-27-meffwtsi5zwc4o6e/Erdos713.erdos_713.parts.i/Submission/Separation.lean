import Submission.Prepare
import Submission.Clusters
import Submission.Quotient
import Submission.FrameRigidity
import Submission.Trim
import Submission.GateEligible

/-!
# The off-scale subsequence

At orders `2 * r k * 4^j` a quotient close to order `n / r k` has square-root
order strictly between two consecutive admissible binary windows. The parameter
`k` is chosen *after* the tolerances for the frame and quotient estimates;
all degree caps, radii and order thresholds may then depend on that fixed `k`.
-/
namespace E713
open SimpleGraph Filter Gate
noncomputable section

def trough (k j : ℕ) := 2 * r k * 4^j

theorem tendsto_trough (k : ℕ) (hk : 0 < k) : Tendsto (trough k) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).const_mul_atTop'
    (show 0 < 2*r k by unfold r; positivity)

private theorem phase_gap (j N a : ℕ)
    (lo : 1.9 * ((2:ℝ)^j)^2 ≤ N) (hi : (N:ℝ) ≤ 2.1 * ((2:ℝ)^j)^2)
    (al : 0.8 * Real.sqrt N ≤ (2:ℝ)^a) (au : (2:ℝ)^a ≤ 1.2 * Real.sqrt N) : False := by
  have sqN := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  have x : 0 < ((2:ℝ)^j)^2 := by positivity
  by_cases h : a ≤ j
  · have p := al.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)
    have ps := pow_le_pow_left₀ (by positivity) p 2
    nlinarith only [ps, lo, sqN,x]
  · have p := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show j+1 ≤ a by omega)).trans au
    rw [pow_succ] at p
    have ps := pow_le_pow_left₀ (by positivity) p 2
    nlinarith only [ps, hi, sqN,x]

/-- Uniform fractional deficit at the off-scale orders for every sufficiently large gate. -/
theorem trough_gap : ∃ loss : ℝ, 0 < loss ∧ ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    2*(extremalNumber (trough k j) (graph k):ℝ) < (1-loss)*(trough k j)*Quotient.d0 k (trough k j) := by
  obtain ⟨ε, hε, n₀, rigidity⟩ := frame_rigidity
  let e := min ε (1/100)
  have ep : 0 < e := lt_min hε (by norm_num)
  have es : e ≤ (1/100:ℝ) := min_le_right ..
  obtain ⟨η,hη,k₀,quot⟩ := Quotient.exists_graph e ep
  obtain ⟨β,hβ,hcluster⟩ := clusters η hη
  obtain ⟨ξ,hξ,hprepare⟩ := prepare β hβ
  refine ⟨ξ/2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop k₀,eventually_ge_atTop 1,hcluster,hprepare] with k hk₀ hk hc hp
  have kr : 0 < r k := by unfold r; positivity
  have kr' : 0 < (r k:ℝ) := by exact_mod_cast kr
  obtain ⟨K,hK,trim⟩ := Trim.cheap_cap k hk (ε := ξ/2 * Real.sqrt (r k)) (by positivity)
  obtain ⟨τ,hτ,hτ',prep⟩ := hp K hK
  have ht := tendsto_trough k hk
  have four := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))
  filter_upwards [ht.eventually trim,ht.eventually prep,ht.eventually (hc τ hτ hτ'),
    four.eventually_ge_atTop n₀] with j trim' prep' chooseC large
  let n := trough k j
  change 2*(extremalNumber n (graph k):ℝ) < (1-ξ/2)*n*Quotient.d0 k n
  by_contra! lb
  obtain ⟨G,hG,he⟩ := exists_gate_extremizer k n
  have he' : (arcs G:ℝ) = 2*(extremalNumber n (graph k):ℝ) := by exact_mod_cast he
  obtain ⟨H,hHG,deg,ret⟩ := trim' G hG
  have hf : (graph k).Free H := fun h => hG (h.mono_right hHG)
  have cost : ξ / 2 * Real.sqrt (r k) * scale n = ξ / 2 * (n * Quotient.d0 k n) := by
    rw [scale,Quotient.d0,Real.sqrt_mul kr'.le]; ring
  have ret' : (arcs G : ℝ) - ξ / 2 * Real.sqrt (r k) * scale n ≤ arcs H := ret
  rw [cost,he'] at ret'
  have enough : (1-ξ)*n*Quotient.d0 k n ≤ arcs H := by linarith only [ret',lb]
  obtain ⟨H',hP⟩ := prep' H hf deg enough
  obtain ⟨N,C,hC⟩ := chooseC H' hP
  obtain ⟨B,hB⟩ := quot k hk₀ n N H' C hC
  have pow4 : (4:ℝ)^j = ((2:ℝ)^j)^2 := by rw [sq,←mul_pow]; norm_num
  have order : (n:ℝ)/(r k) = 2*((2:ℝ)^j)^2 := by
    dsimp only [n,trough]; push_cast; rw [pow4]; field_simp
  have ol := hB.orderLo
  have oh := hB.orderHi
  rw [mul_div_assoc,order] at ol oh
  have pos4 : 0 ≤ ((2:ℝ)^j)^2 := by positivity
  have lo : 1.9*((2:ℝ)^j)^2 ≤ N := by nlinarith only [ol,mul_le_mul_of_nonneg_right es pos4,pos4]
  have hi : (N:ℝ) ≤ 2.1*((2:ℝ)^j)^2 := by nlinarith only [oh,mul_le_mul_of_nonneg_right es pos4,pos4]
  have nbig : n₀ ≤ N := by
    have hbig : (n₀:ℝ) ≤ (4:ℝ)^j := by exact_mod_cast large
    exact_mod_cast (show (n₀:ℝ) ≤ (N:ℝ) by rw [pow4] at hbig; linarith)
  have hB' := hB.mono (show e ≤ ε from min_le_left ..)
  obtain ⟨a,al,au⟩ := rigidity N nbig B hB'.free hB'.light hB'.many
  exact phase_gap j N a lo hi al au

end
end E713
