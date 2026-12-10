import Submission.E713.PrismCountDefs
import Submission.E713.PPRCount
import Submission.E713.PPRSplit
import Submission.E713.PPRPlacement

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos713Partial.Prism

/-- Combine the two edge estimates. Above the linear escape term, half the
second moment survives; taking its square root gives the claimed exponent. -/
private theorem paired_estimate {m e h A B C L : ℝ} (hm : 0 ≤ m) (hh : 0 < h)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 < L)
    (hlo : m^2 ≤ h * (e + (2*A+4*C)*m))
    (hhi : e ≤ L * (17*A*(A+B+C)) * (4*h^2)^(1+1/32 : ℝ)) :
    m ≤ (8 + Real.sqrt (34*L*(4:ℝ)^(1+1/32 : ℝ))) *
        (h*(A+C) + h^(3/2+1/32 : ℝ)*Real.sqrt (A*(A+B+C))) := by
  let a := (1+1/32 : ℝ)
  let p := (3/2+1/32 : ℝ)
  let k := Real.sqrt (34*L*(4:ℝ)^a)
  let S := h*(A+C)
  let T := h^p*Real.sqrt (A*(A+B+C))
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  change m ≤ (8+k)*(S+T)
  by_cases hs : m ≤ 8*S
  · exact hs.trans (mul_le_mul (by linarith) (by linarith) hS (by linarith))
  have habsorb : 2*(h*(2*A+4*C)) ≤ m := by dsimp [S] at hs; linarith [mul_nonneg hh.le hA]
  have hm2 : m^2 ≤ 2*h*e := by nlinarith only [hlo,mul_le_mul_of_nonneg_right habsorb hm]
  have hp : h*(h^2)^a = (h^p)^2 := by
    rw [← Real.rpow_natCast_mul hh.le, mul_comm h _, ← Real.rpow_add_one hh.ne',
        ← Real.rpow_mul_natCast hh.le]
    norm_num [a,p]
  have hsq : m^2 ≤ (k*T)^2 := calc
    _ ≤ 2*h*e := hm2
    _ ≤ 2*h*(L*(17*A*(A+B+C))*(4*h^2)^a) := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ = (34*L*(4:ℝ)^a)*(h*(h^2)^a)*(A*(A+B+C)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg h)]; ring
    _ = (k*T)^2 := by
      dsimp only [k,T]; rw [hp, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
  have hlarge := le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hk hT) hsq
  exact hlarge.trans (mul_le_mul (by linarith) (by linarith) hT (by linarith))

/-- The walk bound applied to synchronized pairs of indexed entries. -/
theorem pairedBound_of_walkBound (hw : WalkBound) : PairedBound := by
  classical
  obtain ⟨L,hL,walk⟩ := PPR.walk_unsplit hw
  refine ⟨8 + Real.sqrt (34*L*(4:ℝ)^(1+1/32 : ℝ)),by positivity,?_⟩
  intro V I _ _ G s h A B C hh hA hB hC hfree cap
  let _ := Fintype.ofFinite (PPR.Node s)
  let _ := Fintype.ofFinite (PPR.Arc s)
  have hn : ¬∃ f, Clean (PPR.conflicts s cap) f := by
    rintro ⟨f,hf⟩; exact hfree (PPR.placement s f hf).contained
  have hu := walk (PPR.graph s) (PPR.conflicts s cap) (by positivity) (n := 2*h^2)
    (by positivity) (PPR.node_bound s cap) hn
  apply paired_estimate (e := Nat.card (PPR.Arc s)) (by positivity) (by exact_mod_cast hh)
    (by positivity) (by positivity) (by positivity) hL
  · exact_mod_cast PPR.count_lower s cap
  · push_cast at hu
    rwa [show 2*(2*(h:ℝ)^2) = 4*(h:ℝ)^2 by ring] at hu

end Erdos713Partial.Prism
