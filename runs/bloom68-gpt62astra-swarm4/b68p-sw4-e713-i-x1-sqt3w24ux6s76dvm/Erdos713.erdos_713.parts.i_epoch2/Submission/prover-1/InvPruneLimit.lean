import Submission.InvTilt
import Submission.InvPoor
import Submission.InvParam
import Submission.InvPowers

/-!
# Negligible exceptions and loss under good-shore restriction

The poor-set estimate controls the *original* codegree-weighted bad pairs on
`U`, including the non-rich sets of size exactly `r`. The same bound controls
the strict-excess part of `tiltErr`. We then normalize the sharp tilted
inequality by `invP n`: near equality at the base rate leaves no positive
fraction of the mass paying the larger rate.
-/

namespace Inv713
open Finset Filter
open scoped Classical Topology
noncomputable section

private theorem prune_excess_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (U : Finset V) (b r : ℕ) : badMass G U (fun v w ↦ r < cd G v w) ≤
      badMass G U (fun v w ↦ r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b 5 (co G v w))) := by
  unfold badMass
  refine sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ ?_
  by_cases he : v ≠ w ∧ r < cd G v w
  · rw [if_pos he, if_pos ⟨he.1, Or.inl he.2⟩]
  · simp [he]

/-- After normalizing, the star cost is a product of two ratios; only the
second factor has to go to zero. -/
private theorem prune_fault_bound {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (L K b r : ℕ) (hK : ∀ x v, G.Adj x v → h G L x v ≤ K)
    (hno : ∀ Q : Finset (Fin n), Q.card = r + 1 → ¬rich G U b 5 Q) :
    (badMass G U (fun v w ↦ r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b 5 (co G v w))) : ℝ) /
      (n : ℝ)^2 ≤ ((r : ℝ)+1) * (((heavySum G L : ℝ) + lowSquares G L) / (n : ℝ)^2 +
        ((mass G : ℝ)/invP n) * ((K : ℝ)^4 * b / Real.sqrt n)) := by
  have hb := poor_badMass_le G U L r 5 b K (by decide) hK hno
  have hh := Nat.le_mul_of_pos_left (heavySum G L) (Nat.succ_pos r)
  have hnat := hb.trans (Nat.add_le_add_right hh _)
  rw [← Nat.mul_add] at hnat
  have hreal : (badMass G U (fun v w ↦ r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b 5 (co G v w))) : ℝ) ≤
      ((r : ℝ)+1) * (heavySum G L + ((lowSquares G L : ℝ) + mass G * (K : ℝ)^4 * b)) := by
    exact_mod_cast hnat
  apply (div_le_div_of_nonneg_right hreal (sq_nonneg _)).trans_eq
  rw [div_mul_div_comm, invP_mul_sqrt]
  ring

/-- The combinatorial overlap budget contains natural division. Its cast is
*bounded above* by field division, with no divisibility assumption. -/
private theorem prune_exc_bound {n : ℕ} (G : SimpleGraph (Fin n)) (L K s : ℕ) (hn : 0 < n) :
    (tiltExcBound G L s K : ℝ) / invP n ≤
      2 * ((s : ℝ) / Real.sqrt n) + ((mass G : ℝ)/invP n) * ((K : ℝ)^2 / L) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd : ((mass G * K^2 / L : ℕ) : ℝ) ≤ (mass G : ℝ) * (K : ℝ)^2 / L := by
    calc
      _ ≤ ((mass G * K^2 : ℕ) : ℝ) / L := Nat.cast_div_le
      _ = _ := by norm_cast
  have he : (tiltExcBound G L s K : ℝ) ≤ 2 * (n : ℝ) * s + (mass G : ℝ) * (K : ℝ)^2 / L := by
    simpa only [tiltExcBound, Nat.cast_add, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] using
      add_le_add_right hd (2 * (n : ℝ) * s)
  apply (div_le_div_of_nonneg_right he (by rw [invP_eq]; positivity)).trans_eq
  rw [add_div, invP_eq, mul_comm 2, mul_assoc, mul_div_mul_left _ _ hn'.ne']
  ring

section Limits
variable {ι : Type*} {l : Filter ι}

private theorem prune_fault_limit (n L K b : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (U : (i : ι) → Finset (Fin (n i))) (r : ℕ)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hmom : Tendsto (fun i ↦ ((heavySum (G i) (L i) : ℝ) + lowSquares (G i) (L i)) /
      (n i : ℝ)^2) l (𝓝 0))
    (hsmall : Tendsto (fun i ↦ (K i : ℝ)^4 * b i / Real.sqrt (n i)) l (𝓝 0))
    (hK : ∀ᶠ i in l, ∀ x v, (G i).Adj x v → h (G i) (L i) x v ≤ K i)
    (hno : ∀ᶠ i in l, ∀ Q : Finset (Fin (n i)), Q.card = r + 1 → ¬rich (G i) (U i) (b i) 5 Q) :
    Tendsto (fun i ↦ (badMass (G i) (U i) (fun v w ↦ r < cd (G i) v w ∨
      (cd (G i) v w = r ∧ ¬rich (G i) (U i) (b i) 5 (co (G i) v w))) : ℝ) / (n i : ℝ)^2) l (𝓝 0) := by
  have hu := (hmom.add (hm.mul hsmall)).const_mul ((r : ℝ)+1)
  simp only [mul_zero, add_zero] at hu
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_ hu
  filter_upwards [hK, hno] with i hk hn
  exact prune_fault_bound (G i) (U i) (L i) (K i) (b i) r hk hn

private theorem prune_err_limit (n L b : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (U : (i : ι) → Finset (Fin (n i))) (r : ℕ) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hmom : Tendsto (fun i ↦ ((heavySum (G i) (L i) : ℝ) + lowSquares (G i) (L i)) /
      (n i : ℝ)^2) l (𝓝 0))
    (hF : Tendsto (fun i ↦ (badMass (G i) (U i) (fun v w ↦ r < cd (G i) v w ∨
      (cd (G i) v w = r ∧ ¬rich (G i) (U i) (b i) 5 (co (G i) v w))) : ℝ) / (n i : ℝ)^2) l (𝓝 0)) :
    Tendsto (fun i ↦ (tiltErr (G i) (U i) (L i) r : ℝ) / (n i : ℝ)^2) l (𝓝 0) := by
  have hm₂ : Tendsto (fun i ↦ (mass (G i) : ℝ) / (n i : ℝ)^2) l (𝓝 0) := by
    simpa only [Function.comp_apply, div_mul_div_comm, invP_mul_sqrt, mul_one, mul_zero] using
      hm.mul (inv_one_div_sqrt.comp hn)
  have hex : Tendsto (fun i ↦ (badMass (G i) (U i) (fun v w ↦ r < cd (G i) v w) : ℝ) /
      (n i : ℝ)^2) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun i ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (prune_excess_le (G i) (U i) (b i) r)) (sq_nonneg _)) hF
  simpa only [tiltErr, Nat.cast_add, add_div, add_assoc, add_zero] using (hm₂.add hmom).add hex

private theorem prune_exc_limit (n L K s : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (r : ℕ) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hKL : Tendsto (fun i ↦ (K i : ℝ)^2 / L i) l (𝓝 0))
    (hs : Tendsto (fun i ↦ (s i : ℝ) / Real.sqrt (n i)) l (𝓝 0)) :
    Tendsto (fun i ↦ (tiltExcBound (G i) (L i) (s i) (K i) : ℝ) / invP (n i)) l (𝓝 0) := by
  have hu := (hs.const_mul 2).add (hm.mul hKL)
  simp only [mul_zero, add_zero] at hu
  refine squeeze_zero' (.of_forall fun i ↦ by rw [invP_eq]; positivity) ?_ hu
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact prune_exc_bound (G i) (L i) (K i) (s i) hi

private theorem prune_mass_restrict_le {V : Type*} [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    mass (restrict G U) ≤ mass G := by
  refine sum_le_sum fun x _ ↦ card_le_card ?_
  exact fun _ hy ↦ (mem_nb ..).mpr (((mem_nb ..).mp hy).1)

/-- The leading term is exactly one after normalization. The error from the
square count is `2 * sqrt E / n`, and the denominator is the fixed strict
rate gap, not an unspecified positive constant. -/
private theorem prune_normalized_lost {n : ℕ} (G : SimpleGraph (Fin n)) (L K s r : ℕ)
    (hn : 0 < n) (hL : 0 < L) (hr : 0 < r) (hK : ∀ x v, G.Adj x v → h G L x v ≤ K) :
    let U := good G L r s
    ((mass G - mass (restrict G U) : ℕ) : ℝ) / invP n ≤
      (1 + 2 * (Real.sqrt (tiltErr G U L r) / n) + tiltRate r * ((tiltExcBound G L s K : ℝ) / invP n) -
        tiltBase r * ((mass G : ℝ) / invP n)) / (tiltRate r - tiltBase r) := by
  dsimp only
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt := Real.sqrt_pos.mpr hpos
  have hgap := sub_pos.mpr (tilt_rate_gt r hr)
  have hb := tilt_lost_mass_le G L r s K hL hr hK
  simp only [Fintype.card_fin] at hb
  apply (div_le_div_of_nonneg_right hb (by rw [invP_eq]; positivity)).trans_eq
  rw [invP_eq]
  field_simp [hpos.ne', hsqrt.ne', hgap.ne']

/-- Abstract pruning limit: the cutoffs may vary, subject only to the three
real ratio limits and eventual positivity of the high-codegree threshold. -/
theorem inv_prune_limit_of_ratios (n L K s b : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i)))
    (r : ℕ) (hr : 0 < r) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hmom : Tendsto (fun i ↦ ((heavySum (G i) (L i) : ℝ) + lowSquares (G i) (L i)) /
      (n i : ℝ)^2) l (𝓝 0))
    (hK : ∀ᶠ i in l, ∀ x v, (G i).Adj x v → h (G i) (L i) x v ≤ K i)
    (hno : ∀ᶠ i in l, ∀ Q : Finset (Fin (n i)), Q.card = r + 1 →
      ¬rich (G i) (good (G i) (L i) r (s i)) (b i) 5 Q)
    (hL : ∀ᶠ i in l, 0 < L i)
    (hKB : Tendsto (fun i ↦ (K i : ℝ)^4 * b i / Real.sqrt (n i)) l (𝓝 0))
    (hKL : Tendsto (fun i ↦ (K i : ℝ)^2 / L i) l (𝓝 0))
    (hs : Tendsto (fun i ↦ (s i : ℝ) / Real.sqrt (n i)) l (𝓝 0)) :
    let U (i : ι) := good (G i) (L i) r (s i)
    Tendsto (fun i ↦ (badMass (G i) (U i) (fun v w ↦ r < cd (G i) v w ∨
      (cd (G i) v w = r ∧ ¬rich (G i) (U i) (b i) 5 (co (G i) v w))) : ℝ) / (n i : ℝ)^2) l (𝓝 0) ∧
    Tendsto (fun i ↦ (mass (restrict (G i) (U i)) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)) := by
  let U (i : ι) := good (G i) (L i) r (s i)
  have hF := prune_fault_limit n L K b G U r hm hmom hKB hK hno
  refine ⟨hF, ?_⟩
  have hE := prune_err_limit n L b G U r hn hm hmom hF
  have hX := prune_exc_limit n L K s G r hn hm hKL hs
  have hroot : Tendsto (fun i ↦ Real.sqrt (tiltErr (G i) (U i) (L i) r) / (n i : ℝ)) l (𝓝 0) := by
    simpa only [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_zero] using hE.sqrt
  have hcancel : tiltBase r * Real.sqrt r = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)).ne'
  have hu := ((((tendsto_const_nhds (x := (1 : ℝ))).add (hroot.const_mul 2)).add
    (hX.const_mul (tiltRate r))).sub (hm.const_mul (tiltBase r))).div_const (tiltRate r - tiltBase r)
  simp only [mul_zero, add_zero, hcancel, sub_self, zero_div] at hu
  have hloss : Tendsto (fun i ↦ ((mass (G i) - mass (restrict (G i) (U i)) : ℕ) : ℝ) /
      invP (n i)) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ ↦ by rw [invP_eq]; positivity) ?_ hu
    filter_upwards [hn.eventually_gt_atTop 0, hL, hK] with i hni hLi hKi
    exact prune_normalized_lost (G i) (L i) (K i) (s i) r hni hLi hr hKi
  have hm' := hm.sub hloss
  rw [sub_zero] at hm'
  apply hm'.congr
  intro i
  rw [Nat.cast_sub (prune_mass_restrict_le (G i) (U i))]
  ring

/-- For the inverse parameters, the bad-pair mass on the good shore is
`o(n²)`, while restricting to that shore preserves the limiting density
`√r` on the original `n^(3/2)` scale. No rate hypotheses on the cutoffs
are required. -/
theorem inv_prune_limit (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i))) (r : ℕ)
    (hr : 0 < r) (hn : Tendsto n l atTop)
    (hm : Tendsto (fun i ↦ (mass (G i) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)))
    (hmom : Tendsto (fun i ↦ ((heavySum (G i) (invL (n i)) : ℝ) + lowSquares (G i) (invL (n i))) /
      (n i : ℝ)^2) l (𝓝 0))
    (hK : ∀ᶠ i in l, ∀ x v, (G i).Adj x v → h (G i) (invL (n i)) x v ≤ invK (n i))
    (hno : ∀ᶠ i in l, ∀ Q : Finset (Fin (n i)), Q.card = r + 1 →
      ¬rich (G i) (good (G i) (invL (n i)) r (invS (n i))) (invB (n i)) 5 Q) :
    let U (i : ι) := good (G i) (invL (n i)) r (invS (n i))
    Tendsto (fun i ↦ (badMass (G i) (U i) (fun v w ↦ r < cd (G i) v w ∨
      (cd (G i) v w = r ∧ ¬rich (G i) (U i) (invB (n i)) 5 (co (G i) v w))) : ℝ) / (n i : ℝ)^2) l (𝓝 0) ∧
    Tendsto (fun i ↦ (mass (restrict (G i) (U i)) : ℝ) / invP (n i)) l (𝓝 (Real.sqrt r)) :=
  inv_prune_limit_of_ratios n (invL ∘ n) (invK ∘ n) (invS ∘ n) (invB ∘ n) G r hr hn hm hmom hK hno
    ((hn.eventually (inv_thresholds 1)).mono fun _ h ↦ h.1) (inv_pow_K4B.comp hn) (inv_pow_K2L.comp hn)
    (inv_pow_S.comp hn)

end Limits
end
end Inv713
