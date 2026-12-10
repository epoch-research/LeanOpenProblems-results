import Submission.E713.PortGap
import Submission.E713.PortClusters
import Submission.E713.PortQuot

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port
namespace Moments
open Gap
variable {n : ℕ → ℕ} {X : ∀ i, SimpleGraph (Fin (n i))}

def normDarts {n0 : ℕ} (G : SimpleGraph (Fin n0)) : ℝ := (Darts G : ℝ) / (n0 * D n0)

def rows (r : Reduction X) (i : ℕ) : RowFacts (r.data i) := (hasRowFacts (r.data i)).some

def er (r : Reduction X) (i : ℕ) : ℝ :=
  max ((r.data i).mass - 3 * (PoorDarts (r.graph i) : ℝ)) 0 / (8 * (n i : ℝ) * D (n i)) +
    ((r.data i).badW : ℝ) / (n i : ℝ)^2

def sl (r : Reduction X) (i : ℕ) : ℝ := (∑ a, (rowMass (r.data i) a -
  (r.graph i).degree a * ((rows r i).u a - 1))) / ((n i : ℝ)*D (n i))

def richCost (r : Reduction X) (i : ℕ) : ℝ :=
  ((Darts (r.graph i) : ℝ) - PoorDarts (r.graph i)) / ((n i : ℝ)*D (n i))

lemma norm_nonneg {n0 : ℕ} (G : SimpleGraph (Fin n0)) : 0 ≤ normDarts G :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (D_nonneg n0))
lemma sl_nonneg (r : Reduction X) (i : ℕ) : 0 ≤ sl r i :=
  div_nonneg (sum_nonneg (fun _ _ => rowSlack_nonneg _ _)) (mul_nonneg (Nat.cast_nonneg _) (D_nonneg _))
lemma richCost_nonneg (r : Reduction X) (i : ℕ) : 0 ≤ richCost r i :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast poorDarts_le (r.graph i)))
    (mul_nonneg (Nat.cast_nonneg _) (D_nonneg _))

lemma er_zero (r : Reduction X) : Tendsto (er r) atTop (𝓝 0) := by
  have h := (r.budget.div_const 8).add r.bad
  norm_num at h
  apply h.congr
  intro i
  unfold er D
  rw [div_div]
  ring

lemma inverse_small (hn : Tendsto n atTop atTop) : Tendsto (fun i => (D (n i))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).comp hn)

lemma norm_sum (r : Reduction X) : Tendsto (fun i => normDarts (X i) - normDarts (r.graph i)) atTop (𝓝 0) := by
  simpa only [normDarts, D, ← sub_div] using r.loss

lemma sq_ratio_eq {n0 : ℕ} (hn : 0 < n0) (G : SimpleGraph (Fin n0)) :
    (Darts G : ℝ) / (n0 : ℝ)^2 = normDarts G * (D n0)⁻¹ := by
  have hn' := (Nat.cast_pos.mpr hn : 0 < (n0:ℝ))
  have hd := D_pos hn
  unfold normDarts
  field_simp
  nlinarith [D_sq n0]

lemma norm_avg_eq {n0 : ℕ} (G : SimpleGraph (Fin n0)) :
    avg n0 (x G) = normDarts G / 2 := by rw [avg_x_eq]; unfold normDarts; ring

lemma inequality (r : Reduction X) (i : ℕ) (hi : 0 < n i) :
  avg (n i) (S (rows r i)) + sl r i/8 + 3*richCost r i/8 ≤
    2 - normDarts (r.graph i) + er r i + normDarts (r.graph i) * (D (n i))⁻¹ := by
  have h := Gap.budget (rows r i) hi
  rw [norm_avg_eq, sq_ratio_eq hi] at h
  unfold sl richCost er
  convert h using 1 <;> ring

lemma sparse_upper (r : Reduction X) (hn : Tendsto n atTop atTop) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, normDarts (X i) < 2 + ε := by
  have ev : ∀ᶠ i in atTop, 0 < n i := hn.eventually_ge_atTop 1
  let a := fun i => normDarts (r.graph i)
  have H : ∀ᶠ i in atTop, a i ≤ 2 + er r i + a i * (D (n i))⁻¹ := by
    filter_upwards [ev] with i hi
    linarith only [inequality r i hi, sl_nonneg r i, richCost_nonneg r i,
      avg_nonneg (S_nonneg (rows r i))]
  have hv := inverse_small hn
  have hb : ∀ᶠ i in atTop, a i ≤ 6 := by
    filter_upwards [H, (er_zero r).eventually_lt_const (by norm_num : (0:ℝ)<1),
      hv.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with i hi h1 h2
    have ht := mul_le_mul_of_nonneg_left h2.le (norm_nonneg (r.graph i))
    linarith only [hi,h1,ht]
  have hsmall : Tendsto (fun i => a i * (D (n i))⁻¹) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun i => mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (D_nonneg _))))
      (hb.mono (fun i hi => mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr (D_nonneg _))))
    simpa using hv.const_mul 6
  have hh := ((er_zero r).add hsmall).add (norm_sum r)
  norm_num at hh
  filter_upwards [H, hh.eventually_lt_const he] with i hi he'
  dsimp only [a] at *
  linarith only [hi,he']

lemma near_reduced (r : Reduction X)
    (hpeak : Tendsto (fun i => normDarts (X i)) atTop (𝓝 2)) :
    Tendsto (fun i => normDarts (r.graph i)) atTop (𝓝 2) := by
  have hh := hpeak.sub (norm_sum r)
  simpa only [sub_sub_cancel, sub_zero] using hh

theorem peak (r : Reduction X) (hn : Tendsto n atTop atTop)
    (hpeak : Tendsto (fun i => normDarts (X i)) atTop (𝓝 2)) : Nonempty (MomentPeak r) := by
  have hg := near_reduced r hpeak
  have hv := inverse_small hn
  have ev : ∀ᶠ i in atTop, 0 < n i := hn.eventually_ge_atTop 1
  let S0 := fun i => avg (n i) (S (rows r i))
  let U := fun i => 2 - normDarts (r.graph i) + er r i + normDarts (r.graph i) * (D (n i))⁻¹
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa [U] using ((hg.const_sub 2).add (er_zero r)).add (hg.mul hv)
  have hS0 (i : ℕ) : 0 ≤ S0 i := avg_nonneg (S_nonneg (rows r i))
  have tot : ∀ᶠ i in atTop, S0 i + sl r i/8 + 3*richCost r i/8 ≤ U i :=
    ev.mono (fun i hi => inequality r i hi)
  have hsz : Tendsto S0 atTop (𝓝 0) :=
    squeeze_zero' (.of_forall hS0) (tot.mono fun i hi => by linarith only [hi,sl_nonneg r i,richCost_nonneg r i]) hU
  have hsl : Tendsto (sl r) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (sl_nonneg r))
      (g := fun i => 8*U i) (tot.mono (fun i hi => by linarith only [hi,hS0 i,richCost_nonneg r i]))
    simpa using hU.const_mul 8
  have hri : Tendsto (richCost r) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (richCost_nonneg r))
      (g := fun i => (8/3)*U i) (tot.mono (fun i hi => by linarith only [hi,hS0 i,sl_nonneg r i]))
    simpa using hU.const_mul (8/3)
  let ap := fun i => avg (n i) (p (rows r i))
  let aq := fun i => avg (n i) (q (rows r i))
  have hap : ∀ᶠ i in atTop, ap i ≤ 3 := by
    have hbud := r.budget.eventually_lt_const (by norm_num : (0:ℝ)<1)
    filter_upwards [hbud, hg.eventually_lt_const (by norm_num : (2:ℝ)<3)] with i hb hm
    have ht := avg_p_le (rows r i)
    rw [norm_avg_eq, show 8 * (n i : ℝ) * D (n i) = ((n i : ℝ) * D (n i)) * 8 by ring, ← div_div] at ht
    change _ / ((n i : ℝ) * D (n i)) < 1 at hb
    dsimp only [ap]; linarith only [ht,hb,hm]
  have haq : ∀ᶠ i in atTop, aq i ≤ 3 := by
    have hbd := r.bad.eventually_lt_const (by norm_num : (0:ℝ)<1)
    have hsm : Tendsto (fun i => normDarts (r.graph i) * (D (n i))⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using hg.mul hv
    filter_upwards [ev,hbd,hsm.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i hi hb hm
    have ht := avg_q_le (rows r i) hi
    rw [sq_ratio_eq hi] at ht
    dsimp only [aq]; linarith only [ht,hb,hm]
  have hsqrt : Tendsto (fun i => Real.sqrt (S0 i)*3) atTop (𝓝 0) := by simpa using hsz.sqrt.mul_const 3
  let lp := fun i => avg (n i) (fun a => |p (rows r i) a - 1|)
  let lq := fun i => avg (n i) (fun a => |q (rows r i) a - 1|)
  have hp : Tendsto lp atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun i => avg_nonneg fun _ => abs_nonneg _)) _ hsqrt
    filter_upwards [hap,ev] with i hi hni
    exact (avg_abs_p_sub_one_le (rows r i) hni).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hi]⟩) (Real.sqrt_nonneg _))
  have hq : Tendsto lq atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun i => avg_nonneg fun _ => abs_nonneg _)) _ hsqrt
    filter_upwards [haq,ev] with i hi hni
    exact (avg_abs_q_sub_one_le (rows r i) hni).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hi]⟩) (Real.sqrt_nonneg _))
  have hx : Tendsto (fun i => avg (n i) (fun a => |x (r.graph i) a - 1|)) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall (fun i => avg_nonneg fun _ => abs_nonneg _))
      (.of_forall (fun i => avg_abs_x_sub_one_le (rows r i)))
    simpa [lp,lq,S0] using ((hp.add hq).add hsz).div_const 3
  refine ⟨{ rows := rows r
            degreeL1 := ?_
            duL1 := ?_
            slack := hsl
            sparseRich := hri }⟩
  · simpa only [D, mul_zero] using (hx.const_mul 2).congr' (ev.mono (fun i hi => (degreeL1_eq (r.graph i) hi).symm))
  · simpa only [D, mul_zero] using (hp.const_mul 8).congr' (ev.mono (fun i hi => (duL1_eq (rows r i) hi).symm))

/-- At the sharp density the complete four-fold blow-up already occurs as an ordinary subgraph. -/
theorem base_at_peak (hn : Tendsto n atTop atTop) (r : Reduction X)
    (hpeak : Tendsto (fun i => normDarts (X i)) atTop (𝓝 2)) : Nonempty (Base X) := by
  obtain ⟨p⟩ := peak r hn hpeak
  obtain ⟨q⟩ := clusterPack_of_peak hn r p
  obtain ⟨B⟩ := base_of_pack hn (near_reduced r hpeak) p.sparseRich q
  exact ⟨{ B with lifts := fun i => (B.lifts i).trans <| SimpleGraph.IsContained.of_le (r.sub i) }⟩

end Moments
end E713.Port
