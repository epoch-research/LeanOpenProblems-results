import Submission.MooreDiagram
import Submission.FanLiftCompress
import Submission.Compress713
import Submission.RouteTwin
import Submission.FanTrim

/-! # Incompatible orders for the extremal numbers of the fan graphs

The hypothesized asymptotic equivalent would force dense fan-free graphs of
controlled degree at all sufficiently large orders. At the orders
`s r * (2 * 4^j)`, twin-supported common neighborhoods compress such a host
onto a quotient which, by the characteristic-two obstruction in the partial
Latin square, contains the diagram needed to lift the forbidden fan itself.
-/

namespace Erdos713.Terminal
open Erdos713.Fan Erdos713.Compress Erdos713.Moore Erdos713.Moore.Trim Filter
set_option exponentiation.threshold 300

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
  {good : Finset W} {rad lo hi : ℝ} (P : Packing H good rad lo hi) {r : ℕ} {d ε : ℝ}

theorem repeat_eq {I : Type*} [Fintype I] [DecidableEq I] (Q : SimpleGraph I) [DecidableRel Q.Adj] :
    Compress.qrepRepeatedMass Q = (Moore.repeatMass Q : ℝ) := by
  rw [Compress.qrepRepeatedMass_eq_natCast, Moore.repeatMass_eq_sum]
  simp only [Finset.sum_filter]; rfl

/-- At valley order for the packing centers, compression + room forces an ordinary copy. -/
theorem compressed_valley_lifts (A : Compressed H P (s r) d ε) {j : ℕ}
    (hv : Valley P.centers.card j) (hk : Kmin ≤ P.centers.card.sqrt)
    (hr : 100 ≤ r) (hε₀ : 0 ≤ ε) (hε : 10*ε ≤ delta)
    (hscale : d^2 = s r * (Fintype.card W : ℝ))
    (hbig : 300 * ((Fintype.card (V r) : ℝ) + 100*s r) ≤ d) : (G r).IsContained H := by
  have hs : 0 < (s r : ℝ) := Nat.cast_pos.mpr (by unfold s; positivity)
  have hd : 0 ≤ d := (by positivity : 0 ≤ 300 * ((Fintype.card (V r) : ℝ) + 100*s r)).trans hbig
  have hδ : delta ≤ 1/100000000 := by rw [delta_eq]; norm_num
  have heps : ε ≤ 1/100000000 := by linarith only [hδ, hε, hε₀]
  obtain ⟨edges,hrep⟩ := A.bounds_at_order hs hd hε₀ (by linarith only [heps]) hscale
  let Q := Compress.Q H P.C ε
  have ed : (1-delta) * P.centers.card * Real.sqrt P.centers.card ≤ (Fintype.card Q.Dart : ℝ) := by
    apply le_trans _ edges
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1)
      (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have mass : (Moore.repeatMass Q : ℝ) ≤ delta * (P.centers.card : ℝ)^2 := by
    rw [← repeat_eq]; exact hrep.trans (mul_le_mul_of_nonneg_right hε (sq_nonneg _))
  obtain ⟨D⟩ := valley_diagram Q (by simpa only [Fintype.card_coe] using hv)
    (by simpa only [Fintype.card_coe] using hk) (by simpa only [Fintype.card_coe] using ed)
    (by simpa only [Fintype.card_coe] using mass)
  -- Reuse exactly the same centers and C; A has the possibly stronger size bounds.
  let P' : Packing H good rad ((1-ε)*s r) ((1+ε)*s r) := { P with
    size_lo := fun i => (A.size_bounds i).1, size_hi := fun i => (A.size_bounds i).2 }
  apply D.lift_packing_of_diameter H P' hr (le_refl Q) heps
    (mul_le_mul_of_nonneg_right (by linarith only [heps]) hs.le)
    (mul_le_mul_of_nonneg_right (by linarith only [heps]) hs.le) A.center_degree_ge _ hbig
  intro i x y hx hy
  linarith only [A.diam_le i hx hy,
    mul_le_mul_of_nonneg_right (by linarith only [heps] : 3000000*ε ≤ 1) hd]

/-- Applying all-order near-critical density at a sufficiently late off-field order. -/
theorem not_finConjecture : ¬ FinConjecture := by
  classical
  intro conj
  let η : ℝ := delta / 10
  let u : ℝ := η^2/100000
  have hη : 0 < η := div_pos delta_pos (by norm_num)
  have hδ : delta ≤ 1/100000000 := by rw [delta_eq]; norm_num
  have hη1 : η ≤ 1/100 := by dsimp only [η]; linarith only [hδ]
  have hu : 0 < u := by dsimp only [u]; positivity
  have hu1 : u ≤ 1 := by dsimp only [u]; nlinarith only [hη1, mul_le_mul_of_nonneg_left hη1 hη.le]
  -- The fan parameter is fixed only after choosing the target accuracies.
  obtain ⟨r, hr, htrim, hlocal⟩ := ((eventually_ge_atTop (100:ℕ)).and
    ((eventually_conjecture_trim conj).and (Erdos713.Routing.eventually_twinInputs hu hu1))).exists
  have hsr : 0 < s r := by unfold s; positivity
  have hs' : (0:ℝ) < s r := Nat.cast_pos.mpr hsr
  let d₀ (n : ℕ) : ℝ := Real.sqrt (s r) * Real.sqrt n
  have hdlim : Tendsto d₀ atTop atTop := (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop (Real.sqrt_pos.mpr hs')
  obtain ⟨D, hD, hosts⟩ := htrim (u^10) (by positivity)
  obtain ⟨cut, hc⟩ := eventually_atTop.mp ((hosts.and (hlocal D hD)).and
    ((hdlim.const_mul_atTop (r := u^10) (by positivity)).eventually_ge_atTop 1 |>.and
      (((hdlim.const_mul_atTop (r := u) hu).eventually_ge_atTop (s r)).and
        (hdlim.eventually_ge_atTop (300 * ((Fintype.card (Fan.V r) : ℝ) + 100 * s r))))))
  let j := max cut (Kmin^2)
  let m : ℕ := 2 * 4^j
  let n := s r * m
  have hj : j ≤ 4^j := (Nat.lt_pow_self (by decide : 1 < 4)).le
  have hcn : cut ≤ n := (le_max_left _ _).trans (hj.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Nat.le_mul_of_pos_left _ hsr)))
  obtain ⟨⟨⟨H, hf, hcap, he⟩, hlocal'⟩, habsorb, hsd, hbig⟩ := hc n hcn
  obtain ⟨T,hT⟩ := hlocal' H hf hcap
  have hndiv : ((Fintype.card (Fin n) : ℕ) : ℝ) / s r = m := by
    rw [Fintype.card_fin, div_eq_iff hs'.ne']; dsimp only [n]; push_cast; ring
  have hscale : (d₀ n)^2 = (s r : ℝ) * Fintype.card (Fin n) := by
    simp only [d₀, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (s r : ℝ)), Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n), Fintype.card_fin]
  have hmean : (1-u^10) * (Fintype.card (Fin n) : ℝ) * d₀ n ≤ ∑ x, (H.degree x : ℝ) := by
    rw [sat_sum_degrees_eq, Fintype.card_fin]; dsimp only [d₀]; linarith only [he]
  have hd : 0 < d₀ n := lt_of_lt_of_le (by positivity : 0 < 300 * ((Fintype.card (Fan.V r) : ℝ) + 100 * s r)) hbig
  obtain ⟨good,P,A⟩ := compress_of_twin_inputs H T hT hs' hd hu hη hη1 (le_refl _) hscale habsorb hsd hmean
  obtain ⟨hlo,hhi⟩ := A.order_bounds
  rw [hndiv] at hlo hhi
  have hv : Valley P.centers.card j := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hal := mul_le_mul_of_nonneg_right hη1 hm
    change 99 * m ≤ 100 * P.centers.card ∧ 99 * P.centers.card ≤ 100 * m
    constructor
    · exact_mod_cast (by linarith only [hlo,hal] : (99:ℝ)*m ≤ 100 * P.centers.card)
    · exact_mod_cast (by linarith only [hhi,hal,hm] : (99:ℝ)*P.centers.card ≤ 100 * m)
  have hlarge : Kmin ≤ P.centers.card.sqrt := by
    apply Nat.le_sqrt'.2
    have hv' := hv.1
    exact (le_max_right _ _).trans (hj.trans (by omega))
  exact hf (compressed_valley_lifts H P A hv hlarge hr hη.le
    (by dsimp only [η]; linarith) hscale hbig)

end Erdos713.Terminal
