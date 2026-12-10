import Submission.R970.MesoGeomP4Inverse14
import Submission.R970.CellProfile4

/-!
# Physical endpoint inverse on every actual prime rectangle

For each fixed height regime, there is a single onset for all complete short
cells, prime row cells, fixed prefixes and terminals, labelings, tested modes,
and endpoints. A large Fourier coefficient of the actual rows forces a dense
geometric congruence to a short description, chosen from a dictionary that
never reads the terminal or row digits. The full dictionary costs `o(H^κ)`
for every fixed positive `κ`. The test exponents can be arbitrary real numbers.
-/

namespace Erdos970.EndpointInverse4

open Filter Finset Real Grid4 DigitalDecode4 RadialFreeze4 Function
open scoped BigOperators Classical

noncomputable section

theorem rankCap_real_le {L K : ℝ} (hL : 65 ≤ L) :
    rankCap (1 / L^K) ≤ ⌊L ^ (2*⌈K⌉₊+1)⌋₊ := by
  have hpos : 0 < L := by linarith
  have hp : 0 < L^K := rpow_pos_of_pos hpos _
  have hfit := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L) (Nat.le_ceil K)
  rw [rpow_natCast] at hfit
  unfold rankCap
  apply Nat.floor_mono
  calc
    _ = (40000 / 621) * (L^K)^2 := by field_simp; ring
    _ ≤ (40000 / 621) * (L^⌈K⌉₊)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hfit 2) (by norm_num)
    _ ≤ L * (L^⌈K⌉₊)^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by rw [pow_succ L (2*⌈K⌉₊), Nat.mul_comm 2, pow_mul, mul_comm]

/-- The row modulus eventually exceeds every possible frequency, uniformly
before choosing a specific cell or test. -/
theorem eventually_mode_lt (F : ℝ) : ∀ᶠ L : ℝ in atTop,
    L^F < exp (40/100 * L^(3/100 : ℝ)) := by
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3/100)).const_mul_left F).bound
    (by norm_num : (0:ℝ) < 1/5)
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with L h hL
  change ‖F * log L‖ ≤ 1/5 * ‖L^(3/100:ℝ)‖ at h
  rw [Real.norm_of_nonneg (rpow_nonneg hL.le _)] at h
  rw [rpow_def_of_pos hL, exp_lt_exp]
  linarith only [(le_abs_self (F * log L)).trans h, rpow_pos_of_pos hL (3/100:ℝ)]

/-- The finite money and coverage outputs, on one and the same actual grid.
`U` is the permissible dictionary size. `T` bounds the tested frequency;
`W` bounds `H/(v P g)` at just one actual free grid position. -/
structure Rectangle {s : ℕ} (D : PrimeBox (Fin s)) (n : ℕ) (δ : ℝ) (H : ℕ) (U T W : ℝ) : Prop where
  card : ∀ k : ℤ, ((templates D n δ k).card : ℝ) ≤ U
  dense : ∀ {v P : ℕ} [NeZero v] [NeZero P] (hvP : v.Coprime P)
    (hg : ∀ x r, (v*P).Coprime (D.radius x r)) (rv : ZMod v) (label : (q : ℕ) → ZMod q)
    (k : ℤ), k ≠ 0 → |(k:ℝ)| ≤ T → ∀ x₀ ∈ Set.Icc (0:ℝ) (H:ℝ),
    (∃ (x : D.Vertex) (r : D.R), (H:ℝ) / (((v*P:ℕ):ℝ) * D.radius x r) ≤ W) →
    δ ≤ ‖D.physicalMean hvP hg rv label k x₀‖ →
      ∃ θ ∈ templates D n δ k, (δ^3/1000)*D.R.card ≤
        ((matchSet D.R (pre rv label) θ P (pre rv label P)).card : ℝ)

/-- All scale/cost and full digital sampling work is internal. Only the
actual observed cell ranges, sizes and width are assumed. Distinct cell
primality, nonemptiness and order are carried by the `PrimeBox` itself. -/
theorem eventually_rectangle (s : ℕ) {K F B Cg C κ ε : ℝ} (hs : scaleAxes ⌈K⌉₊ ≤ s) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hm : 0 < Cg) (hgap : B + F + K < Cg) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := log H; let δ := 1/L^K; let n := descriptionSamples L
      ∀ Y : ℝ, L^(3/100:ℝ) ≤ Y → Y ≤ L^(8/100:ℝ) → ∀ D : PrimeBox (Fin s),
      (∀ a (p : D.S a), (p.val : ℝ) ≤ exp (45/100*Y)) →
      (∀ r : D.R, (r.val : ℝ) ∈ Set.Icc (exp (40/100*Y)) (exp (51/100*Y))) →
      (∀ r : D.R, ∀ i j : Fin s, i ≠ j → sqrt ((r.val : ℝ)/((D.S i).card * ((D.S j).card : ℝ))) ≤ exp (-(4/100)*Y)) →
      ∀ ur : ℝ, ∀ u : Fin s → ℝ, D.InCells ur u (L^(-Cg)) →
        Rectangle D n δ H (ε*(H:ℝ)^κ) (L^F) (C*L^B) := by
  have castH := tendsto_natCast_atTop_atTop (R := ℝ)
  have toLog := tendsto_log_atTop.comp castH
  have money := eventually_description_budget.{0,0} s 0 (2*⌈K⌉₊+1)
    (by norm_num : (0:ℝ) ≤ 45/100 + 45/100) (by norm_num : (0:ℝ) ≤ 1) hκ hε
  have freeze := PrimeBox.eventually_physical_freeze (ι := Fin s) (2*C) hB hm hgap
  have width := eventually_log_budget s 0 hm hgap
  filter_upwards [MesoGeom14.Decoder.eventually_of_digital K hK, castH.eventually money,
    castH.eventually freeze, castH.eventually width, toLog.eventually_ge_atTop 65,
    toLog.eventually (eventually_mode_lt F)] with H hdecode pay hfree hwidth h65 hFreq
  intro L δ n Y hlo hhi D hshort hrow hgains ur u hc
  change 65 ≤ L at h65
  have hL1 : 1 ≤ L := by linarith
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have : NeZero n := ⟨(pow_pos (Nat.floor_pos.mpr (one_le_rpow hL1 (by norm_num : (0:ℝ) ≤ 1/100))) 40).ne'⟩
  let (a : Fin s) (p : D.S a) : NeZero p.val := ⟨(D.axis_prime a _ p.property).ne_zero⟩
  refine ⟨?_, ?_⟩
  · intro k
    have hm' := pay Y hhi 1 (rankCap δ) (by simp) (rankCap_real_le h65)
    have hword := hm'.image (X := fun a ↦ ↥(D.S a)) (V := fun _ p ↦ ZMod p.val)
      (fun a ↦ primeCell_card_le_exp _ (fun p hp ↦ ⟨D.axis_prime a p hp, hshort a ⟨p,hp⟩⟩))
      (fun a p ↦ by simpa only [ZMod.card] using hshort a p) (decode D (n := n) δ k)
    simpa only [templates, Nat.cast_one, one_mul] using hword
  · intro v P _ _ hvP hg rv label k hk hk' x₀ hx₀ hbase hphys
    obtain ⟨x, r, hb⟩ := hbase
    have hw := (D.relative_le hc x r).trans (by simpa only [Fintype.card_fin] using hwidth.2.1)
    have hbase' := base_budget_of_one_radius
      (Nat.cast_pos.mpr (Nat.mul_pos (Nat.pos_of_neZero v) (Nat.pos_of_neZero P))) (baseRadius_pos ur u)
      (Nat.cast_pos.mpr (D.radius_pos x r)) hw (mul_nonneg hC (rpow_nonneg hL.le _)) hb
    have hdig := (hfree D ur u hc hvP hg rv label k x₀ hx₀ hk' (by linarith only [hbase'])).2 hphys
    have hr0 (q : D.R) : (k : ZMod q.val) ≠ 0 := by
      apply mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      intro hdiv
      apply hk (Int.eq_zero_of_abs_lt_dvd hdiv ?_)
      have hfreq : L^F < exp (40/100 * L^(3/100:ℝ)) := hFreq
      have lt' := ((hk'.trans_lt hfreq).trans_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlo
        (by norm_num : (0:ℝ) ≤ 40/100)))).trans_le (hrow q).1
      exact_mod_cast lt'
    have hPc (q : D.R) : P.Coprime q.val :=
      (Nat.coprime_mul_iff_left.mp ((hg x q).of_dvd_right (dvd_mul_right q.val ((D.axes x).M)))).2
    exact hdecode hL1 hs hlo hhi D (fun r ↦ (hrow r).2) hgains k hr0 hPc rv label hdig

/-- Certified producer profile specialization: no cell count or Fourier hypothesis
is left to the caller. `M` and every box and arithmetic datum may vary with `H`. -/
theorem eventually_profile (s : ℕ) {K F B Cg C κ ε : ℝ} (hs : scaleAxes ⌈K⌉₊ ≤ s) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hm : 0 < Cg) (hgap : B + F + K < Cg) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := log H; let δ := 1/L^K; let n := descriptionSamples L
      ∀ Y : ℝ, L^(3/100:ℝ) ≤ Y → Y ≤ L^(8/100:ℝ) →
      ∀ (M : CellProfile4.Lanes (L^(-Cg))) (b : CellProfile4.Profile s M Y),
        Rectangle b.toPrimeBox n δ H (ε*(H:ℝ)^κ) (L^F) (C*L^B) := by
  filter_upwards [eventually_rectangle s hs hK hB hC hm hgap hκ hε] with H h
  intro L δ n Y hlo hhi M b
  exact h Y hlo hhi b.toPrimeBox b.axis_le b.row_bounds (fun r i j _ ↦ b.testBias r i j) _ _ b.inCells

end
end Erdos970.EndpointInverse4
