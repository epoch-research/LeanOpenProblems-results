import Submission.Proof.StaticPayoffFirstJet
import Submission.Proof.StaticPayoffCoefficient
import Submission.Proof.StaticPayoffRates

/-! # The *full* captured count, with variable degree

First put the diameter sites and both unsafe sets back. The dyadic exponent
still works since `14/H ≤ 1/2`. Only then take the relative count. The
polynomial coefficient and its degree are fixed before `D`, the tables, and
the actual functions providing their velocities.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack MateGate
open PacketBlock.Seven (formatBudget scalePower coefficient)
open Audit104.VelocityReflect (Input)
open scoped Classical

/-- Real arithmetic, with *all* large powers kept symbolic. -/
private theorem put_back {n s u E d D A H : ℕ} (hn : 0<n) (hh : 28 ≤ H) (size : s ≤ u+E)
    (surv : u^H ≤ A^H*n^(2*H-14)) (diam : d^2 ≤ 3*n^3) (exc : E ≤ d+2*D*(1+(D+1)*(n*2))) :
    (s:ℝ) ≤ ((A+2+2*D*(1+2*(D+1)):ℕ):ℝ)*(n:ℝ)^((2:ℝ)-14/H) := by
  let x := (n:ℝ)^((2:ℝ)-14/H)
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (28:ℝ) ≤ H := by exact_mod_cast hh
  have half : 14/(H:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have nx : (n:ℝ) ≤ x := (Real.rpow_one (n:ℝ)).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one (by linarith only [half]))
  have sqrtx : (n:ℝ)^(3/2:ℝ) ≤ x := Real.rpow_le_rpow_of_exponent_le one (by linarith only [half])
  have dsq : (d:ℝ)^2 ≤ 3*(n:ℝ)^3 := by exact_mod_cast diam
  have sq : ((n:ℝ)^(3/2:ℝ))^2 = (n:ℝ)^3 := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  have dr : (d:ℝ) ≤ 2*(n:ℝ)^(3/2:ℝ) := by
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [mul_pow,sq]; nlinarith only [dsq,pow_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) 3]
  have dn := dr.trans (mul_le_mul_of_nonneg_left sqrtx (by norm_num : (0:ℝ) ≤ 2))
  have linear : 2*D*(1+(D+1)*(n*2)) ≤ (2*D*(1+2*(D+1)))*n := by nlinarith only [Nat.mul_le_mul_left (2*D) hn]
  have en : E ≤ d+(2*D*(1+2*(D+1)))*n := exc.trans (Nat.add_le_add_left linear _)
  have e : (E:ℝ) ≤ d+(2*(D:ℝ)*(1+2*(D+1)))*n := by exact_mod_cast en
  have s' : (s:ℝ) ≤ u+ (E:ℝ) := by exact_mod_cast size
  have u' : (u:ℝ) ≤ A*x := real_of_power hh surv
  change (s:ℝ) ≤ _*x; push_cast
  linarith only [s',u',e,dn,mul_le_mul_of_nonneg_left nx (by positivity : 0 ≤ 2*(D:ℝ)*(1+2*(D+1)))]

variable {T : MesoPack.Table} {D : ℕ}

/-- The count before exclusions, not just a statement about the survivors. -/
theorem captured_count (M : MateGate.Layout T) (J : Jet T) (F G : Input) (hF : F ≠ 0) (hG : G ≠ 0)
    (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    ((captured M J F G).card:ℝ) ≤ fullPrice D*(T.pins.card:ℝ)^(2-sigma) := by
  rcases Nat.eq_zero_or_pos T.pins.card with hn | hn
  · have sub : captured M J F G ⊆ T.sites := filter_subset ..
    have c : (captured M J F G).card ≤ T.pins.card^2 := (card_le_card sub).trans T.sites_le
    rw [hn] at c; have eq : (captured M J F G).card = 0 := Nat.le_zero.mp (by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using c)
    rw [eq,Nat.cast_zero]; positivity
  obtain ⟨E,_,d,diam,exc,surv⟩ := first_jet_power M J hn F G hF hG df dg
  exact put_back hn (scale_ge k0) card_le_card_sdiff_add_card surv diam exc

private theorem powered_of_real {s n A H : ℕ} (hH : 28 ≤ H) (h : (s:ℝ) ≤ A*(n:ℝ)^((2:ℝ)-14/H)) :
    s^H ≤ A^H*n^(2*H-14) := by
  have hp : 0<H := by omega
  have e : (2-14/(H:ℝ))*H = ((2*H-14:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 14 ≤ 2*H)]; push_cast; field_simp
  have h' := pow_le_pow_left₀ (Nat.cast_nonneg _) h H
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),e,Real.rpow_natCast] at h'; exact_mod_cast h'

theorem captured_power (M : MateGate.Layout T) (J : Jet T) (F G : Input) (hF : F ≠ 0) (hG : G ≠ 0)
    (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    (captured M J F G).card^H ≤ (fullPrice D)^H*T.pins.card^(2*H-14) :=
  powered_of_real (scale_ge k0) (captured_count M J F G hF hG df dg)

/-- The relative count is `≤ c (D+1)^p n^(-σ)` with absolute `c,p,σ`.
Wall coefficients need not be bounded and both walls may change with `n`. -/
theorem captured_density (M : MateGate.Layout T) (J : Jet T) (hn : 0 < T.pins.card) (F G : Input)
    (hF : F ≠ 0) (hG : G ≠ 0) (df : F.totalDegree ≤ D) (dg : G.totalDegree ≤ D) :
    ((captured M J F G).card:ℝ)/(T.pins.card:ℝ)^2 ≤
      ((degreeConstant*(D+1)^degreeExponent:ℕ):ℝ)*(T.pins.card:ℝ)^(-sigma) := by
  apply (relative_of_count hn (captured_count M J F G hF hG df dg)).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fullPrice_poly D)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- For growing local parameters, choose the threshold *after* the degree
and tolerance at that parameter, not one size cutoff uniform over all degrees. -/
theorem degree_thresholds (degrees : ℕ → ℕ) (tol : ℕ → ℝ) (pos : ∀ k, 0<tol k) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ ∀ k {T : MesoPack.Table} (M : MateGate.Layout T) (J : Jet T), N k ≤ T.pins.card →
      ∀ F G : Input, F ≠ 0 → G ≠ 0 → F.totalDegree ≤ degrees k → G.totalDegree ≤ degrees k →
      ((captured M J F G).card:ℝ) ≤ tol k*(T.pins.card:ℝ)^2 := by
  choose t ht using fun k ↦ density_threshold ((degreeConstant*(degrees k+1)^degreeExponent:ℕ):ℝ) (pos k)
  let N k := (range (k+1)).sup t + (k+1)
  have lower (k : ℕ) : t k ≤ (range (k+1)).sup t := le_sup (f := t) (mem_range.mpr (Nat.lt_succ_self k))
  refine ⟨N,strictMono_nat_of_lt_succ (fun k ↦ ?_),?_⟩
  · exact Nat.add_lt_add_of_le_of_lt (sup_mono (f := t) (range_mono (Nat.le_succ (k+1)))) (Nat.lt_succ_self _)
  intro k T M J hn F G hF hG df dg
  have big : t k ≤ T.pins.card := (lower k).trans ((Nat.le_add_right ..).trans hn)
  have np : 0<T.pins.card := lt_of_lt_of_le (by dsimp [N]; omega) hn
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr np : 0 < (T.pins.card:ℝ)) 2)).mp
  exact (captured_density M J np F G hF hG df dg).trans (ht k _ big)

end
end StaticPayoff
