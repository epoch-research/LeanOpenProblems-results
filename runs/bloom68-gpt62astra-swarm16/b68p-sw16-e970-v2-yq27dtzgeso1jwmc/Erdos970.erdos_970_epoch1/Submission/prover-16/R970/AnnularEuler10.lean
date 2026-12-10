import Submission.R970.AnnularMass10

/-! # Two one-sided Mertens bounds for the annular polynomials -/
namespace Erdos970.Annulus
open Fundamental FundamentalLevel Finset Filter Real Topology
noncomputable section

theorem uniform_euler_lower : ∃ v > (0:ℝ), ∀ {Q : ℝ}, 2 ≤ Q → ∀ P ⊆ primes Q,
    v/log Q ≤ euler P := by
  obtain ⟨K,hK,hband⟩ := Mertens.primeBand_exists
  let C := bandFactor K
  have hC : 0<C := exp_pos _
  have hl2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  refine ⟨log 2/C,div_pos hl2 hC,?_⟩
  intro Q hQ P hP
  have hp (p : ℕ) (h : p ∈ P) := Nat.mem_primesLE.mp (hP h)
  have hh := log_le_scaled_log hK.le hband (P:=P) (w:=⌊Q⌋₊) (p:=2)
    (fun p h => ⟨(hp p h).2, (hp p h).1⟩) le_rfl (Nat.le_floor hQ)
  have hscale : Support.scale P 2 = euler P := by
    rw [Support.scale,filter_eq_self.mpr fun p h => (hp p h).2.two_le]; rfl
  rw [hscale] at hh
  have hf : (0:ℝ) < ⌊Q⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  have hlogQ : 0 < log Q := log_pos (by linarith)
  have hfl := log_le_log hf (Nat.floor_le (by linarith : 0 ≤ Q))
  have he := euler_pos (fun p h => (hp p h).2)
  rw [div_le_iff₀ hlogQ,div_le_iff₀ hC]
  calc
    log 2 ≤ C * euler P * log ⌊Q⌋₊ := hh
    _ ≤ C * euler P * log Q := mul_le_mul_of_nonneg_left hfl (mul_pos hC he).le
    _ = _ := by ring

/-- The elementary upper bound for a full initial segment uses the Euler
product over smooth integers; all integers up to the cut are smooth. -/
theorem euler_le_inv_log {x : ℝ} (hx : 1 < x) : euler (primes x) ≤ (log x)⁻¹ := by
  classical
  let n := ⌊x⌋₊
  let f : ℕ →* ℝ := {
    toFun := fun m => (m:ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun a b => by simp [mul_inv_rev, mul_comm] }
  have hnorm {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (p:ℝ)⁻¹ by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) (fun {_} => hnorm) (n+1)).2
  let I := Icc 1 n
  let inj : ↥I ↪ ↥(n+1).smoothNumbers := {
    toFun := fun k => ⟨k, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp k.2).1
      (Nat.lt_succ_of_le (mem_Icc.mp k.2).2)⟩,
    inj' := fun _ _ h => Subtype.ext (congrArg (fun v : ↥(n+1).smoothNumbers => (v:ℕ)) h) }
  have hs := hsum.summable.sum_le_tsum (I.attach.map inj) (fun k _ =>
    (inv_nonneg.mpr (Nat.cast_nonneg (k:ℕ)) : 0 ≤ f k))
  change ∑ i ∈ I.attach.map inj, f i ≤ ∑' m : (n+1).smoothNumbers, f m at hs
  rw [hsum.tsum_eq, Finset.sum_map] at hs
  change ∑ k ∈ I.attach, ((k:ℕ):ℝ)⁻¹ ≤ ∏ p ∈ n.primesLE, (1 - (p:ℝ)⁻¹)⁻¹ at hs
  rw [Finset.sum_attach (f:=fun k : ℕ => (k:ℝ)⁻¹), Finset.prod_inv_distrib] at hs
  have he : log x ≤ (euler (primes x))⁻¹ := by
    apply (log_le_harmonic_floor x (by linarith)).trans
    simpa [I,n,harmonic_eq_sum_Icc, euler, primes, one_div] using hs
  have hV := euler_pos (P:=primes x) (fun p hp => Nat.prime_of_mem_primesLE hp)
  simpa using inv_anti₀ (log_pos hx) he

theorem eventually_inner_sub : ∀ᶠ Q : ℝ in atTop, inner Q ∪ marks Q ⊆ primes Q := by
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_inner_le_marksLo] with Q hQ hs
  refine union_subset ((primes_mono hs).trans ?_) (sdiff_subset.trans ?_)
  · apply primes_mono; simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤Q) (by norm_num : (3/8:ℝ)≤1)
  · apply primes_mono; simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤Q) (by norm_num : (2/5:ℝ)≤1)

/-- Rate and level are chosen once, before the physical micro-exponent or the
endpoints. Either polynomial can be reused on arbitrary site bags. -/
theorem eventually_brackets : ∃ η > (0:ℝ), ∃ J : ℕ, ∀ᶠ Q : ℝ in atTop,
    let D := ⌊Q⌋₊^J
    let F := inner Q
    let E := marks Q
    ∃ _B : Bracket F D (1/1000), ∃ _U : Bracket (F∪E) D (1/1000),
      η/log Q ≤ (1-1/1000)*euler F - (1+1/1000)*euler (F∪E) := by
  obtain ⟨η,hη,hV⟩ := uniform_euler_lower
  obtain ⟨J,hJ⟩ := fundamental (1/1000) (by norm_num)
  refine ⟨η/40,by positivity,J,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_inner_sub,eventually_euler_drop] with Q hQ hsub hdrop
  let F := inner Q; let E := marks Q
  have hw : 2 ≤ ⌊Q⌋₊ := Nat.le_floor hQ
  have hup {p : ℕ} (hp : p ∈ F∪E) : p.Prime ∧ p ≤ ⌊Q⌋₊ := (Nat.mem_primesLE.mp (hsub hp)).symm
  obtain ⟨B⟩ := hJ _ hw F (fun p hp => hup (mem_union_left _ hp))
  obtain ⟨U⟩ := hJ _ hw (F∪E) (fun p hp => hup hp)
  refine ⟨B,U,?_⟩
  have hf := hV hQ F (subset_union_left.trans hsub)
  have hpos := euler_pos (P:=F) (fun p hp => (hup (mem_union_left _ hp)).1)
  change euler (F∪E) ≤ _*euler F at hdrop
  change η/40/log Q ≤ (1-1/1000)*euler F - (1+1/1000)*euler (F∪E)
  calc
    _ = (η/log Q)/40 := by ring
    _ ≤ euler F/40 := by linarith only [hf]
    _ ≤ _ := by linarith only [hdrop,hpos]

end
end Erdos970.Annulus
