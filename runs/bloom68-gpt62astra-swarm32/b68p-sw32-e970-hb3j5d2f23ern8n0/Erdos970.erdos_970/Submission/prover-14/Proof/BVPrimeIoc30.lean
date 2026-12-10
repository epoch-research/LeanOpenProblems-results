import Submission.Proof.BVPhysical30

/-! A physical interval BV estimate for genuine (unit-weight) prime counts. Summation
by parts is done *inside* each progression, then the maximizing endpoint is chosen
separately for each modulus. The independent mass is the discrete logarithmic integral,
not the generally invalid approximation by length divided by a single logarithm. -/
namespace BVPrimeIoc30
open Finset Filter BVInd30 BVMeanWrapper30 BVProgressions30
open scoped BigOperators

noncomputable def liWeight (k : ℕ) : ℝ := 1 / Real.log (max (k:ℝ) 2)
noncomputable def liIoc (u t : ℕ) : ℝ := ∑ k ∈ Ioc u t, liWeight k

theorem liWeight_pos (k : ℕ) : 0 < liWeight k := by
  unfold liWeight
  exact one_div_pos.mpr (Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le (le_max_right ..)))

theorem liWeight_antitone : Antitone liWeight := by
  intro j k hj; unfold liWeight
  exact one_div_le_one_div_of_le (Real.log_pos ((by norm_num : (1:ℝ)<2).trans_le (le_max_right ..)))
    (Real.log_le_log ((by norm_num : (0:ℝ)<2).trans_le (le_max_right ..)) (max_le_max (by exact_mod_cast hj) le_rfl))

theorem liWeight_le_two (k:ℕ) : liWeight k ≤ 2 := by
  refine (liWeight_antitone (Nat.zero_le k)).trans ?_
  norm_num [liWeight]
  rw [←one_div,div_le_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_gt_d9]

theorem liIoc_lower {u t : ℕ} (hut : u ≤ t) : ((t:ℝ)-u)*liWeight t ≤ liIoc u t := by
  have e := sum_le_sum (s:=Ioc u t) (f:=fun _ ↦ liWeight t) (g:=liWeight)
    (fun k hk ↦ liWeight_antitone (mem_Ioc.mp hk).2)
  simpa only [liIoc, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hut] using e

noncomputable def piIoc (n : ℕ) (a : (ZMod n)ˣ) (u t : ℕ) : ℕ :=
  ((Ioc u t).filter (fun p : ℕ ↦ (p:ZMod n)=a ∧ p.Prime)).card

private noncomputable def thetaTerm (n : ℕ) (a : (ZMod n)ˣ) (k : ℕ) : ℝ :=
  if (k:ZMod n)=a ∧ k.Prime then Real.log k else 0

private lemma theta_eq {n u t : ℕ} (a : (ZMod n)ˣ) :
    APthetaIoc n a u t = ∑ k ∈ Ioc u t, thetaTerm n a k := by
  classical
  simp only [APthetaIoc, sum_filter, thetaTerm]; apply sum_congr rfl; intro k _; split_ifs <;> tauto

private lemma pi_eq {n u t : ℕ} (a : (ZMod n)ˣ) :
    (piIoc n a u t:ℝ) = ∑ k ∈ Ioc u t, liWeight k * thetaTerm n a k := by
  classical
  simp only [piIoc, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, thetaTerm]
  apply sum_congr rfl; intro k _
  split_ifs with h
  · have hh : 2 ≤ (k:ℝ) := by exact_mod_cast h.2.two_le
    unfold liWeight; rw [max_eq_left hh,one_div, inv_mul_cancel₀ (Real.log_pos (by linarith)).ne']
  · rw [mul_zero]

/-- Abel's inequality on an arbitrary natural interval, assuming only prefix bounds
measured from its own left endpoint. -/
theorem weighted_Ioc_bound (f g : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ k, 0 ≤ f k)
    {u t : ℕ} {M : ℝ} (hut : u ≤ t)
    (hM : ∀ j ∈ Icc u t, |∑ k ∈ Ioc u j, g k| ≤ M) :
    |∑ k ∈ Ioc u t, f k * g k| ≤ f u * M := by
  let G j := ∑ k ∈ Ioc u j, g k
  let Z j := ∑ k ∈ Ioc u j, f k*g k
  have aux (j:ℕ) (huj:u≤j) : j≤t → |Z j - f j*G j| ≤ (f u - f j)*M := by
    induction j, huj using Nat.le_induction with
    | base => intro _; simp [Z,G]
    | succ i h iH =>
      intro ht
      have hle : i≤t := by omega
      have es : Z (i+1) - f (i+1)*G (i+1) = (Z i - f i*G i) + (f i-f (i+1))*G i := by
        simp only [Z,G,sum_Ioc_succ_top h]; ring
      rw [es]
      have iG := hM i (mem_Icc.mpr ⟨h,hle⟩)
      have hsub : 0 ≤ f i - f (i+1) := sub_nonneg.mpr (hf (Nat.le_succ i))
      calc
        _ ≤ |Z i - f i*G i| + |(f i-f (i+1))*G i| := abs_add_le ..
        _ ≤ (f u-f i)*M + (f i-f (i+1))*M := by
          rw [abs_mul, abs_of_nonneg hsub]; exact add_le_add (iH hle) (mul_le_mul_of_nonneg_left iG hsub)
        _ = _ := by ring
  change |Z t| ≤ _
  calc
    |Z t| = |(Z t-f t*G t)+f t*G t| := by rw [sub_add_cancel]
    _ ≤ |Z t - f t*G t| + |f t * G t| := abs_add_le ..
    _ ≤ (f u-f t)*M + f t*M := by rw [abs_mul,abs_of_nonneg (hf0 _)]; exact add_le_add (aux t hut le_rfl)
                                              (mul_le_mul_of_nonneg_left (hM t (mem_Icc.mpr ⟨hut,le_rfl⟩)) (hf0 t))
    _ = _ := by ring

private theorem count_bound {n u t : ℕ} (a : (ZMod n)ˣ) (hut : u ≤ t) {M:ℝ}
    (hM : ∀ j∈Icc u t, |APthetaIoc n a u j - ((j:ℝ)-u)/n.totient| ≤ M) :
    |(piIoc n a u t:ℝ) - liIoc u t / n.totient| ≤ liWeight u * M := by
  let g k := thetaTerm n a k - 1 / (n.totient:ℝ)
  have hh (j:ℕ) (h:u≤j) : ∑ k ∈ Ioc u j, g k = APthetaIoc n a u j - ((j:ℝ)-u)/n.totient := by
    simp only [g,sum_sub_distrib,←theta_eq,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.cast_sub h,mul_one_div]
  rw [pi_eq,liIoc,sum_div,←sum_sub_distrib]
  convert weighted_Ioc_bound liWeight g liWeight_antitone (fun k ↦ (liWeight_pos k).le) hut
    (fun j hj ↦ (hh j (mem_Icc.mp hj).1) ▸ hM j hj) using 2
  apply sum_congr rfl; intros; dsimp [g]; ring

/-- Correctly handle modulus-dependent interval endpoints and maxima with no
cardinality loss from replacing an interval sum by its partial summations. -/
theorem eventual_piIoc (hsw : SmallPrefixes) (A B J : ℕ) {α : ℝ} (hα : α < 1/13) :
    ∀ᶠ X : ℕ in atTop, ∀ v D : ℕ, 0 < v → (v:ℝ) ≤ Real.log X^B →
      0 < D → (D:ℝ) ≤ (X:ℝ)^α → ∀ a : (d:ℕ) → (ZMod (v*d))ˣ,
      ∀ lo hi : ℕ → ℕ, (∀ d, lo d ≤ hi d) → (∀ d, (hi d:ℝ) ≤ (X:ℝ) * Real.log X^J) →
        (∑ d ∈ Icc 1 D, |(piIoc (v*d) (a d) (lo d) (hi d):ℝ) -
          liIoc (lo d) (hi d)/(v*d).totient|) ≤ (X:ℝ) / Real.log X^A := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2:ℝ)
  filter_upwards [hlog,BVPhysical30.eventual_thetaIoc hsw (A+1) B J hα] with X hlog hX v D hv hvb hD hDα a lo hi hlt hhi
  let E d j := |APthetaIoc (v*d) (a d) (lo d) j - ((j:ℝ)-lo d)/(v*d).totient|
  have hex (d:ℕ) := exists_max_image (Icc (lo d) (hi d)) (E d) (nonempty_Icc.mpr (hlt d))
  choose e he hm using hex
  have hmass := hX v D hv hvb hD hDα a lo e (fun d ↦ (mem_Icc.mp (he d)).1)
    (fun d ↦ ((Nat.cast_le (α:=ℝ)).mpr (mem_Icc.mp (he d)).2).trans (hhi d))
  have hl : 0 < Real.log X := by simpa using lt_of_lt_of_le (by norm_num : (0:ℝ)<2) hlog
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (2:ℝ)*E d (e d) := by
      apply sum_le_sum; intro d _; refine (count_bound (a d) (hlt d) (hm d)).trans ?_
      exact mul_le_mul_of_nonneg_right (liWeight_le_two _) (abs_nonneg _)
    _ ≤ 2 * ((X:ℝ)/ Real.log X^(A+1)) := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hmass (by norm_num)
    _ ≤ Real.log X * ((X:ℝ)/ Real.log X^(A+1)) := by
      apply mul_le_mul_of_nonneg_right hlog; positivity
    _ = _ := by rw [pow_succ]; field_simp

end BVPrimeIoc30
