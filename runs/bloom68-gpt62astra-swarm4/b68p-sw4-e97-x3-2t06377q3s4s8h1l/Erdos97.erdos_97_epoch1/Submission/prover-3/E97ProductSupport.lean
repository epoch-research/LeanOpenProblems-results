import Submission.E97ExpCalc
import Submission.E97Macro

/-! Second-order strict support of a finite product cloud. -/
namespace E97
noncomputable section
open Filter Topology
private theorem ecpos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem ecposC (n : ℕ) : (eps n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ecpos n).ne'
private theorem ecto : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- Normalized product in the scale of its own layer. -/
def prodZ {ι : Type*} (Y : ℝ) (f : ℕ → ι → ℂ) (S : Finset ι) (n : ℕ) : ℂ :=
  (∏ b ∈ S, f n b / pairU Y)⁻¹

private theorem product_limits {ι : Type*} (Y : ℝ) (f : ℕ → ι → ℂ) (t : ℕ → ι → ℝ) (x : ι → ℝ)
    (S : Finset ι) (ht : ∀ b, Tendsto (fun n => t n b) atTop (𝓝 (x b)))
    (hf : ∀ b, Exp (fun n => f n b / pairU Y) (fun n => pairG Y * (t n b : ℂ))
      (pairK Y * (x b : ℂ)^2)) :
    let T := ∑ b ∈ S, x b
    let Q := ∑ b ∈ S, x b ^ 2
    let W := fun n => (prodZ Y f S n - 1) / pairN Y
    Tendsto (prodZ Y f S) atTop (𝓝 1) ∧
    Tendsto (fun n => (W n).re / (eps n)^2) atTop (𝓝 (-(T^2+pairLam Y*Q)/2)) ∧
    Tendsto (fun n => (W n).im / eps n) atTop (𝓝 (-T)) := by
  dsimp only
  let g := pairG Y
  let k := pairK Y
  let N := pairN Y
  have hN : N ≠ 0 := pairN_ne_zero Y
  let T : ℝ := ∑ b ∈ S, x b
  let Q : ℝ := ∑ b ∈ S, x b ^ 2
  let tn : ℕ → ℝ := fun n => ∑ b ∈ S, t n b
  have htn : Tendsto tn atTop (𝓝 T) := tendsto_finsetSum S (fun b _ => ht b)
  have htC : Tendsto (fun n => (tn n : ℂ)) atTop (𝓝 (T:ℂ)) := (Complex.continuous_ofReal.tendsto _).comp htn
  have hg : ∀ b, Tendsto (fun n => g * (t n b : ℂ)) atTop (𝓝 (g * (x b : ℂ))) :=
    fun b => tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (ht b))
  have hA : Tendsto (fun n => g * (tn n : ℂ)) atTop (𝓝 (g * (T:ℂ))) := tendsto_const_nhds.mul htC
  have hex := Exp.prod S (fun b _ => hf b) (fun b _ => hg b)
  have hex' : Exp (fun n => ∏ b ∈ S, f n b / pairU Y) (fun n => g * (tn n : ℂ))
      (k * (Q:ℂ) + ((g * (T:ℂ))^2 - g^2 * (Q:ℂ))/2) := by
    simpa only [Q,T,tn,g,k,Complex.ofReal_sum, Complex.ofReal_pow, mul_pow, ← Finset.mul_sum] using hex
  let B : ℂ := g^2*((T:ℂ)^2+(Q:ℂ))/2-k*(Q:ℂ)
  have hi : Exp (prodZ Y f S) (fun n => -(g * (tn n :ℂ))) B := by
    convert hex'.inv hA using 1
    · rfl
    · dsimp [B]; ring
  have hB : (B/N).re = -(T^2+pairLam Y*Q)/2 := by
    have he : B/N = -N*((T:ℂ)^2+(Q:ℂ))/2+(1-(pairLam Y:ℂ))*(Q:ℂ)/2 := by
      change ((Complex.I*N)^2 * ((T:ℂ)^2+(Q:ℂ))/2 - (-(1-(pairLam Y:ℂ))*N/2)*(Q:ℂ))/N = _
      rw [mul_pow, Complex.I_sq]; field_simp [hN]; ring
    rw [he, ← Complex.ofReal_pow]; simp [N,pairN,Complex.mul_re, -Complex.ofReal_div,-Complex.ofReal_add,-Complex.ofReal_pow]; ring
  have hL : Tendsto (fun n => ((prodZ Y f S n - 1 - (eps n : ℂ)*(-(g*(tn n:ℂ))))/(eps n:ℂ)^2)/N)
    atTop (𝓝 (B/N)) := hi.div_const N
  have hLR := (Complex.continuous_re.tendsto _).comp hL
  have hL' : Tendsto (fun n => (prodZ Y f S n-1)/(eps n:ℂ)/N) atTop (𝓝 ((-(g*(T:ℂ)))/N)) := (hi.slope hA.neg).div_const N
  have hLI := (Complex.continuous_im.tendsto _).comp hL'
  refine ⟨hi.tendsto hA.neg, ?_, ?_⟩
  · rw [← hB]; apply hLR.congr'; filter_upwards with n
    dsimp only [Function.comp_apply]; change _ = ((prodZ Y f S n - 1)/N).re / _
    have he : ((prodZ Y f S n - 1 - (eps n : ℂ)*(-(g*(tn n:ℂ))))/(eps n:ℂ)^2)/N =
        ((prodZ Y f S n-1)/N)/(eps n:ℂ)^2 + Complex.I*(tn n:ℂ)/(eps n:ℂ) := by
      dsimp only [g,pairG]; field_simp [ecposC n,hN]; ring
    rw [he]; rw [← Complex.ofReal_pow]; simp [-Complex.ofReal_pow]
  · have he : (-(g*(T:ℂ)))/N = -Complex.I*(T:ℂ) := by
      dsimp only [g,pairG]; field_simp [hN]; ring
    rw [he] at hLI
    convert hLI using 1
    · funext n; dsimp only [Function.comp_apply]; rw [div_right_comm]; simp [N]
    · simp [T]

/-- An actual product site (a common similarity factor is immaterial). -/
def cloudSite {ι : Type*} (f : ℕ → ι → ℂ) (S : Finset ι) (n : ℕ) : ℂ := (∏ b ∈ S, f n b)⁻¹

/-- Normalization at the base limit point of a given packet. -/
def cloudBase {ι : Type*} (Y : ℝ) (S : Finset ι) : ℂ := ((pairU Y)^S.card)⁻¹

/-- Evaluates the supporting functional, centered and scaled at the packet of `src`. -/
def cloudHeight {ι : Type*} (Y m : ℝ) (src dst : Finset ι) (f : ℕ → ι → ℂ) (n : ℕ) : ℝ :=
  let W := (cloudSite f dst n / cloudBase Y src - 1) / pairN Y
  W.re - eps n * m/2 * W.im

private theorem product_ratio {ι : Type*} (Y : ℝ) (f : ℕ → ι → ℂ) (S : Finset ι) (n : ℕ) :
    cloudSite f S n / cloudBase Y S = prodZ Y f S n := by
  unfold prodZ cloudSite cloudBase
  rw [Finset.prod_div_distrib]; simp [div_eq_mul_inv, mul_comm]

private theorem cloud_actual {ι : Type*} (Y : ℝ) (f : ℕ → ι → ℂ) (S : Finset ι) (n : ℕ) :
    cloudSite f S n = prodZ Y f S n * cloudBase Y S := by
  rw [←product_ratio, div_mul_cancel₀]; simp [cloudBase, pairU_ne_zero]

/-- Uniform strict support of the product sites from limiting, same-packet strict inequalities. -/
theorem product_support {ι E : Type*} [Finite E] (Y : ℝ) (hY : 1 < Y) (f : ℕ → ι → ℂ)
    (t : ℕ → ι → ℝ) (x : ι → ℝ) (sel : E → Finset ι) (lev : E → Fin 3) (count : ℕ)
    (hsize : ∀ i, (sel i).card = count + (lev i).val) (m : E → ℝ)
    (ht : ∀ b, Tendsto (fun n => t n b) atTop (𝓝 (x b)))
    (hf : ∀ b, Exp (fun n => f n b / pairU Y) (fun n => pairG Y * (t n b : ℂ))
      (pairK Y * (x b : ℂ)^2))
    (hl : ∀ i j, lev i = lev j → i ≠ j →
      m i * ((∑ b ∈ sel j, x b) - ∑ b ∈ sel i, x b) <
      (∑ b ∈ sel j, x b)^2 + pairLam Y*(∑ b ∈ sel j, x b^2) -
        ((∑ b ∈ sel i, x b)^2 + pairLam Y*∑ b ∈ sel i, x b^2)) :
    ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      cloudHeight Y (m i) (sel i) (sel j) f n < cloudHeight Y (m i) (sel i) (sel i) f n := by
  classical
  let T := fun i => ∑ b ∈ sel i, x b
  let Q := fun i => ∑ b ∈ sel i, x b^2
  have H := fun i => product_limits Y f t x (sel i) ht hf
  have hBh (i : E) : cloudBase Y (sel i) ≠ 0 := by simp [cloudBase,pairU_ne_zero]
  have hZ (i : E) : Tendsto (cloudSite f (sel i)) atTop (𝓝 (cloudBase Y (sel i))) := by
    have hi := (H i).1.mul_const (cloudBase Y (sel i)); rw [one_mul] at hi
    exact hi.congr' (Eventually.of_forall fun n => (cloud_actual Y f _ n).symm)
  apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro j
  by_cases hij : i = j
  · subst j; simp
  by_cases hlev : lev i = lev j
  · have hscale (j : E) (hc : lev i = lev j) :
        Tendsto (fun n => 2 * cloudHeight Y (m i) (sel i) (sel j) f n / eps n ^ 2)
          atTop (𝓝 (-(T j^2+pairLam Y*Q j) + m i*T j)) := by
      have hb : cloudBase Y (sel i) = cloudBase Y (sel j) := by simp [cloudBase, hsize, hc]
      have HH := ((H j).2.1.const_mul 2).sub ((H j).2.2.const_mul (m i))
      convert HH using 1
      · funext n; dsimp only [cloudHeight,Pi.sub_apply]; rw [hb,product_ratio]; field_simp [(ecpos n).ne']
      · dsimp only [T,Q]; congr 1; ring
    have Hlt := (hscale j hlev).eventually_lt (hscale i rfl) (by dsimp [T,Q]; linarith [hl i j hlev hij])
    filter_upwards [Hlt] with n hh _
    have := (div_lt_div_iff_of_pos_right (pow_pos (ecpos n) 2)).mp hh
    linarith
  · have hscale (j : E) : Tendsto (cloudHeight Y (m i) (sel i) (sel j) f) atTop
        (𝓝 (((cloudBase Y (sel j) / cloudBase Y (sel i)-1)/pairN Y).re)) := by
      have HW := (((hZ j).div_const (cloudBase Y (sel i))).sub_const 1).div_const (pairN Y)
      have R := (Complex.continuous_re.tendsto _).comp HW
      have I := (Complex.continuous_im.tendsto _).comp HW
      unfold cloudHeight
      simpa only [zero_mul,zero_div,sub_zero,Function.comp_apply] using
        R.sub ((((ecto.mul_const (m i)).div_const 2).mul I))
    have hrat : cloudBase Y (sel j) / cloudBase Y (sel i) =
        pairU Y ^ ((lev i).val - (lev j).val : ℤ) := by
      rw [zpow_sub₀ (pairU_ne_zero Y)]; simp only [cloudBase, hsize, pow_add, zpow_natCast,inv_div_inv]
      field_simp [pairU_ne_zero]
    have hdiff : ((lev i).val : ℤ) ≠ (lev j).val := by exact_mod_cast (Fin.val_ne_of_ne hlev)
    have hcases : ((lev i).val-(lev j).val : ℤ) = 1 ∨ ((lev i).val-(lev j).val : ℤ) = 2 ∨
        ((lev i).val-(lev j).val : ℤ) = -1 ∨ ((lev i).val-(lev j).val : ℤ) = -2 := by
      have hi := (lev i).isLt; have hj := (lev j).isLt; omega
    have hcross := (hscale j).eventually_lt (hscale i) (by
      rw [hrat, div_self (hBh i), sub_self, zero_div,Complex.zero_re]; exact macro_neg Y hY _ hcases)
    filter_upwards [hcross] with _ hh _; exact hh
end
end E97
