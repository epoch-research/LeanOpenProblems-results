import FormalConjecturesUtil

/-! # Normalized second-order expansions on the common scale `1/(n+1)` -/

namespace E97

noncomputable section

open Filter
open scoped Topology

/-- The positive scale used for all generators at index `n`. -/
def eps (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

/-- The coefficient of order one is itself allowed to be a sequence. -/
def Exp (z a : ℕ → ℂ) (b : ℂ) : Prop :=
  Tendsto (fun n => (z n - 1 - (eps n : ℂ) * a n) / (eps n : ℂ)^2) atTop (𝓝 b)

private theorem epos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem ene (n : ℕ) : (eps n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr <| (epos n).ne'
private theorem eto : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [eps, Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h

private noncomputable def rem (z a : ℕ → ℂ) (n : ℕ) : ℂ := (z n-1-(eps n : ℂ)*a n)/(eps n : ℂ)^2
private theorem split (z a : ℕ → ℂ) (n : ℕ) : z n = 1+(eps n : ℂ)*a n+(eps n : ℂ)^2*(rem z a n) := by
  dsimp [rem]; field_simp [ene n]; ring

theorem Exp.tendsto {z a : ℕ → ℂ} {b A : ℂ} (h : Exp z a b) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto z atTop (𝓝 1) := by
  have h' : Tendsto (rem z a) atTop (𝓝 b) := h
  have hc : Tendsto (fun _ : ℕ => (1:ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have H := (hc.add (eto.mul ha)).add ((eto.pow 2).mul h')
  convert H using 1
  · funext n; exact split _ _ _
  · simp

theorem Exp.slope {z a : ℕ → ℂ} {b A : ℂ} (h : Exp z a b) (ha : Tendsto a atTop (𝓝 A)) :
    Tendsto (fun n => (z n - 1)/(eps n : ℂ)) atTop (𝓝 A) := by
  have h' : Tendsto (rem z a) atTop (𝓝 b) := h
  convert ha.add (eto.mul h') using 1
  · funext n; dsimp [rem]; field_simp [ene n]; ring
  · simp

theorem Exp.one : Exp (fun _ => 1) (fun _ => 0) 0 := by
  simp [Exp]

theorem Exp.mul {z w a c : ℕ → ℂ} {b d A C : ℂ} (hz : Exp z a b) (hw : Exp w c d)
    (ha : Tendsto a atTop (𝓝 A)) (hc : Tendsto c atTop (𝓝 C)) :
    Exp (fun n => z n * w n) (fun n => a n + c n) (b+d+A*C) := by
  have hz' : Tendsto (rem z a) atTop (𝓝 b) := hz
  have hw' : Tendsto (rem w c) atTop (𝓝 d) := hw
  have H := (hz'.add hw').add ((hz.slope ha).mul (hw.slope hc))
  unfold Exp; apply H.congr'
  filter_upwards with n
  dsimp [rem]; field_simp [ene n]; ring

theorem Exp.inv {z a : ℕ → ℂ} {b A : ℂ} (hz : Exp z a b) (ha : Tendsto a atTop (𝓝 A)) :
    Exp (fun n => (z n)⁻¹) (fun n => -a n) (A^2-b) := by
  have hz' : Tendsto (rem z a) atTop (𝓝 b) := hz
  have h0 : ∀ᶠ n in atTop, z n ≠ 0 := (hz.tendsto ha).eventually_ne one_ne_zero
  have H := (((hz.slope ha).pow 2).div (hz.tendsto ha) one_ne_zero).sub hz'
  simp only [div_one] at H
  unfold Exp; apply H.congr'
  filter_upwards [h0] with n hn
  dsimp [rem]; field_simp [ene n,hn]; ring

/-- Product of finitely many expansions, keeping the mixed quadratic terms in symmetric form. -/
theorem Exp.prod {ι : Type*} (s : Finset ι) {z a : ι → ℕ → ℂ} {b A : ι → ℂ}
    (h : ∀ i ∈ s, Exp (z i) (a i) (b i)) (hA : ∀ i ∈ s, Tendsto (a i) atTop (𝓝 (A i))) :
    Exp (fun n => ∏ i ∈ s, z i n) (fun n => ∑ i ∈ s, a i n)
      ((∑ i ∈ s, b i)+((∑ i ∈ s, A i)^2 - ∑ i ∈ s, (A i)^2)/2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Exp.one
  | @insert i s hi ih =>
    have H := (h i (Finset.mem_insert_self i s)).mul (ih (fun k hk => h _ (Finset.mem_insert_of_mem hk))
      (fun k hk => hA _ (Finset.mem_insert_of_mem hk))) (hA _ (Finset.mem_insert_self i s))
      (tendsto_finsetSum s (fun k hk => hA _ (Finset.mem_insert_of_mem hk)))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert H using 1; ring

end

end E97
