import FormalConjecturesUtil

/-! # Accumulation of local relative errors in a rolling digit window

These lemmas do not assume identical slot radices, masses, error rates, or a
nested sequence of windows. The one-mark estimate is useful for counting
representations involving any of the sparse high-multiplicity local types.
-/

open scoped BigOperators Topology
open Filter Finset Real

namespace Erdos66.WindowProduct

variable {ι : Type*}

/-- Multiplicative local approximations stay accurate whenever the *sum*
of their local relative errors is small. No division by the ideal masses is needed. -/
theorem prod_error (I : Finset ι) (x y δ : ι → ℝ) (hy : ∀ i∈I, 0≤y i)
    (hδ : ∀ i∈I, 0≤δ i) (he : ∀ i∈I, |x i-y i| ≤ δ i*y i) :
    |(∏ i∈I, x i) - ∏ i∈I, y i| ≤ (exp (∑ i∈I, δ i)-1)*(∏ i∈I, y i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have H := ih (fun j hj ↦ hy j (mem_insert_of_mem hj))
      (fun j hj ↦ hδ j (mem_insert_of_mem hj)) (fun j hj ↦ he j (mem_insert_of_mem hj))
    have h₁ := hy i (mem_insert_self _ _)
    have h₂ := hδ i (mem_insert_self _ _)
    have h₃ := he i (mem_insert_self _ _)
    have hP : 0 ≤ ∏ j∈I, y j := prod_nonneg fun j hj ↦ hy j (mem_insert_of_mem hj)
    have hX : |∏ j∈I, x j| ≤ exp (∑ j∈I, δ j)*(∏ j∈I, y j) := by
      have hX' := abs_add_le ((∏ j∈I, x j) - ∏ j∈I, y j) (∏ j∈I, y j)
      rw [sub_add_cancel, abs_of_nonneg hP] at hX'
      linarith
    simp only [prod_insert hi, sum_insert hi, exp_add]
    calc _ = |(x i-y i)*(∏ j∈I, x j) + y i*((∏ j∈I, x j) - ∏ j∈I, y j)| := by ring_nf
      _ ≤ |x i-y i| * |∏ j∈I, x j| + y i*|(∏ j∈I, x j) - ∏ j∈I, y j| := by
        simpa [abs_mul, abs_of_nonneg h₁] using abs_add_le ((x i-y i)*(∏ j∈I, x j))
          (y i*((∏ j∈I, x j) - ∏ j∈I, y j))
      _ ≤ δ i*y i*(exp (∑ j∈I, δ j)*(∏ j∈I, y j)) + y i*((exp (∑ j∈I, δ j)-1)*(∏ j∈I, y j)) := by
        gcongr
      _ = (((1+δ i)*exp (∑ j∈I, δ j)-1))*(y i*(∏ j∈I, y j)) := by ring
      _ ≤ _ := by grw [add_comm 1 _, add_one_le_exp]

/-- A convenient common-rate bound, with window length replaced by an upper bound. -/
theorem prod_error_const (I : Finset ι) (x y : ι → ℝ) {δ : ℝ} {D : ℕ}
    (hd : #I ≤ D) (hδ : 0 ≤ δ) (hy : ∀ i∈I, 0≤y i)
    (he : ∀ i∈I, |x i-y i| ≤ δ*y i) :
    |(∏ i∈I, x i) - ∏ i∈I, y i| ≤ (exp ((D : ℝ)*δ)-1)*(∏ i∈I, y i) := by
  refine (prod_error I x y (fun _ ↦ δ) hy (by simp [hδ]) he).trans ?_
  rw [sum_const, nsmul_eq_mul]
  gcongr
  exact prod_nonneg hy

/-- Sum over a union bound, where slot `i` is marked and all other slots use
their usual upper bound. -/
theorem marked_error [DecidableEq ι] (I : Finset ι) (x y z β δ : ι → ℝ)
    (hx : ∀ i∈I, 0≤x i) (hy : ∀ i∈I, 0≤y i)
    (hβ : ∀ i∈I, 0≤β i) (hδ : ∀ i∈I, 0≤δ i)
    (hxle : ∀ i∈I, x i ≤ (1+δ i)*y i) (hzle : ∀ i∈I, z i ≤ β i*y i) :
    (∑ i∈I, z i*∏ j∈I.erase i, x j) ≤
      (∑ i∈I, β i) * exp (∑ i∈I, δ i) * ∏ i∈I, y i := by
  rw [mul_assoc, sum_mul]
  apply sum_le_sum
  intro i hi
  have he (j) (hj:j∈I.erase i) := Finset.mem_of_mem_erase hj
  have hp : (∏ j∈I.erase i, x j) ≤ (∏ j∈I.erase i, exp (δ j)*y j) := prod_le_prod (fun j hj ↦ hx j (he j hj))
      fun j hj ↦ (hxle j (he j hj)).trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (δ j)]) (hy j (he j hj)))
  have hsum : ∑ j∈I.erase i, δ j ≤ ∑ j∈I, δ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun j hj _ ↦ hδ j hj)
  calc z i*∏ j∈I.erase i, x j ≤ β i*y i * (∏ j∈I.erase i, exp (δ j)*y j) :=
        mul_le_mul (hzle _ hi) hp (prod_nonneg fun j hj ↦ hx j (he j hj)) (mul_nonneg (hβ _ hi) (hy _ hi))
    _ = β i*(exp (∑ j∈I.erase i, δ j) * ∏ j∈I, y j) := by
        rw [prod_mul_distrib, ←Real.exp_sum, ← Finset.mul_prod_erase I y hi]; ring
    _ ≤ _ := by gcongr; exacts [hβ _ hi, prod_nonneg hy]

/-- User-facing scalar sufficient condition for the Chernoff correction of rare
edge types. Deliberately allow arbitrary rerouting of the digit window.
-/
noncomputable def rareDemand (r D : ℕ) : ℝ := ((r:ℝ)+1)^2 * ((D:ℝ)+1) * exp (((r:ℝ)+1)*(2:ℝ)^D)

theorem tilted_rare_le {r D : ℕ} {k t : ℝ} (h : rareDemand r D ≤ k) (ht : t ≤ (r:ℝ)+1) :
    exp (t*(2:ℝ)^D) * D / k ≤ (((r:ℝ)+1)^2)⁻¹ := by
  have h₀ : 0 < rareDemand r D := by unfold rareDemand; positivity
  have h₁ : 0 < k := h₀.trans_le h
  rw [div_le_iff₀ h₁]
  calc exp (t*(2:ℝ)^D)*(D:ℝ) ≤ exp (((r:ℝ)+1)*(2:ℝ)^D) * ((D:ℝ)+1) := by gcongr; linarith
    _ = (((r:ℝ)+1)^2)⁻¹ * rareDemand r D := by unfold rareDemand; field_simp
    _ ≤ _ := by gcongr

/-- An abstract convergence statement for any non-uniform window schedule whose
minimum palette size eventually exceeds `rareDemand`. -/
theorem tendsto_tilted_rare {r D : ℕ→ℕ} {k : ℕ→ℝ} (hr : Tendsto r atTop atTop)
    (hk : ∀ᶠ n in atTop, rareDemand (r n) (D n) ≤ k n) (t : ℝ) :
    Tendsto (fun n ↦ exp (t*(2:ℝ)^(D n)) * D n / k n) atTop (𝓝 0) := by
  have hR : Tendsto (fun n ↦ (r n:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hr).atTop_add (tendsto_const_nhds (x := (1:ℝ)))
  have hi : Tendsto (fun n ↦ (((r n:ℝ)+1)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2≠0)).comp hR)
  refine squeeze_zero' ?_ ?_ hi
  · filter_upwards [hk] with n hn
    have hp : 0 < rareDemand (r n) (D n) := by unfold rareDemand; positivity
    positivity [hp.trans_le hn]
  · filter_upwards [hk, hR.eventually_ge_atTop t] with n hn ht
    exact tilted_rare_le hn ht

/-- Ignore all the one-sided or passive slots when accumulating relative errors. -/
theorem prod_unit_window {I J : Finset ι} (hIJ : I⊆J) {f : ι→ℝ} {δ : ℝ} {D : ℕ}
    (hd : #I≤D) (hδ : 0≤δ) (he : ∀ i∈I, |f i-1| ≤ δ)
    (hoff : ∀ i∈J, i∉I → f i=1) :
    |(∏ i∈J, f i) - 1| ≤ exp ((D:ℝ)*δ)-1 := by
  rw [← Finset.prod_subset hIJ hoff]
  simpa using prod_error_const I f (fun _ ↦ 1) hd hδ (by simp) (by simpa using he)

/-- Lower and upper product row bounds for the full unweighted normalized row. -/
theorem row_approx {I J : Finset ι} (hIJ : I⊆J) {lo hi : ι→ℝ} {δ row : ℝ} {D : ℕ}
    (hd : #I≤D) (hδ : 0≤δ) (hel : ∀ i∈I, |lo i-1|≤δ) (heh : ∀ i∈I, |hi i-1|≤δ)
    (hofl : ∀ i∈J, i∉I→lo i=1) (hofh : ∀ i∈J, i∉I→hi i=1)
    (hl : (∏ i∈J, lo i) ≤ row) (hh : row ≤ ∏ i∈J, hi i) :
    |row-1| ≤ exp ((D:ℝ)*δ)-1 := by
  have A := abs_le.mp (prod_unit_window hIJ hd hδ hel hofl)
  have B := abs_le.mp (prod_unit_window hIJ hd hδ heh hofh)
  apply abs_le.mpr
  constructor <;> linarith

/-- Marked row bound after collapsing all passive digits. -/
theorem row_marked {I J : Finset ι} (hIJ : I⊆J) {hi β : ι→ℝ} {δ b mark : ℝ} {D : ℕ}
    (hd : #I≤D) (hδ : 0≤δ) (hb : 0≤b) (he : ∀ i∈I, |hi i-1|≤δ)
    (hof : ∀ i∈J, i∉I→hi i=1) (hβ : ∀ i∈I, β i≤b) (hβ0 : ∀ i∈J, i∉I→β i=0)
    (hp : 0 ≤ ∏ i∈J, hi i) (hm : mark ≤ (∑ i∈J, β i)*∏ i∈J, hi i) :
    mark ≤ (D:ℝ)*b*exp ((D:ℝ)*δ) := by
  have hp' := (abs_le.mp (prod_unit_window hIJ hd hδ he hof)).2
  apply hm.trans
  apply mul_le_mul _ (by linarith : (∏ i∈J, hi i) ≤ exp ((D:ℝ)*δ)) hp (by positivity)
  rw [← sum_subset hIJ hβ0]
  calc (∑ i∈I,β i) ≤ ∑ _∈I,b := sum_le_sum hβ
    _ = (#I:ℝ)*b := by simp
    _ ≤ _ := by gcongr

/-- A universal upper bound for the number of moving slots at tier `r`. -/
def maxWidth (r : ℕ) : ℕ := 4*(r+3)^2

theorem mono_maxWidth : Monotone maxWidth := by intro a b hab; unfold maxWidth; gcongr

theorem mono_rareDemand {r t D E : ℕ} (h : r ≤ t) (h' : D ≤ E) :
    rareDemand r D ≤ rareDemand t E := by
  unfold rareDemand
  gcongr; norm_num

/-- Local relative tolerance chosen at tier `l`: even tier `l+1` may still cover this slot. -/
noncomputable def eta (l : ℕ) : ℝ := (((l:ℝ)+2)*((maxWidth (l+1):ℝ)+1))⁻¹

/-- Local marked fraction chosen at tier `l`, with slack for any fixed Chernoff tilt. -/
noncomputable def gamma (l : ℕ) : ℝ := (rareDemand (l+1) (maxWidth (l+1)))⁻¹

theorem eta_pos (l : ℕ) : 0<eta l := by unfold eta; positivity

theorem gamma_pos (l : ℕ) : 0<gamma l := by unfold gamma rareDemand; positivity

theorem eta_window_le {l r D : ℕ} (hr : r≤l+1) (hd : D≤ maxWidth r) :
    (D:ℝ)*eta l ≤ ((r:ℝ)+1)⁻¹ := by
  have hR : (r:ℝ)+1 ≤ (l:ℝ)+2 := by exact_mod_cast (show r+1≤l+2 from by omega)
  have hD : (D:ℝ) ≤ (maxWidth (l+1):ℝ) := by exact_mod_cast hd.trans (mono_maxWidth hr)
  unfold eta
  rw [←div_eq_mul_inv, div_le_iff₀ (by positivity)]
  calc (D:ℝ) ≤ ((r:ℝ)+1)⁻¹ * (((r:ℝ)+1)*((maxWidth (l+1):ℝ)+1)) := by
         field_simp
         nlinarith
       _ ≤ _ := by gcongr

theorem gamma_window_le {l r D : ℕ} (hr : r≤l+1) (hd : D≤ maxWidth r) {t : ℝ}
    (ht : t≤(r:ℝ)+1) :
    exp (t*(2:ℝ)^D) * D * gamma l ≤ (((r:ℝ)+1)^2)⁻¹ := by
  simpa only [gamma, div_eq_mul_inv] using tilted_rare_le
    (mono_rareDemand hr (hd.trans (mono_maxWidth hr))) ht

/-- `eta` and `gamma` decrease with the tier. -/
theorem anti_eta : Antitone eta := by
  intro a b hab
  unfold eta
  gcongr
  exact mono_maxWidth (by omega)

theorem anti_gamma : Antitone gamma := by
  intro a b hab
  unfold gamma
  have hp : 0<rareDemand (a+1) (maxWidth (a+1)) := by unfold rareDemand; positivity
  exact inv_anti₀ hp (mono_rareDemand (by omega) (mono_maxWidth (by omega)))

end Erdos66.WindowProduct
