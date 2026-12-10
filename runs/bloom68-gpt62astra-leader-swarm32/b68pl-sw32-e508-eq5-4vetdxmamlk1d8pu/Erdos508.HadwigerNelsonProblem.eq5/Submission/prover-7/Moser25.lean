import Mathlib

/-! Every proper coloring of the complex plane uses at least four shades even measure-theoretically
in each open disk of radius two. No measurability of the coloring is required for the obstruction. -/
noncomputable section
namespace HN.Moser25
open MeasureTheory Set Filter

private def a : ℂ := ⟨Real.sqrt 3 / 2, 1/2⟩
private def b : ℂ := ⟨Real.sqrt 3 / 2, -(1/2)⟩
private def t : ℂ := ⟨Real.sqrt 3, 0⟩
private def k : ℂ := ⟨5/6, Real.sqrt 11 / 6⟩

private lemma norm_one_iff_sq (z : ℂ) : ‖z‖ = 1 ↔ z.re*z.re+z.im*z.im = 1 := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  constructor <;> intro h' <;> nlinarith [norm_nonneg z]

private lemma ha : ‖a‖ = 1 := by
  rw [norm_one_iff_sq]; dsimp [a]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma hb : ‖b‖ = 1 := by
  rw [norm_one_iff_sq]; dsimp [b]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private lemma hk : ‖k‖ = 1 := by
  rw [norm_one_iff_sq]; dsimp [k]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]

private lemma ht : ‖t‖ = Real.sqrt 3 := by
  change ‖((Real.sqrt 3 : ℝ) : ℂ)‖ = _
  simp

private lemma hab : ‖a-b‖ = 1 := by
  rw [norm_one_iff_sq]; simp [a,b]; norm_num

private lemma hsum : a+b=t := by
  apply Complex.ext <;> simp [a,b,t]

private lemma hkt : ‖t-k*t‖ = 1 := by
  rw [norm_one_iff_sq]; simp only [t,k,Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.mul_im,
    mul_zero,sub_zero,zero_add]
  have h3 := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
  have h11 := Real.sq_sqrt (by norm_num : 0 ≤ (11:ℝ))
  nlinarith [congrArg₂ (fun (u v : ℝ) => u*v) h3 h11]

private def pt : Fin 7 → ℂ := ![0, a, b, t, k*a, k*b, k*t]

private lemma bound (i : Fin 7) : ‖pt i‖ ≤ Real.sqrt 3 := by
  have H : (1 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  fin_cases i <;> simp [pt,ha,hb,ht,hk]

private lemma forced {ι : Type*} [DecidableEq ι] {C : Finset ι} (hs : C.card ≤ 3)
    (p q r s : ι) (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hv : s ∈ C)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) : p = q := by
  by_contra hpq
  have H : ({p,q,r,s} : Finset ι) ⊆ C := by simpa [Finset.insert_subset_iff] using And.intro hp ⟨hq,hr,hv⟩
  have := Finset.card_le_card H
  simp [hpq,hpr,hps,hqr,hqs,hrs] at this
  omega

/-- The combinatorial obstruction on the seven specified points. -/
private lemma witness {ι : Type*} [DecidableEq ι] (C : Finset ι) (f : ℂ → ι)
    (he : ∀ u v, ‖u-v‖=1 → f u ≠ f v) (hm : ∀ i, f (pt i) ∈ C) : 4 ≤ C.card := by
  by_contra! h
  have mem (i : Fin 7) := hm i
  have h₀ (z : ℂ) (hz : ‖z‖=1) : f 0 ≠ f z := he 0 z (by simpa using hz)
  have he' (u v : ℂ) (H : ‖u-v‖=1) : f (k*u) ≠ f (k*v) :=
    he _ _ (by rw [←mul_sub,norm_mul,hk,H,one_mul])
  have hta : ‖t-a‖=1 := by rw [←hsum,add_sub_cancel_left,hb]
  have htb : ‖t-b‖=1 := by rw [←hsum,add_sub_cancel_right,ha]
  have h₁ : f 0 = f t := forced (by omega) _ _ _ _ (mem 0) (mem 3) (mem 1) (mem 2)
    (h₀ a ha) (h₀ b hb) (he _ _ hta) (he _ _ htb) (he _ _ hab)
  have h₂ : f 0 = f (k*t) := forced (by omega) _ _ _ _ (mem 0) (mem 6) (mem 4) (mem 5)
    (h₀ (k*a) (by rw [norm_mul,hk,ha,one_mul])) (h₀ (k*b) (by rw [norm_mul,hk,hb,one_mul]))
    (he' _ _ hta) (he' _ _ htb) (he' _ _ hab)
  exact he _ _ hkt (h₁.symm.trans h₂)

/-- In every ball of radius two, at least four hues are needed, even after ignoring a null set. -/
theorem ae_disk_four {ι : Type*} [DecidableEq ι] (C : Finset ι) (p : ℂ) (c : ℂ → ι)
    (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball p 2), c z ∈ C) : 4 ≤ C.card := by
  let rad := 2 - Real.sqrt 3
  have pos : 0 < rad := by dsimp [rad]; nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  have H := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp hae
  have J : ∀ i : Fin 7, ∀ᵐ h : ℂ, p + pt i + h ∈ Metric.ball p 2 → c (p + pt i + h) ∈ C :=
    fun i => (measurePreserving_add_left volume (p + pt i)).quasiMeasurePreserving.tendsto_ae.eventually H
  obtain ⟨h,hh,h_all⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr pos) :
      volume (Metric.ball (0:ℂ) rad) ≠ 0) (ae_restrict_of_ae (ae_all_iff.mpr J))
  apply witness C (fun z => c (p+z+h))
  · intro u v huv; apply hc
    convert huv using 2; ring
  · intro i; apply h_all i
    rw [Metric.mem_ball, dist_eq_norm]; rw [Metric.mem_ball,dist_zero_right] at hh
    have Hn := norm_add_le (pt i) h
    have he : p + pt i + h - p = pt i + h := by abel
    rw [he]; dsimp [rad] at hh; linarith [bound i]

/-- No two distinct labels can both be essentially absent from a disk of radius two. -/
theorem not_omit_two (p : ℂ) (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y)
    {a b : Fin 5} (hab : a ≠ b)
    (h : ∀ᵐ z ∂volume.restrict (Metric.ball p 2), c z ≠ a ∧ c z ≠ b) : False := by
  have H := ae_disk_four ((Finset.univ : Finset (Fin 5)) \ {a,b}) p c hc (by
    filter_upwards [h] with z hz
    simp [hz.1,hz.2])
  simp [Finset.card_sdiff_of_subset (Finset.subset_univ _),hab] at H

end HN.Moser25
