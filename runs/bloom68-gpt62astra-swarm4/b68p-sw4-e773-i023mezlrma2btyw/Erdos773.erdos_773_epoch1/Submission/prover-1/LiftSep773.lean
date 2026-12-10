import Submission.LiftBase773

/-!
# Dual approximation in normalized finite means

We separate from the Minkowski sum of a dilate of the atom ball and a normalized
`L1` ball. For the normalized pairing `ip`, a coordinate point mass has height
`Fintype.card ι`; in particular the dual support of the error ball of radius `δ`
is exactly `δ * ‖y‖`, without a dimension factor.
-/

namespace Erdos773.Native
noncomputable section
open Finset
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private lemma isCompact_L1Ball (δ : ℝ) : IsCompact {x : ι → ℝ | L1 x ≤ δ} := by
  have hcont : Continuous (L1 (ι := ι)) := by
    unfold L1 av
    fun_prop
  refine (isCompact_closedBall (0 : ι → ℝ) (δ * Fintype.card ι)).of_isClosed_subset
    (isClosed_le hcont continuous_const) ?_
  intro x hx
  have hn : (0 : ℝ) < Fintype.card ι := by positivity
  have hsum : ∑ j, |x j| ≤ δ * Fintype.card ι := (div_le_iff₀ hn).mp hx
  refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonempty x).2 fun i => ?_)
  exact (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)).trans hsum

private lemma convex_L1Ball (δ : ℝ) : Convex ℝ {x : ι → ℝ | L1 x ≤ δ} := by
  intro x hx z hz a b ha hb hab
  change L1 x ≤ δ at hx
  change L1 z ≤ δ at hz
  calc
    L1 (a • x + b • z) ≤ av (fun i => a * |x i| + b * |z i|) := av_mono fun i => by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
        abs_of_nonneg hb] using (abs_add_le (a * x i) (b * z i))
    _ = a * L1 x + b * L1 z := by rw [av_add, av_smul, av_smul]; rfl
    _ ≤ a * δ + b * δ :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- The coefficients of a functional in the coordinate basis, with the factor for `av`. -/
private lemma exists_ip_of_dual (f : StrongDual ℝ (ι → ℝ)) :
    ∃ y : ι → ℝ, ∀ x, f x = ip y x := by
  classical
  let u (i : ι) : ι → ℝ := Pi.single i 1
  let v (i : ι) : ℝ := f (u i)
  refine ⟨(Fintype.card ι : ℝ) • v, fun x => ?_⟩
  have hsum : ∑ i, x i • u i = x := by
    simp only [u, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  calc
    f x = f (∑ i, x i • u i) := congrArg f hsum.symm
    _ = ∑ i, x i * v i := by simp [v]
    _ = ip ((Fintype.card ι : ℝ) • v) x := by
      rw [ip_smul_left, ip_comm v x, ip, av, mul_div_cancel₀ _ (by positivity)]

/-- A signed point mass at a largest coordinate attains the support of the error ball. -/
private lemma exists_norming_error (y : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ e : ι → ℝ, L1 e ≤ δ ∧ ip y e = δ * ‖y‖ := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j => |y j|) univ_nonempty
  have hmax : ‖y‖ = |y i| :=
    le_antisymm ((pi_norm_le_iff_of_nonempty y).2 fun j => hi j (mem_univ j))
      (norm_le_pi_norm y i)
  let v (c : ℝ) : ι → ℝ := Pi.single i ((Fintype.card ι : ℝ) * c)
  have hL (c : ℝ) : L1 (v c) = |c| := by
    simp [v, L1, av, Pi.single_apply, apply_ite abs, abs_mul,
      mul_div_cancel_left₀, Fintype.card_ne_zero]
  have hip (c : ℝ) : ip y (v c) = c * y i := by
    simp [v, ip, av, Pi.single_apply, mul_ite]
    field_simp
  rw [hmax]
  by_cases h : 0 ≤ y i
  · exact ⟨v δ, by rw [hL, abs_of_nonneg hδ], by rw [hip, abs_of_nonneg h]⟩
  · refine ⟨v (-δ), by rw [hL, abs_neg, abs_of_nonneg hδ], ?_⟩
    rw [hip, abs_of_neg (lt_of_not_ge h)]
    ring

/-- If every unit-box test with `H`-bias at most `t` pairs with `g` by at most `δ`,
then `g` is within normalized `L1` distance `δ` of the atom ball of mass `1 / t`.
No coordinate bound on the compact convex symmetric dictionary ball `H` is needed. -/
theorem exists_atMass_L1_sub_le
    {H : Set (ι → ℝ)} {g : ι → ℝ} {t δ : ℝ}
    (hHne : H.Nonempty) (hHc : IsCompact H) (hHv : Convex ℝ H)
    (hHsymm : ∀ h ∈ H, -h ∈ H) (hg : L1 g ≤ 1) (ht : 0 < t) (hδ : 0 ≤ δ)
    (htest : ∀ y, Box y 1 → BiasLe H y t → |ip y g| ≤ δ) :
    ∃ p, AtMass H (1 / t) p ∧ L1 (g - p) ≤ δ := by
  classical
  let E : Set (ι → ℝ) := {e | L1 e ≤ δ}
  let K : Set (ι → ℝ) := (1 / t) • H + E
  have hmem : g ∈ K := by
    by_contra hout
    have hKc : IsCompact K := (hHc.smul (1 / t)).add (isCompact_L1Ball δ)
    have hKv : Convex ℝ K := (hHv.smul (1 / t)).add (convex_L1Ball δ)
    obtain ⟨f, r, hfr, hrg⟩ := geometric_hahn_banach_closed_point hKv hKc.isClosed hout
    have hsep (x : ι → ℝ) (hx : x ∈ K) : f x < f g := (hfr x hx).trans hrg
    obtain ⟨y, hy⟩ := exists_ip_of_dual f
    have h0H : (0 : ι → ℝ) ∈ H := by
      obtain ⟨h, hh⟩ := hHne
      simpa only [midpoint_self_neg] using hHv.midpoint_mem hh (hHsymm h hh)
    have h0E : (0 : ι → ℝ) ∈ E := by simpa [E, L1, av] using hδ
    -- The error summand forces a strict gap beyond `δ` after normalizing the separator.
    obtain ⟨e, he, heval⟩ := exists_norming_error y δ hδ
    have heK : e ∈ K := by
      simpa only [zero_add] using
        Set.add_mem_add (Set.zero_mem_smul_set (a := 1 / t) h0H) (show e ∈ E from he)
    have hgap : δ * ‖y‖ < f g := by rw [← heval, ← hy]; exact hsep _ heK
    have hgy : f g ≤ ‖y‖ := calc
      f g = ip g y := (hy g).trans (ip_comm y g)
      _ ≤ |ip g y| := le_abs_self _
      _ ≤ ‖y‖ * L1 g := abs_ip_le (fun i => norm_le_pi_norm y i)
      _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hg (norm_nonneg y)
      _ = _ := mul_one _
    have hypos : 0 < ‖y‖ := ((mul_nonneg hδ (norm_nonneg y)).trans_lt hgap).trans_le hgy
    -- The atom summand, using both `h` and `-h`, forces low bias.
    have hatom (h : ι → ℝ) (hh : h ∈ H) : f h ≤ t * ‖y‖ := by
      have hp : (1 / t) • h ∈ K := by
        simpa only [add_zero] using Set.add_mem_add (Set.smul_mem_smul_set (a := 1 / t) hh) h0E
      have h' := (hsep _ hp).le.trans hgy
      rw [map_smul, smul_eq_mul, one_div_mul_eq_div] at h'
      exact ((div_le_iff₀ ht).mp h').trans_eq (mul_comm _ _)
    let z : ι → ℝ := (1 / ‖y‖) • y
    have hipz (x : ι → ℝ) : ip z x = f x / ‖y‖ := by
      change ip ((1 / ‖y‖) • y) x = _
      rw [ip_smul_left, one_div_mul_eq_div, hy x]
    have hbox : Box z 1 := by
      intro i
      change |(1 / ‖y‖) * y i| ≤ 1
      rw [one_div_mul_eq_div, abs_div, abs_of_pos hypos]
      exact (div_le_one hypos).2 (norm_le_pi_norm y i)
    have hbias : BiasLe H z t := by
      intro h hh
      rw [hipz, abs_div, abs_of_pos hypos]
      refine (div_le_iff₀ hypos).2 (abs_le.mpr ⟨?_, hatom h hh⟩)
      have hminus := hatom (-h) (hHsymm h hh)
      rw [map_neg] at hminus
      exact neg_le.mp hminus
    have htestz := htest z hbox hbias
    rw [hipz] at htestz
    exact (not_le_of_gt hgap) ((div_le_iff₀ hypos).mp ((le_abs_self _).trans htestz))
  obtain ⟨p, hp, e, he, hpe⟩ := Set.mem_add.mp hmem
  obtain ⟨h, hh, hph⟩ := Set.mem_smul_set.mp hp
  refine ⟨p, ⟨h, hh, hph.symm⟩, ?_⟩
  rw [← hpe, add_sub_cancel_left]
  exact he

end
end Erdos773.Native

#print axioms Erdos773.Native.exists_atMass_L1_sub_le
