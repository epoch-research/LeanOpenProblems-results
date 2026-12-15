import Mathlib

/-! # The second dispersion: recovering the two outer variables

Two distinct solutions of `d*y - e*x = f` determine `d` and `e`
provided that `f ≠ 0`. In particular the shifted product on the
second diagonal complement is nonzero. No coprimality assumption is
needed, and the lag need not be an integral multiple of `f`.
-/

namespace Erdos1057.Dispersion
open Finset

abbrev Pair := ℤ × ℤ
-- `(d,e), (f,a)` where `a` is the retained residue of a label modulo `f`.
abbrev Key := Pair × Pair

def incident (s : Key) (z : Pair) : Prop :=
  s.1.1 * z.2 - s.1.2 * z.1 = s.2.1 ∧ s.2.1 ∣ z.2 - s.2.2 * z.1

instance (s : Key) (z : Pair) : Decidable (incident s z) := by unfold incident; infer_instance

def lag (z w : Pair) : ℤ := z.2 * w.1 - z.1 * w.2

def reconstruct (fa z w : Pair) : Key :=
  (((w.1 - z.1)*fa.1 / lag z w, (w.2 - z.2)*fa.1 / lag z w),fa)

theorem lag_identity {s : Key} {z w : Pair} (hz : incident s z) (hw : incident s w) :
    lag z w * s.1.1 = (w.1 - z.1) * s.2.1 ∧ lag z w * s.1.2 = (w.2 - z.2) * s.2.1 := by
  unfold lag
  constructor
  · linear_combination w.1 * hz.1 - z.1 * hw.1
  · linear_combination w.2 * hz.1 - z.2 * hw.1

theorem lag_bound {s : Key} {z w : Pair} (hz : incident s z) (hw : incident s w)
    {D A H : ℤ} (hd : D ≤ |s.1.1|)
    (hx : |w.1-z.1| ≤ A) (hf : |s.2.1| ≤ H) : |lag z w| * D ≤ A * H := by
  calc
    _ ≤ |lag z w| * |s.1.1| := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = |w.1-z.1| * |s.2.1| := by rw [← abs_mul, (lag_identity hz hw).1, abs_mul]
    _ ≤ _ := mul_le_mul hx hf (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma unique_key {s : Key} {z w : Pair} (hz : incident s z) (hw : incident s w)
    (hf : s.2.1 ≠ 0) (hne : z ≠ w) :
    lag z w ≠ 0 ∧ reconstruct s.2 z w = s := by
  obtain ⟨h₁,h₂⟩ := lag_identity hz hw
  have hh : lag z w ≠ 0 := by
    intro h
    rw [h,zero_mul] at h₁ h₂
    exact hne (Prod.ext
      (sub_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_right hf)).symm
      (sub_eq_zero.mp ((mul_eq_zero.mp h₂.symm).resolve_right hf)).symm)
  refine ⟨hh, ?_⟩
  unfold reconstruct
  rw [← h₁,← h₂,Int.mul_ediv_cancel_left _ hh, Int.mul_ediv_cancel_left _ hh]

noncomputable def kernel (Z : Finset Pair) (g : Pair → ℝ) (s : Key) : ℝ :=
  ∑ z ∈ Z, if incident s z then g z else 0

noncomputable def squareDiagonal (S : Finset Key) (Z : Finset Pair) (g : Pair → ℝ) : ℝ :=
  ∑ s ∈ S, ∑ z ∈ Z, if incident s z then (g z)^2 else 0

/-- For a fixed shift `h`, sum over `x*v` and `y*u` separated by `h`.
The argument `fa` contains the earlier shift and the residue. -/
noncomputable def correlation (S : Finset Key) (Z : Finset Pair) (g : Pair → ℝ)
    (fa : Pair) (h : ℤ) : ℝ :=
  ∑ z ∈ Z, ∑ w ∈ Z,
    if lag z w = h ∧ h ≠ 0 ∧ reconstruct fa z w ∈ S ∧
      incident (reconstruct fa z w) z ∧ incident (reconstruct fa z w) w then
      g z * g w else 0

/-- A larger set of lags is harmless when grouping the off-diagonal. -/
theorem square_expansion (S : Finset Key) (Z : Finset Pair) (g : Pair → ℝ)
    (F : Finset Pair) (H : Finset ℤ)
    (hS : ∀ s ∈ S, s.2 ∈ F ∧ s.2.1 ≠ 0)
    (hH : ∀ s ∈ S, ∀ z ∈ Z, ∀ w ∈ Z, incident s z → incident s w → z ≠ w → lag z w ∈ H) :
    ∑ s ∈ S, (kernel Z g s)^2 = squareDiagonal S Z g +
      ∑ fa ∈ F, ∑ h ∈ H, correlation S Z g fa h := by
  let T := (S ×ˢ (Z ×ˢ Z)).filter fun p =>
    incident p.1 p.2.1 ∧ incident p.1 p.2.2 ∧ p.2.1 ≠ p.2.2
  let U := ((F ×ˢ H) ×ˢ (Z ×ˢ Z)).filter fun p =>
    lag p.2.1 p.2.2 = p.1.2 ∧ p.1.2 ≠ 0 ∧ reconstruct p.1.1 p.2.1 p.2.2 ∈ S ∧
    incident (reconstruct p.1.1 p.2.1 p.2.2) p.2.1 ∧
    incident (reconstruct p.1.1 p.2.1 p.2.2) p.2.2
  have hb : (∑ p ∈ T, g p.2.1 * g p.2.2) =
      ∑ p ∈ U, g p.2.1 * g p.2.2 := by
    refine sum_bij' (fun p _ => ((p.1.2,lag p.2.1 p.2.2),p.2))
      (fun p _ => (reconstruct p.1.1 p.2.1 p.2.2,p.2)) ?_ ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨s,z,w⟩ hp
      simp only [T,U,mem_filter,mem_product] at hp ⊢
      obtain ⟨⟨hs,hz,hw⟩,hi,hj,hn⟩ := hp
      obtain ⟨ha,hf⟩ := hS s hs
      obtain ⟨hne,he⟩ := unique_key hi hj hf hn
      exact ⟨⟨⟨ha,hH s hs z hz w hw hi hj hn⟩,hz,hw⟩,trivial,hne,he.symm ▸ hs,
        he.symm ▸ hi, he.symm ▸ hj⟩
    · rintro ⟨⟨fa,h⟩,z,w⟩ hp
      simp only [T,U,mem_filter,mem_product] at hp ⊢
      obtain ⟨⟨_,hz,hw⟩,he,hne,hs,hi,hj⟩ := hp
      refine ⟨⟨hs,hz,hw⟩,hi,hj,?_⟩
      rintro rfl
      exact hne (he.symm.trans (by unfold lag; ring))
    · rintro ⟨s,z,w⟩ hp
      simp only [T,mem_product,mem_filter] at hp
      obtain ⟨⟨hs,_⟩,hi,hj,hn⟩ := hp
      exact Prod.ext (unique_key hi hj (hS s hs).2 hn).2 rfl
    · rintro ⟨⟨fa,h⟩,z,w⟩ hp
      exact Prod.ext (Prod.ext rfl (mem_filter.mp hp).2.1) rfl
  have hright : (∑ p ∈ U, g p.2.1 * g p.2.2) =
      ∑ fa ∈ F, ∑ h ∈ H, correlation S Z g fa h := by
    simp only [U,sum_filter,sum_product,correlation]
  rw [← hright,← hb]
  simp only [T,sum_filter,sum_product,kernel,squareDiagonal,pow_two,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun z hz => ?_
  rw [← add_sum_erase _ _ hz]
  by_cases hi : incident s z
  · simp only [hi,ite_true]
    rw [← add_sum_erase _ _ hz]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_add]
    congr 1
    refine sum_congr rfl fun w hw => ?_
    have hne := (ne_of_mem_erase hw).symm
    simp [hne,mul_comm]
  · simp [hi]

end Erdos1057.Dispersion
