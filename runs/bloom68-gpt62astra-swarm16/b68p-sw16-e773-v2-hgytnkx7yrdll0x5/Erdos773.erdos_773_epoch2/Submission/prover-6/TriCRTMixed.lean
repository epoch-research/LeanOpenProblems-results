import Submission.TriCRTSelect

/-! Two fixed heads and one *unprojected*, possibly row-adaptive table. The alias
pair is injective and its ℓ¹-weight costs at most the product of head energies/thresholds. -/
namespace Erdos773.TriCRT.Row
open Finset
open scoped BigOperators
noncomputable section
variable (R : Row)

lemma packet_pair_injective : Function.Injective (fun j : ZMod R.Q =>
    ((j.val : ZMod R.s₁), (j.val : ZMod R.s₂))) := by
  intro i j h
  have h₁ := (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.fst h)
  have h₂ := (ZMod.natCast_eq_natCast_iff ..).mp (congrArg Prod.snd h)
  have h₃ : i.val ≡ j.val [MOD R.Q] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (R.ab.mul_right R.ac)).mp ⟨h₂.of_mul_right _,h₁⟩
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff ..).mpr h₃

open scoped Classical in
/-- Individual pure modes, not just arbitrary Fourier expansions: the normalized
triangle is exactly 1 for a compatible triple and exactly 0 otherwise. -/
theorem wave_triangle (x : ZMod R.s₁) (y : ZMod R.s₂) (z : ZMod R.s₃) :
    R.triangle (wave R.e₁ x) (wave R.e₂ y) (wave R.e₃ z) =
    if ∃! j : ZMod R.Q, (j.val : ZMod R.s₁)=x ∧ (j.val : ZMod R.s₂)=y ∧ (j.val : ZMod R.s₃)=z
    then (1:ℂ) else 0 := by
  classical
  have h {s : ℕ} [NeZero s] (e : ℤˣ) (k l : ZMod s) :
      coeff e (wave e k) l = if l=k then 1 else 0 := by
    unfold coeff; rw [orthogonal]; by_cases he : k=l
    · simp [he,NeZero.ne s]
    · simp [he,Ne.symm he]
  let P (j : ZMod R.Q) := (j.val : ZMod R.s₁)=x ∧ (j.val : ZMod R.s₂)=y ∧ (j.val : ZMod R.s₃)=z
  have single {i j} (hi : P i) (hj : P j) : i=j := R.packet_pair_injective
    (Prod.ext (hi.1.trans hj.1.symm) (hi.2.1.trans hj.2.1.symm))
  have pp (j : ZMod R.Q) : R.packet (wave R.e₁ x) (wave R.e₂ y) (wave R.e₃ z) j =
      if P j then 1 else 0 := by
    unfold packet P; simp only [h]; split_ifs <;> simp_all
  rw [triangle_eq_packets]; simp_rw [pp]; change _ = if ∃! j, P j then 1 else 0
  by_cases hh : ∃ j, P j
  · obtain ⟨j,hj⟩ := hh
    have hu : ∃! j, P j := ⟨j,hj,fun _ hi => single hi hj⟩
    rw [if_pos hu, sum_eq_single_of_mem j (mem_univ _) (by
      intro i _ hi; rw [if_neg (fun hp => hi (single hp hj))]), if_pos hj]
  · have hu : ¬∃! j, P j := fun h => hh h.exists
    rw [if_neg hu]; simp [not_exists.mp hh]

/-- If the two-head, one-raw triangle is bigger than this explicit error, the same
packet selects *three* peaks. There is no third projection/third tail hypothesis. -/
theorem two_heads (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ)
    {u v d : ℝ} (hu : 0 < u) (hv : 0 < v) (hd : 0 ≤ d)
    (H : l2 A^2/u * (l2 B^2/v) * d < ‖R.triangle (top R.e₁ A u) (top R.e₂ B v) C‖) :
    ∃ j : ZMod R.Q, u ≤ ‖coeff R.e₁ A j.val‖ ∧ v ≤ ‖coeff R.e₂ B j.val‖ ∧
      d < ‖coeff R.e₃ C j.val‖ := by
  by_contra! hf
  let X (k : ZMod R.s₁) := ‖coeff R.e₁ (top R.e₁ A u) k‖
  let Y (k : ZMod R.s₂) := ‖coeff R.e₂ (top R.e₂ B v) k‖
  have h (j : ZMod R.Q) : ‖R.packet (top R.e₁ A u) (top R.e₂ B v) C j‖ ≤ X j.val*Y j.val*d := by
    simp only [packet,norm_mul,X,Y]
    by_cases hx : coeff R.e₁ (top R.e₁ A u) (j.val:ZMod R.s₁) = 0
    · simp only [hx,norm_zero,zero_mul,le_refl]
    by_cases hy : coeff R.e₂ (top R.e₂ B v) (j.val:ZMod R.s₂) = 0
    · simp only [hy,norm_zero,mul_zero,zero_mul,le_refl]
    gcongr; exact hf j (le_of_coeff_top_ne hx) (le_of_coeff_top_ne hy)
  let pair (j : ZMod R.Q) := ((j.val:ZMod R.s₁), (j.val:ZMod R.s₂))
  have hs : (∑ j : ZMod R.Q, X j.val * Y j.val) ≤ (∑ x, X x)*(∑ y,Y y) := by
    let f (p : ZMod R.s₁ × ZMod R.s₂) := X p.1 * Y p.2
    change (∑ j, f (pair j)) ≤ _
    rw [← sum_image (f := f) (g := pair) R.packet_pair_injective.injOn]
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    rw [Fintype.sum_prod_type]; simp only [← mul_sum, ← sum_mul]; rfl
  apply H.not_ge
  rw [triangle_eq_packets]
  calc
    _ ≤ _ := norm_sum_le ..
    _ ≤ _ := sum_le_sum fun j _ => h j
    _ = _ := (sum_mul _ _ _).symm
    _ ≤ (∑ x, X x) * (∑ y, Y y) * d := mul_le_mul_of_nonneg_right hs hd
    _ ≤ _ := by gcongr <;> first | exact top_l1_le _ _ hu | exact top_l1_le _ _ hv

lemma coeff_table_freq (S : Finset ℤ) (N : ℕ) (e : ℤˣ) (s d : ℕ) [NeZero s] (sd : d*s=R.Q)
    (g : ℤ → ℂ) (θ : ℝ) (j : ZMod R.Q) : coeff e (table S N s e g θ) j.val =
    hat S N g ((↑((e:ℤ)*d):ℝ)*R.freq θ j) := by
  rw [← Int.cast_natCast, coeff_table]; congr 1
  simp only [freq,← sd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
  have hd : d ≠ 0 := by rintro rfl; simp [R.ha,R.hb,R.hc] at sd
  field_simp [hd,NeZero.ne s]

theorem two_head_peaks (S : Finset ℤ) (N : ℕ) (f g h : ℤ → ℂ) (θ : ℝ) {u v d : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hd : 0 ≤ d)
    (H : let A := table S N R.s₁ R.e₁ f θ; let B := table S N R.s₂ R.e₂ g θ
         l2 A^2/u * (l2 B^2/v) * d < ‖R.triangle (top R.e₁ A u) (top R.e₂ B v)
           (table S N R.s₃ R.e₃ h θ)‖) : ∃ j : ZMod R.Q,
    u ≤ ‖hat S N f (R.w₁*R.freq θ j)‖ ∧ v ≤ ‖hat S N g (R.w₂*R.freq θ j)‖ ∧
    d < ‖hat S N h (R.w₃*R.freq θ j)‖ := by
  obtain ⟨j,h₁,h₂,h₃⟩ := R.two_heads _ _ _ hu hv hd H
  exact ⟨j,R.coeff_table_freq S N _ _ _ R.q_eq.1 _ θ j ▸ h₁,
    R.coeff_table_freq S N _ _ _ R.q_eq.2.1 _ θ j ▸ h₂,
    R.coeff_table_freq S N _ _ _ R.q_eq.2.2 _ θ j ▸ h₃⟩

end
end Erdos773.TriCRT.Row
