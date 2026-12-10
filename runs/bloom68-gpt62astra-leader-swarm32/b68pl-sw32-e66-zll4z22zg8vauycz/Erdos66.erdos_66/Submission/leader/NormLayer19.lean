import Submission.LayerPhase19

/-! Pullback of the exact-layer sign estimate to a `Fin d` window, and normalized error. -/
namespace Erdos66.SlopeLayers
open Finset

/-- Global field signs can be restricted to an indexed family: in particular `φ c = w+c.val`
for the local `Fin d` indexing of a chart product. No nonempty hypothesis on the window. -/
theorem pullback_layer {I J : Type*} [DecidableEq J] (A B : ℕ) (C : Finset I)
    (φ : I → J) (hinj : Set.InjOn φ (C : Set I)) (sg : J → ℕ → ℝ) (E : ℝ)
    (hf : SlopeLayers.LayerApprox A B (C.image φ) sg E) :
    SlopeLayers.LayerApprox A B C (fun c => sg (φ c)) E := by
  classical
  intro h u hu
  let p (j : J) : ℝ := if H : ∃ i ∈ C, φ i = j then u H.choose else 0
  have hp (i : I) (hi : i ∈ C) : p (φ i) = u i := by
    have H : ∃ x ∈ C, φ x = φ i := ⟨i,hi,rfl⟩
    have he : H.choose = i := hinj H.choose_spec.1 hi H.choose_spec.2
    simp only [p, dif_pos H, he]
  have H : ∀ j ∈ C.image φ, |p j| ≤ 1 := by
    intro j hj
    rcases mem_image.mp hj with ⟨i,hi,rfl⟩
    simpa only [hp i hi] using hu i hi
  refine le_of_eq_of_le ?_ (hf h p H)
  congr 2
  apply sum_congr rfl
  intro e he
  rw [prod_image hinj]
  exact prod_congr rfl (fun i hi => by rw [hp _ hi])

/-- The period hypotheses for `model_window_prefix_product` hold at every adjacent-scale
transition of a dyadic schedule, including stationary exponents in either orientation. -/
theorem dyadic_periods {a b A B L : ℕ} (ha : A = 2^a) (hb : B = 2^b)
    (hab : a ≤ b+1) (hba : b ≤ a+1) (hA : A∣L) (hB : B∣L) :
    ((A=max A B ∧ B∣max A B) ∨ (B=max A B ∧ A∣max A B)) ∧
      max A B ≤ 2 * min A B ∧ max A B ∣ L := by
  subst A; subst B
  rcases le_total a b with h|h
  · have hm := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [max_eq_right hm, min_eq_left hm]
    exact ⟨Or.inr ⟨rfl, Nat.pow_dvd_pow 2 h⟩,
      by simpa only [pow_succ, Nat.mul_comm _ 2] using Nat.pow_le_pow_right (by decide : 0<2) hba,
      hB⟩
  · have hm := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [max_eq_left hm, min_eq_right hm]
    exact ⟨Or.inl ⟨rfl, Nat.pow_dvd_pow 2 h⟩,
      by simpa only [pow_succ, Nat.mul_comm _ 2] using Nat.pow_le_pow_right (by decide : 0<2) hab,
      hA⟩

/-- Explicit relative normalization at the scale output by the rolling sign choice. -/
theorem model_zmod_prefix_product_rel {I : Type*} (M : Roll.Model) (t u : ℕ)
    {q L : ℕ} [NeZero L]
    (periods : (M.k t=q ∧ M.k u∣q) ∨ (M.k u=q ∧ M.k t∣q))
    (hqk : q ≤ 2*(min (M.k t) (M.k u))) (hqL : q∣L) (s : ZMod L)
    (C : Finset I) (sg : I → ℕ → ℝ)
    (hf : SlopeLayers.LayerApprox (M.k t) (M.k u) C sg ((q:ℝ)^(7/8:ℝ)/3))
    (phase : I → ℕ → ℝ) (hp : ∀ c∈C, ∀ h, |phase c h|≤1) :
    |(∑ r : ZMod L, ∏ c ∈ C, (1+(sg c (M.label t r.val) * sg c (M.label u (s-r).val)) *
        phase c (M.label t r.val + M.label u (s-r).val))) / L - 1| ≤ (q:ℝ)^(-1/8:ℝ) := by
  have hqn : 0 < q := by rcases periods with hp|hp <;> simpa only [←hp.1] using M.k_pos _
  have hq : 0 < (q:ℝ) := by exact_mod_cast hqn
  have hL : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hE : 0 ≤ (q:ℝ) ^ (7/8:ℝ)/3 := by positivity
  have H := model_zmod_prefix_product M t u periods hqk hqL s C sg _ hE hf phase hp
  rw [div_sub_one hL.ne', abs_div, abs_of_pos hL, div_le_iff₀ hL]
  refine H.trans_eq ?_
  have he : (7/8:ℝ)=(-1/8)+1 := by norm_num
  rw [he, Real.rpow_add hq, Real.rpow_one]
  field_simp

/-- The local chart product of length `d` may be treated directly with the sign estimate
on the corresponding set of *global* indices. -/
theorem model_window_prefix_product {d : ℕ} (M : Roll.Model) (w t u : ℕ)
    {q L : ℕ} [NeZero L]
    (periods : (M.k t=q ∧ M.k u∣q) ∨ (M.k u=q ∧ M.k t∣q))
    (hqk : q ≤ 2*(min (M.k t) (M.k u))) (hqL : q∣L) (s : ZMod L)
    (C : Finset (Fin d)) (sg : ℕ → ℕ → ℝ)
    (hf : SlopeLayers.LayerApprox (M.k t) (M.k u) (C.image fun c => w+c.val) sg
      ((q:ℝ)^(7/8:ℝ)/3))
    (phase : Fin d → ℕ → ℝ) (hp : ∀ c∈C, ∀ h, |phase c h|≤1) :
    |(∑ r : ZMod L, ∏ c ∈ C, (1+(sg (w+c.val) (M.label t r.val) *
        sg (w+c.val) (M.label u (s-r).val)) *
        phase c (M.label t r.val + M.label u (s-r).val))) / L - 1| ≤ (q:ℝ)^(-1/8:ℝ) := by
  have hinj : Function.Injective (fun c : Fin d => w+c.val) := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel h)
  exact model_zmod_prefix_product_rel M t u periods hqk hqL s C (fun c => sg (w+c.val))
    (pullback_layer _ _ C _ hinj.injOn sg _ hf) phase hp
end Erdos66.SlopeLayers
#print axioms Erdos66.SlopeLayers.model_window_prefix_product
