import Submission.MixDef

/-!
# Mixing under changes of variables

We view two-point mixing as ordinary mixing on ordered pairs. For the twist
estimate, we first maximize over the final permutation for each pair, so that
the resulting test no longer depends on the index of the one-point sampler.
-/

namespace EP713
open Finset
open scoped Classical BigOperators

private lemma mix_avg_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 z, f z) = (𝔼 a, 𝔼 b, f (a, b)) := by
  simpa only [univ_product_univ] using expect_product univ univ f

variable {X I J : Type} [Fintype X]

lemma Mix.mono [Nonempty X] [Fintype I] [Nonempty I] {δ η : ℝ} {P : I → Equiv.Perm X}
    (h : Mix P δ) (hle : δ ≤ η) : Mix P η := by
  intro f h₀ h₁
  exact (h f h₀ h₁).trans (add_le_add le_rfl hle)

lemma Mix.inv [Nonempty X] [Fintype I] [Nonempty I] {δ : ℝ} {P : I → Equiv.Perm X}
    (h : Mix P δ) : Mix (fun i => (P i)⁻¹) δ := by
  intro f h₀ h₁
  calc
    _ = 𝔼 i, 𝔼 x, f (P i x) x := by
      symm
      refine expect_congr rfl fun i _ => Fintype.expect_equiv (P i) _ _ fun x => ?_
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    _ ≤ (𝔼 x, 𝔼 y, f y x) + δ := h (fun x y => f y x) (fun _ _ => h₀ _ _) (fun _ _ => h₁ _ _)
    _ = _ := by rw [expect_comm]

lemma Mix.lr [Nonempty X] [Fintype I] [Nonempty I] {δ : ℝ} {P : I → Equiv.Perm X}
    (h : Mix P δ) (u v : Equiv.Perm X) : Mix (fun i => u * P i * v) δ := by
  intro f h₀ h₁
  calc
    _ = 𝔼 i, 𝔼 x, f (v.symm x) (u (P i x)) := by
      refine expect_congr rfl fun i _ => Fintype.expect_equiv v _ _ fun x => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
    _ ≤ (𝔼 x, 𝔼 y, f (v.symm x) (u y)) + δ :=
      h (fun x y => f (v.symm x) (u y)) (fun _ _ => h₀ _ _) (fun _ _ => h₁ _ _)
    _ = _ := by
      refine congrArg (· + δ) ?_
      exact Fintype.expect_equiv v.symm _ _ fun _ => Fintype.expect_equiv u _ _ fun _ => rfl

lemma Mix.equiv [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {δ : ℝ} {P : I → Equiv.Perm X} (h : Mix P δ) (e : J ≃ I) : Mix (fun j => P (e j)) δ := by
  intro f h₀ h₁
  refine le_trans (le_of_eq ?_) (h f h₀ h₁)
  exact Fintype.expect_equiv e _ _ fun _ => rfl

lemma Mix.fst [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {δ : ℝ} (Q : J → I → Equiv.Perm X) (hc : ∀ j, Mix (Q j) δ) :
    Mix (fun z : J × I => Q z.1 z.2) δ := by
  intro f h₀ h₁
  rw [mix_avg_prod]
  exact expect_le univ_nonempty fun j _ => hc j f h₀ h₁

lemma Mix.agree [Nonempty X] [Fintype I] [Nonempty I] {δ : ℝ} {P : I → Equiv.Perm X}
    (h : Mix P δ) (u : Equiv.Perm X) :
    (𝔼 i, 𝔼 x, Round.err (P i x ≠ u x)) ≤ (Fintype.card X : ℝ)⁻¹ + δ := by
  have h₁ (x y : X) : Round.err (y ≠ u x) ≤ 1 := by
    unfold Round.err
    split <;> norm_num
  refine (h (fun x y => Round.err (y ≠ u x)) (fun _ _ => Round.err_nonneg _) h₁).trans ?_
  refine add_le_add_left (expect_le univ_nonempty fun x _ => le_of_eq ?_) _
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single (u x)]
  · simp [Round.err, one_div]
  · intro y _ hy
    simp [Round.err, hy]
  · simp

/-- The diagonal action on the product tests both points with the same index. -/
private lemma mix2_iff [Fintype I] {δ : ℝ} {P : I → Equiv.Perm X} :
    Mix2 P δ ↔ Mix (fun i => Equiv.prodCongr (P i) (P i)) δ := by
  constructor
  · intro h f h₀ h₁
    simpa only [mix_avg_prod, Equiv.prodCongr_apply, Prod.map_apply] using
      h (fun x y a b => f (x, y) (a, b)) (fun _ _ _ _ => h₀ _ _) (fun _ _ _ _ => h₁ _ _)
  · intro h f h₀ h₁
    simpa only [mix_avg_prod, Equiv.prodCongr_apply, Prod.map_apply] using
      h (fun x y => f x.1 x.2 y.1 y.2) (fun _ _ => h₀ _ _ _ _) (fun _ _ => h₁ _ _ _ _)

lemma Mix2.mono [Nonempty X] [Fintype I] [Nonempty I] {δ η : ℝ} {P : I → Equiv.Perm X}
    (h : Mix2 P δ) (hle : δ ≤ η) : Mix2 P η :=
  mix2_iff.mpr ((mix2_iff.mp h).mono hle)

lemma Mix2.inv [Nonempty X] [Fintype I] [Nonempty I] {δ : ℝ} {P : I → Equiv.Perm X}
    (h : Mix2 P δ) : Mix2 (fun i => (P i)⁻¹) δ :=
  mix2_iff.mpr (mix2_iff.mp h).inv

lemma Mix2.lr [Nonempty X] [Fintype I] [Nonempty I] {δ : ℝ} {P : I → Equiv.Perm X}
    (h : Mix2 P δ) (u v : Equiv.Perm X) : Mix2 (fun i => u * P i * v) δ :=
  mix2_iff.mpr ((mix2_iff.mp h).lr (Equiv.prodCongr u u) (Equiv.prodCongr v v))

lemma Mix2.equiv [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {δ : ℝ} {P : I → Equiv.Perm X} (h : Mix2 P δ) (e : J ≃ I) : Mix2 (fun j => P (e j)) δ :=
  mix2_iff.mpr ((mix2_iff.mp h).equiv e)

lemma Mix2.fst [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {δ : ℝ} (Q : J → I → Equiv.Perm X) (hc : ∀ j, Mix2 (Q j) δ) :
    Mix2 (fun z : J × I => Q z.1 z.2) δ := by
  refine mix2_iff.mpr (Mix.fst (fun j i => Equiv.prodCongr (Q j i) (Q j i)) ?_)
  exact fun j => mix2_iff.mp (hc j)

lemma Mix2.one [Nonempty X] [Fintype I] [Nonempty I] {δ : ℝ} {P : I → Equiv.Perm X}
    (h : Mix2 P δ) : Mix P δ := by
  intro f h₀ h₁
  simpa only [Fintype.expect_const] using
    h (fun x _ a _ => f x a) (fun _ _ _ _ => h₀ _ _) (fun _ _ _ _ => h₁ _ _)

/-- After conditioning on a pair of points, the final permutation can be
chosen adversarially. This removes the dependence on the index of `W`. -/
lemma Mix2.twist [Nonempty X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {δ η : ℝ} {P : I → Equiv.Perm X} {W : J → Equiv.Perm X}
    (h : Mix2 P δ) (w : Mix W η) (V : J → Equiv.Perm X) :
    Mix (fun z : I × J => (V z.2) * (P z.1)⁻¹ * W z.2 * P z.1) (δ + η) := by
  intro f h₀ h₁
  let score (a b : X) (v : Equiv.Perm X) := 𝔼 i, f ((P i)⁻¹ a) (v ((P i)⁻¹ b))
  have ex (a b : X) : ∃ v, ∀ u, score a b u ≤ score a b v := by
    obtain ⟨v, _, hv⟩ := exists_max_image univ (score a b) univ_nonempty
    exact ⟨v, fun u => hv u (mem_univ _)⟩
  choose v hv using ex
  let g (a b : X) := score a b (v a b)
  have hg₀ (a b : X) : 0 ≤ g a b := expect_nonneg fun _ _ => h₀ _ _
  have hg₁ (a b : X) : g a b ≤ 1 := expect_le univ_nonempty fun _ _ => h₁ _ _
  -- On independent inputs, the maximizing permutation is fixed before
  -- sampling the pair of outputs of the inverse permutation.
  have hg : (𝔼 a, 𝔼 b, g a b) ≤ (𝔼 x, 𝔼 y, f x y) + δ := by
    calc
      _ = 𝔼 i, 𝔼 a, 𝔼 b, f ((P i)⁻¹ a) (v a b ((P i)⁻¹ b)) := by
        symm
        rw [expect_comm]
        exact expect_congr rfl fun a _ => expect_comm ..
      _ ≤ (𝔼 a, 𝔼 b, 𝔼 x, 𝔼 y, f x (v a b y)) + δ :=
        h.inv (fun a b x y => f x (v a b y)) (fun _ _ _ _ => h₀ _ _) (fun _ _ _ _ => h₁ _ _)
      _ = _ := by
        have he (a b x : X) : (𝔼 y, f x (v a b y)) = 𝔼 y, f x y :=
          Fintype.expect_equiv (v a b) _ _ fun _ => rfl
        simp only [he, Fintype.expect_const]
  -- Change variables to `a = P i x`, then average out `i` first.
  calc
    _ = 𝔼 i, 𝔼 j, 𝔼 a, f ((P i)⁻¹ a) (V j ((P i)⁻¹ (W j a))) := by
      rw [mix_avg_prod]
      refine expect_congr rfl fun i _ => expect_congr rfl fun j _ =>
        Fintype.expect_equiv (P i) _ _ fun x => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    _ = 𝔼 j, 𝔼 a, score a (W j a) (V j) := by
      rw [expect_comm]
      exact expect_congr rfl fun j _ => expect_comm ..
    _ ≤ 𝔼 j, 𝔼 a, g a (W j a) :=
      expect_le_expect fun j _ => expect_le_expect fun a _ => hv a (W j a) (V j)
    _ ≤ (𝔼 a, 𝔼 b, g a b) + η := w g hg₀ hg₁
    _ ≤ (𝔼 x, 𝔼 y, f x y) + δ + η := add_le_add_left hg η
    _ = _ := add_assoc ..

end EP713
