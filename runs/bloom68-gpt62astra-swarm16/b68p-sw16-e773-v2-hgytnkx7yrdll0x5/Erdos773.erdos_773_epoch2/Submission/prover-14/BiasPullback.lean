import Submission.BiasTube

/-! # Global integer sums and the finite dilation pullback
This also expresses the real dictionary bound directly for the `e(t)=exp(2πit)`
convention and for the sum over **all** integers. Restricting a word to multiples
of `g` does not increase its best ordinary quadratic bias (same normalization `N`). -/
namespace Erdos773.Bias
noncomputable section
open scoped BigOperators ComplexConjugate
open Finset

/-- Complex additive phase with argument measured in turns. -/
def e (t : ℝ) : ℂ := phase (2*Real.pi*t)

theorem tsum_e_eq_quadSum {N : ℕ} (f : ℤ → ℂ) (hs : ∀ x ∉ box N, f x = 0) (η ξ : ℝ) :
    (∑' x : ℤ, f x * e (η*(x:ℝ)^2+ξ*x)) = quadSum N f (2*Real.pi*η) (2*Real.pi*ξ) := by
  rw [tsum_eq_sum (s := box N) (fun x hx ↦ by simp [hs x hx])]
  apply sum_congr rfl; intro x _; unfold e
  congr 2; ring

/-- Exact signed real-atom formula for the ordinary integer Fourier chirp. -/
theorem exists_atomMean_tsum_e {N} (f : Fin N → ℝ) (η ξ : ℝ) :
    ∃ c : ℝ, ‖∑' x : ℤ, (evenExt f x : ℂ) * e (η*(x:ℝ)^2+ξ*x)‖ =
      2*N*atomMean f (2*Real.pi*η) (2*Real.pi*ξ) c := by
  rw [tsum_e_eq_quadSum _ (fun x hx ↦ by simp [evenExt_off f hx])]
  exact exists_atomMean_eq ..

theorem norm_tsum_even_e_le {N} (f : Fin N → ℝ) (η ξ : ℝ) :
    ‖∑' x : ℤ, (evenExt f x : ℂ) * e (η*(x:ℝ)^2+ξ*x)‖ ≤ 2*N*atomBias f := by
  rw [tsum_e_eq_quadSum _ (fun x hx ↦ by simp [evenExt_off f hx])]
  exact quadSum_le_atomBias ..

/-- Matches the constant weight `1/N` used in the clipped-model inner product. -/
theorem atomMean_eq_uniform_sum {N} (f : Fin N → ℝ) (a b c : ℝ) :
    atomMean f a b c = ∑ i, (1/(N:ℝ)) * (f i * atom a b c i) := by
  rw [atomMean, ← mul_sum]; ring

/-- Real-lift `Near` formulation used by the ray estimates. -/
theorem norm_mod_one_le_iff {x t : ℝ} :
    ‖(x : UnitAddCircle)‖ ≤ t ↔ ∃ k : ℤ, |x-k| ≤ t := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun h ↦ ⟨round x, h⟩, fun ⟨k, hk⟩ ↦ (round_le x k).trans hk⟩

/-- An exact cutoff detecting the divisibility stratum, with unit total weight
after division by `g`. -/
theorem grid_divisor_mask (g : ℕ) [NeZero g] (x : ℤ) :
    ∑ k : ZMod g, phase (gridFreq g k*x) = if (g:ℤ) ∣ x then (g:ℂ) else 0 := by
  simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using grid_orthogonal g x 0

private theorem mem_box_of_dilate_mem {N g : ℕ} {x : ℤ} (hg : 0 < g)
    (hx : (g:ℤ)*x ∈ box N) : x ∈ box N := by
  have h1 : (1:ℤ) ≤ g := by exact_mod_cast hg
  apply mem_box.mpr; apply abs_le.mp
  calc
    |x| ≤ |(g:ℤ)*x| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_mul_of_one_le_left (abs_nonneg _) h1
    _ ≤ _ := abs_le.mpr (mem_box.mp hx)

theorem dilate_off {N g : ℕ} (hg : 0 < g) {f : ℤ → ℂ} (hs : ∀ x ∉ box N, f x = 0) :
    ∀ x ∉ box N, f ((g:ℤ)*x) = 0 :=
  fun _ h ↦ hs _ (fun hgx ↦ h (mem_box_of_dilate_mem hg hgx))

private theorem quadSum_dilate_eq_filter {N g : ℕ} (hg : 0 < g) (f : ℤ → ℂ)
    (hs : ∀ x ∉ box N, f x = 0) (a b : ℝ) :
    quadSum N (fun x ↦ f ((g:ℤ)*x)) a b =
      ∑ x ∈ (box N).filter (fun x ↦ (g:ℤ) ∣ x), f x * phase (a/g^2 * (x:ℝ)^2 + b/g*x) := by
  classical
  let P := (box N).filter (fun n ↦ (g:ℤ)*n ∈ box N)
  calc
    _ = ∑ n ∈ P, f ((g:ℤ)*n) * phase (a*(n:ℝ)^2 + b*n) := by
      rw [quadSum, show P = _ by rfl, sum_filter]
      apply sum_congr rfl; intro n _; split
      · rfl
      · rename_i h; simp [hs _ h]
    _ = _ := by
      apply sum_bij (fun n _ ↦ (g:ℤ)*n)
      · intro n hn; exact mem_filter.mpr ⟨(mem_filter.mp hn).2, dvd_mul_right ..⟩
      · intro n _ m _ h; exact mul_left_cancel₀ (by exact_mod_cast hg.ne' : (g:ℤ) ≠ 0) h
      · intro y hy; obtain ⟨hyw, n, rfl⟩ := mem_filter.mp hy
        exact ⟨n, mem_filter.mpr ⟨mem_box_of_dilate_mem hg hyw, hyw⟩, rfl⟩
      · intro n _; congr 2; push_cast; field_simp

/-- The complex chirp sum of `x ↦ f(g*x)` is exactly an average of `g` original
chirp sums with the same quadratic coefficient and different linear parameters. -/
theorem quadSum_dilate_identity {N g : ℕ} [NeZero g] (f : ℤ → ℂ)
    (hs : ∀ x ∉ box N, f x = 0) (a b : ℝ) :
    (g:ℂ) * quadSum N (fun x ↦ f ((g:ℤ)*x)) a b =
      ∑ k : ZMod g, quadSum N f (a/g^2) (b/g+gridFreq g k) := by
  classical
  rw [quadSum_dilate_eq_filter (NeZero.pos _) _ hs, sum_filter, mul_sum]
  simp only [quadSum]; rw [sum_comm]; apply sum_congr rfl; intro x _
  have he (k : ZMod g) : f x * phase (a/g^2*(x:ℝ)^2+(b/g+gridFreq g k)*x) =
      (f x * phase (a/g^2*(x:ℝ)^2+b/g*x)) * phase (gridFreq g k*x) := by
    rw [mul_assoc, ← phase_add]; congr 2; ring
  simp_rw [he]
  rw [← mul_sum, grid_divisor_mask]; split_ifs <;> ring

/-- No loss under undoing the dilation when both peaks are normalized by `N`. -/
theorem exists_quadPeak_ge_dilate {N g : ℕ} (hg : 0 < g) (f : ℤ → ℂ)
    (hs : ∀ x ∉ box N, f x = 0) (a b : ℝ) :
    ∃ b' : ℝ, quadPeak N (fun x ↦ f ((g:ℤ)*x)) a b ≤ quadPeak N f (a/g^2) b' := by
  classical
  let : NeZero g := ⟨hg.ne'⟩
  let F := fun k : ZMod g ↦ quadSum N f (a/g^2) (b/g+gridFreq g k)
  obtain ⟨k, _, hk⟩ := univ.exists_max_image (fun j ↦ ‖F j‖) univ_nonempty
  refine ⟨b/g+gridFreq g k, div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)⟩
  apply (mul_le_mul_iff_right₀ (by exact_mod_cast hg : (0:ℝ) < g)).mp
  calc
    _ = ‖(g:ℂ) * quadSum N (fun x ↦ f ((g:ℤ)*x)) a b‖ := by simp
    _ = ‖∑ j : ZMod g, F j‖ := by rw [quadSum_dilate_identity _ hs]
    _ ≤ ∑ _j : ZMod g, ‖F k‖ := norm_sum_le_of_le _ fun j _ ↦ hk j (mem_univ _)
    _ = _ := by simp [F, ZMod.card, nsmul_eq_mul]

/-- Direct endpoint for the original unsigned finite word after a common gcd `g` was
factored out of the short frame. Only the transformed word is assumed to have derivative
peaks. No coincidence of the winning linear frequencies is needed. Arguments to `hp`
and `hω` use turns; the output atom parameters are radians. -/
theorem exists_atomMean_ge_of_dilated_tube_mod_one {N g : ℕ} (hn : 0 < N) (hg : 0 < g)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 1) (H : Finset ℤ) (ω : ℤ → ℝ) (s c : ℝ)
    {κ τ : ℝ} (hκ : 0 ≤ κ) (hτ : 0 < τ)
    (hω : ∀ h ∈ H, ‖((ω h-(s*h+c) : ℝ) : UnitAddCircle)‖ ≤ κ/N)
    (hp : ∀ h ∈ H, τ ≤ derivPeak N (fun x ↦ (evenExt f ((g:ℤ)*x) : ℂ)) h (2*Real.pi*ω h)) :
    ∃ b d : ℝ, ((H.card:ℝ)/N * τ^2) / (72*(1+24*Real.pi*κ/τ)) ≤
      atomMean f (Real.pi*s/g^2) b d := by
  have hs : ∀ x ∉ box N, (evenExt f x : ℂ) = 0 := by intro x hx; simp [evenExt_off f hx]
  obtain ⟨b, hpeak⟩ := exists_quadPeak_ge_of_tube_mod_one hn (dilate_off hg hs)
    (fun x ↦ by simpa using abs_evenExt_le_one hf ((g:ℤ)*x)) H ω s c hκ hτ hω hp
  obtain ⟨b', hb'⟩ := exists_quadPeak_ge_dilate hg _ hs (Real.pi*s) (2*Real.pi*b)
  obtain ⟨d, hd⟩ := exists_atomMean_eq f (Real.pi*s/g^2) b'
  have h := hpeak.trans hb'
  rw [quadPeak, hd, show 2*(N:ℝ)*atomMean f (Real.pi*s/g^2) b' d / N =
    2*atomMean f (Real.pi*s/g^2) b' d by field_simp] at h
  refine ⟨b', d, ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  convert (div_le_iff₀ (by positivity)).mp h using 1; ring

end
end Erdos773.Bias
