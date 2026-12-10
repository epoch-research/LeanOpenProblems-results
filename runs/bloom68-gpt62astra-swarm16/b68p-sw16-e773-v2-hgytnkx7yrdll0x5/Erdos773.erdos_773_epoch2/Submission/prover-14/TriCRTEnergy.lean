import Submission.TriCRTSelect

/-! The second-moment inputs to §4 selection: ordinary derivative energy under an
atom cap, and the deterministic product-of-three grid energy bound. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

def energy (S : Finset ℤ) (N : ℕ) (f : ℤ → ℂ) := (∑ x ∈ S, ‖f x‖^2)/(N:ℝ)

/-- Identity (or an upper bound for restricted H) for full ordinary integer shifts. -/
theorem derivative_energy_sum (S H : Finset ℤ) (N : ℕ) (f : ℤ → ℂ)
    (hf : ∀ x ∉ S, f x=0) : ∑ h ∈ H, energy S N (delta f h) ≤ N*(energy S N f)^2 := by
  let u (x : ℤ) := ‖f x‖^2
  have hl (x : ℤ) : ∑ h ∈ H, u (x+h) ≤ ∑ y ∈ S, u y := by
    let T := H.image (x+·)
    have h₁ := sum_image (f := u) (g := (x+·)) (s := H) (fun i _ j _ h => add_left_cancel h)
    rw [← h₁]; change ∑ y ∈ T, u y ≤ _
    have he := sum_subset (f := u) (inter_subset_left (s₁ := T) (s₂ := S)) (by
      intro y hy hn; have : y ∉ S := fun h => hn (mem_inter.mpr ⟨hy,h⟩); simp [u,hf y this])
    rw [← he]; exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)
  have hs : ∑ h ∈ H, ∑ x ∈ S, u (x+h)*u x ≤ (∑ x ∈ S, u x)^2 := by
    rw [sum_comm]; simp_rw [← sum_mul]
    calc
      _ ≤ ∑ x ∈ S, (∑ y ∈ S, u y)*u x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hl x) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, sq]
  unfold energy delta; simp only [norm_mul, Complex.norm_conj, mul_pow, ← sum_div]
  change _ ≤ N * ((∑ x ∈ S, u x)/N)^2
  apply (div_le_div_of_nonneg_right hs (Nat.cast_nonneg N)).trans_eq
  by_cases hN : N=0
  · simp [hN]
  · field_simp

/-- Sums are under the original finite row law (not conditionally uniform on the
rows with good spectra). A nonuniform marginal bound is sufficient. -/
theorem marginal_energy {I : Type*} (rows : Finset I) (lag : I → ℤ) (p : I → ℝ)
    (S : Finset ℤ) (N : ℕ) (f : ℤ → ℂ) (hf : ∀ x ∉ S, f x=0) {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ h ∈ rows.image lag, (∑ i ∈ rows with lag i = h, p i) ≤ K/N) :
    ∑ i ∈ rows, p i * energy S N (delta f (lag i)) ≤ K * energy S N f ^ 2 := by
  let E (h : ℤ) := energy S N (delta f h)
  change (∑ i ∈ rows, p i * E (lag i)) ≤ _
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem lag hi)]
  have he (h : ℤ) : (∑ i ∈ rows with lag i = h, p i * E (lag i)) = (∑ i ∈ rows with lag i = h, p i)*E h := by
    rw [sum_mul]; exact sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  calc
    _ ≤ ∑ h ∈ rows.image lag, K/N*E h := sum_le_sum fun h hh => mul_le_mul_of_nonneg_right (ht h hh) (by dsimp [E,energy]; positivity)
    _ = K/N * ∑ h ∈ rows.image lag, E h := (mul_sum ..).symm
    _ ≤ K/N *(N * energy S N f ^ 2) := mul_le_mul_of_nonneg_left (derivative_energy_sum S _ N f hf) (by positivity)
    _ ≤ _ := by by_cases hN : N=0 <;> simp [hN,energy,field]

theorem triple_sq_le {I : Type*} [Fintype I] (C : I → ℂ) (a b c : I → ℝ)
    (h : ∀ i, ‖C i‖ ≤ a i*b i*c i) : ‖∑ i,C i‖^2 ≤ (∑ i,(a i)^2)*(∑ i,(b i)^2)*(∑ i,(c i)^2) := by
  have h₁ : ‖∑ i,C i‖ ≤ ∑ i,a i*b i*c i := (norm_sum_le ..).trans (sum_le_sum fun i _ => h i)
  have h₂ : (∑ i, (a i*b i)^2) ≤ (∑ i,(a i)^2)*(∑ i,(b i)^2) := by
    rw [sum_mul]; simp_rw [mul_pow]; apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => (b j)^2) (fun j _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans ((sum_mul_sq_le_sq_mul_sq univ (fun i => a i*b i) c).trans
    (mul_le_mul_of_nonneg_right h₂ (sum_nonneg fun _ _ => sq_nonneg _)))

/-- Pointwise second moment: the three actual integer energies suffice. A bounded
partner contributes no *supremum of the target*. -/
theorem Row.plane_second_moment (R : Row) (S : Finset ℤ) (N B : ℕ) [NeZero N] [NeZero B]
    (D : ℝ) (hD : 0 ≤ D) (hP : D*N / (R.Q*(B:ℝ)) ≤ 1) (f g h : ℤ → ℂ)
    (hB : ∀ x : Row.Triple S, (R.qform x).natAbs < R.Q*B)
    (h₁ : ∀ x y : S, ((x:ℤ)-y).natAbs < R.s₁*B) (h₂ : ∀ x y : S, ((x:ℤ)-y).natAbs < R.s₂*B)
    (h₃ : ∀ x y : S, ((x:ℤ)-y).natAbs < R.s₃*B) :
    ‖(D:ℂ)/N^2 * R.planeSum S f g h‖^2 ≤
      ((B:ℝ)*R.s₁/N * energy S N f) * ((B:ℝ)*R.s₂/N * energy S N g) * ((B:ℝ)*R.s₃/N * energy S N h) := by
  have hsc : ‖(D:ℂ)*N/(R.Q*B)‖ ≤ 1 := by simpa only [norm_div,norm_mul,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hD] using hP
  rw [R.count_grid S N B D hB, norm_mul]
  apply (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hsc) 2).trans
  apply (triple_sq_le _ _ _ _ (fun t : ZMod B => R.norm_triangle_le
    (table S N R.s₁ R.e₁ f (grid t)) (table S N R.s₂ R.e₂ g (grid t)) (table S N R.s₃ R.e₃ h (grid t)))).trans_eq
  rw [grid_parseval _ _ _ _ _ _ h₁,grid_parseval _ _ _ _ _ _ h₂,grid_parseval _ _ _ _ _ _ h₃]; unfold energy; ring

end
end Erdos773.TriCRT
