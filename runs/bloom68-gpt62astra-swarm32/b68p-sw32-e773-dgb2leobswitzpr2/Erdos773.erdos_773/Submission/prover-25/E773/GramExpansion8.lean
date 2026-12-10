import Submission.E773.Defs

/-! Exact physical box identities for the Gram form. The gates are part of the
atoms, not of the summation domain: the slot coordinates may leave either box. -/

namespace E773.GramExpansion8
noncomputable section
open scoped BigOperators ComplexConjugate

/-- Tensor of two scalar chirps, extended by complex zero off the positive square. -/
def atom (N : ℕ) (α c β γ : T) (z : Ang) : ℂ :=
  if z.1 ∈ pos N ∧ z.2 ∈ pos N then chirp α β z.1 * chirp c γ z.2 else 0

/-- Signed-angle physical pairing. The second planar argument, in slots 2 and 3,
is conjugated. The physical normalization is `D a / N²`. -/
def raw (N : ℕ) (a : Ang) (F G : Ang → ℂ) : ℂ :=
  ((D a : ℂ) / (N : ℂ)^2) * ∑ x ∈ box N, ∑ y ∈ box N,
    F (L₁ a (x,y), L₄ a (x,y)) * conj (G (L₂ a (x,y), L₃ a (x,y)))

/-- The complex box sum divided by `N²`, not by the cardinality of the box. -/
def atomMean (N : ℕ) (F : Ang → ℂ) : ℂ :=
  (1 / (N : ℂ)^2) * ∑ x ∈ box N, ∑ y ∈ box N, F (x,y)

private lemma scaled_box_sum {ι : Type*} [Fintype ι] (N : ℕ) (C : ℂ)
    (w : ι → ℂ) (F : ι → Ang → ℂ) :
    C * (∑ x ∈ box N, ∑ y ∈ box N, ∑ i, w i * F i (x,y)) =
    ∑ i, w i * (C * ∑ x ∈ box N, ∑ y ∈ box N, F i (x,y)) := by
  calc
    _ = C * (∑ i, ∑ x ∈ box N, ∑ y ∈ box N, w i * F i (x,y)) := by
      congr 1
      calc
        _ = ∑ x ∈ box N, ∑ i, ∑ y ∈ box N, w i * F i (x,y) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum, mul_left_comm]

/-- Exact sesquilinear expansion, allowing different finite families on the two sides. -/
theorem raw_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (N : ℕ) (a : Ang)
    (w : ι → ℂ) (v : κ → ℂ) (F : ι → Ang → ℂ) (G : κ → Ang → ℂ) :
    raw N a (fun z => ∑ i, w i * F i z) (fun z => ∑ j, v j * G j z) =
    ∑ i, ∑ j, w i * conj (v j) * raw N a (F i) (G j) := by
  have hp (s t : Ang) : (∑ i, w i * F i s) * conj (∑ j, v j * G j t) =
      ∑ p : ι × κ, (w p.1 * conj (v p.2)) * (F p.1 s * conj (G p.2 t)) := by
    simp only [Fintype.sum_prod_type, map_sum, map_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [raw, hp]
  simpa only [Fintype.sum_prod_type] using
    (scaled_box_sum N ((D a : ℂ) / (N : ℂ)^2) (fun p : ι × κ => w p.1 * conj (v p.2))
      (fun p z => F p.1 (L₁ a z, L₄ a z) * conj (G p.2 (L₂ a z, L₃ a z))))

/-- Exact linearity with the physical `1/N²` normalization. -/
theorem atomMean_sum {ι : Type*} [Fintype ι] (N : ℕ) (w : ι → ℂ) (F : ι → Ang → ℂ) :
    atomMean N (fun z => ∑ i, w i * F i z) = ∑ i, w i * atomMean N (F i) :=
  scaled_box_sum N (1 / (N : ℂ)^2) w F

/-- Bridge to the four real slots, without a sign or support restriction. -/
theorem raw_eq_form_four (N : ℕ) (a : Ang) (f₁ f₂ f₃ f₄ : RF) :
    raw N a (fun z => ((f₁ z.1 * f₄ z.2 : ℝ) : ℂ))
      (fun z => ((f₂ z.1 * f₃ z.2 : ℝ) : ℂ)) = (form N a f₁ f₂ f₃ f₄ : ℂ) := by
  simp [raw, form, mul_left_comm, mul_comm]

/-- In particular the physical Gram form pairs the *same* real tensor with itself. -/
theorem raw_eq_form (N : ℕ) (a : Ang) (g h : RF) :
    raw N a (fun z => ((g z.1 * h z.2 : ℝ) : ℂ))
      (fun z => ((g z.1 * h z.2 : ℝ) : ℂ)) = (form N a g g h h : ℂ) :=
  raw_eq_form_four N a g g h h

/-- The planar mean of a real tensor is exactly the product of its physical means. -/
theorem atomMean_eq_mean_mul (N : ℕ) (g h : RF) :
    atomMean N (fun z => ((g z.1 * h z.2 : ℝ) : ℂ)) = ((mean N g * mean N h : ℝ) : ℂ) := by
  unfold atomMean mean
  push_cast
  have hsum : (∑ x ∈ box N, ∑ y ∈ box N, (g x : ℂ) * (h y : ℂ)) =
      (∑ x ∈ box N, (g x : ℂ)) * (∑ y ∈ box N, (h y : ℂ)) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [hsum]
  simp only [div_eq_mul_inv, ← inv_pow, one_mul]
  ring

/-- Changing sign of the second spin component swaps slots 1 and 2, and slots 3 and 4. -/
theorem form_neg_snd (N : ℕ) (d s : ℤ) (g h : RF) :
    form N (d,-s) g g h h = form N (d,s) g g h h := by
  simp [form, D, L₁, L₂, L₃, L₄, sub_eq_add_neg, mul_left_comm, mul_comm]

theorem form_abs_snd (N : ℕ) (d s : ℤ) (g h : RF) :
    form N (d,|s|) g g h h = form N (d,s) g g h h := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs, form_neg_snd]

/-- One finite family for all points, all signed angles, and the product of means.
No positive lower bound on `N` or on the lengths of the Cheap expansions is used. -/
theorem exists_expansion {N : ℕ} {g h : RF} {B₁ B₂ : ℝ}
    (hgs : supp (pos N) g) (hhs : supp (pos N) h)
    (hgc : Cheap N g B₁) (hhc : Cheap N h B₂) :
    ∃ (n : ℕ) (w : Fin n → ℂ) (α c β γ : Fin n → T),
      (∑ i, ‖w i‖) ≤ B₁ * B₂ ∧
      (∀ z : Ang, ((g z.1 * h z.2 : ℝ) : ℂ) =
        ∑ i, w i * atom N (α i) (c i) (β i) (γ i) z) ∧
      (∀ a : Ang, (form N a g g h h : ℂ) =
        ∑ i, ∑ j, w i * conj (w j) *
          raw N a (atom N (α i) (c i) (β i) (γ i)) (atom N (α j) (c j) (β j) (γ j))) ∧
      ((mean N g * mean N h : ℝ) : ℂ) =
        ∑ i, w i * atomMean N (atom N (α i) (c i) (β i) (γ i)) := by
  obtain ⟨k, u, A, B, hu, hg⟩ := hgc
  obtain ⟨l, v, C, H, hv, hh⟩ := hhc
  let p : Fin (k*l) ≃ Fin k × Fin l := finProdFinEquiv.symm
  let w (i : Fin (k*l)) := u (p i).1 * v (p i).2
  let F (ij : Fin k × Fin l) := atom N (A ij.1) (C ij.2) (B ij.1) (H ij.2)
  have cost : (∑ i, ‖w i‖) ≤ B₁ * B₂ := calc
    _ = ∑ ij : Fin k × Fin l, ‖u ij.1 * v ij.2‖ := p.sum_comp (fun ij => ‖u ij.1 * v ij.2‖)
    _ = (∑ i, ‖u i‖) * (∑ j, ‖v j‖) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [norm_mul, Finset.mul_sum]
    _ ≤ _ := mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hu)
  have hp (z : Ang) : ((g z.1 * h z.2 : ℝ) : ℂ) =
      ∑ i, w i * F (p i) z := by
    calc
      _ = ∑ ij : Fin k × Fin l, (u ij.1 * v ij.2) * F ij z := by
        by_cases hz : z.1 ∈ pos N ∧ z.2 ∈ pos N
        · simp only [Complex.ofReal_mul, hg _ hz.1, hh _ hz.2, Fintype.sum_prod_type,
            F, atom, if_pos hz, Finset.sum_mul]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · have hzero : g z.1 * h z.2 = 0 := by
            by_cases hx : z.1 ∈ pos N
            · rw [hhs z.2 (fun hy => hz ⟨hx, hy⟩), mul_zero]
            · rw [hgs z.1 hx, zero_mul]
          simp [F, atom, hz, hzero]
      _ = _ := (p.sum_comp (fun ij => (u ij.1 * v ij.2) * F ij z)).symm
  refine ⟨k*l, w, fun i => A (p i).1, fun i => C (p i).2,
    fun i => B (p i).1, fun i => H (p i).2, cost, hp, ?_, ?_⟩
  · intro a
    rw [← raw_eq_form N a g h, funext hp]
    exact raw_sum N a w w (fun i => F (p i)) (fun i => F (p i))
  · rw [← atomMean_eq_mean_mul N g h, funext hp]
    exact atomMean_sum N w (fun i => F (p i))

/-- Average the signed-angle identity returned by `exists_expansion`, keeping the
same coefficients. Take `S` to be the actual angle set and `angle := id`, or average
over labels with signed spins. The denominator is `S.card`, exactly as in `avg`. -/
theorem avg_form_sum {ι κ : Type*} [Fintype ι] {N : ℕ} {g h : RF}
    {w : ι → ℂ} {F : ι → Ang → ℂ} (S : Finset κ) (angle : κ → Ang)
    (hf : ∀ a, (form N a g g h h : ℂ) = ∑ i, ∑ j, w i * conj (w j) * raw N a (F i) (F j)) :
    ((avg S fun b => form N (angle b) g g h h : ℝ) : ℂ) =
      ∑ i, ∑ j, w i * conj (w j) * ((∑ b ∈ S, raw N (angle b) (F i) (F j)) / (S.card : ℂ)) := by
  simp only [avg, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sum, hf]
  calc
    _ = (∑ i, ∑ j, ∑ b ∈ S, w i * conj (w j) * raw N (angle b) (F i) (F j)) /
        (S.card : ℂ) := by
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [Finset.sum_div, Finset.mul_sum, mul_div_assoc]

end
end E773.GramExpansion8
