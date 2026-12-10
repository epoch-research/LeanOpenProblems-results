import Submission.E773.GramSelection
import Submission.E773.WeylSlice
import Submission.E773.WeylMeasure22
import Submission.E773.GramGate22

/-!
# Selection by the physical mean on the positive square

The scalar mean is the actual sum of `E773.chirp` on `pos N`, divided by `N`.
We use the proved interval law at `X = N`, `K = M`, without changing the
character or the sign of either coefficient. The physical planar atom is zero
off the positive square, and its box sum is divided by `N²`, not by the size of
its support or the size of `box N ×ˢ box N`.

`boxPair_eq_gateInteraction` identifies the raw box pairing with the character
on the four-slot gate. `tensorList` retains both the product weights and the
multiplicities of prescribed scalar expansions. The atom and mean definitions
agree definitionally with those in the separate `GramExpansion8` module.
-/

namespace E773.GramPhys22
noncomputable section

open GramElim
open scoped BigOperators ComplexConjugate

/-- The unconjugated scalar chirp mean on `[1,N]`. -/
def scalarMean (N : ℕ) (α β : T) : ℂ := (∑ n ∈ pos N, chirp α β n) / (N : ℂ)

/-- This also covers `N = 0`: that mean is zero. -/
theorem norm_scalarMean_le_one (N : ℕ) (α β : T) : ‖scalarMean N α β‖ ≤ 1 := by
  rw [scalarMean, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mpr
  calc
    _ ≤ ∑ n ∈ pos N, ‖chirp α β n‖ := norm_sum_le ..
    _ = _ := by simp [chirp, e, Circle.norm_coe, pos, Int.card_Icc]

/-- The scalar major arcs at the selection scale. `scalarMaj_of_mean_of_intervalLaw`
identifies the real exponential with `e`, applies the interval estimate to
`[1,N]`, and descends the integer near-witnesses to the torus. -/
theorem scalarMean_major {M N : ℕ} {α β : T} (hM : 8 ≤ M) (hN : M ^ 24 ≤ N)
    (hh : 1 / (M : ℝ) < ‖scalarMean N α β‖) :
    Maj (M ^ 4) ((M : ℝ) ^ 13 / (N : ℝ) ^ 2) α ∧ Maj (M ^ 4) ((M : ℝ) ^ 16 / N) β :=
  scalarMaj_of_mean_of_intervalLaw Weyl25.intervalLaw hM
    ((Nat.pow_le_pow_right (by omega : 0 < M) (by decide : 8 ≤ 24)).trans hN) hh.le

/-- The planar chirp in physical coordinates, before restriction to the support. -/
def planarValue (p : PlanarAtom) (z : Ang) : ℂ := chirp p.α p.β z.1 * chirp p.c p.γ z.2

theorem planarValue_eq_e (p : PlanarAtom) (z : Ang) :
    planarValue p z = e ((z.1 ^ 2 • p.α + z.1 • p.β) + (z.2 ^ 2 • p.c + z.2 • p.γ)) := by
  simp only [planarValue, chirp, e, AddChar.map_add_eq_mul, Circle.coe_mul]

/-- Extended by zero, since a `Cheap` expansion only represents its input on `pos N`. -/
def posAtom (N : ℕ) (p : PlanarAtom) (z : Ang) : ℂ :=
  if z.1 ∈ pos N ∧ z.2 ∈ pos N then planarValue p z else 0

/-- The actual box mean of the supported atom, with the physical `1/N²` normalization. -/
def planarMean (N : ℕ) (p : PlanarAtom) : ℂ :=
  (1 / (N : ℂ) ^ 2) * ∑ x ∈ box N, ∑ y ∈ box N, posAtom N p (x, y)

/-- Restrict the box sum to the support without changing the normalization. -/
theorem planarMean_eq_pos (N : ℕ) (p : PlanarAtom) :
    planarMean N p = (∑ x ∈ pos N, ∑ y ∈ pos N, planarValue p (x, y)) / (N : ℂ) ^ 2 := by
  have hs : pos N ⊆ box N := by
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
  have hsum : ∑ z ∈ box N ×ˢ box N, posAtom N p z = ∑ z ∈ pos N ×ˢ pos N, planarValue p z := by
    have h := Finset.sum_ite_mem (box N ×ˢ box N) (pos N ×ˢ pos N) (planarValue p)
    rw [Finset.inter_eq_right.mpr (Finset.product_subset_product hs hs)] at h
    simpa only [posAtom, Finset.mem_product] using h
  rw [planarMean, ← Finset.sum_product (box N) (box N) (posAtom N p), hsum, Finset.sum_product]
  rw [one_div, div_eq_inv_mul]

/-- In particular this is also the positive-square sum of a single canonical character. -/
theorem planarMean_eq_e (N : ℕ) (p : PlanarAtom) :
    planarMean N p = (∑ z ∈ pos N ×ˢ pos N,
      e ((z.1 ^ 2 • p.α + z.1 • p.β) + (z.2 ^ 2 • p.c + z.2 • p.γ))) / (N : ℂ) ^ 2 := by
  rw [planarMean_eq_pos, Finset.sum_product]
  simp only [planarValue_eq_e]

/-- Neither scalar factor is conjugated. No positivity hypothesis on `N` is needed. -/
theorem planarMean_factor (N : ℕ) (p : PlanarAtom) :
    planarMean N p = scalarMean N p.α p.β * scalarMean N p.c p.γ := by
  rw [planarMean_eq_pos, scalarMean, scalarMean, div_mul_div_comm, ← pow_two, Finset.sum_mul_sum]
  rfl

theorem norm_planarMean_le_one (N : ℕ) (p : PlanarAtom) : ‖planarMean N p‖ ≤ 1 := by
  rw [planarMean_factor, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_scalarMean_le_one N p.c p.γ)).trans
    (norm_scalarMean_le_one N p.α p.β)

/-- A failed selection test makes the *physical* box mean small. Combining the
quadratic tests for `α` and `c` costs the product of denominators and the sum of
radii, as in `GramElim.ineligible_mean`. The linear tests incur no such loss. -/
theorem planarMean_ineligible {M N : ℕ} {p : PlanarAtom} (hM : 8 ≤ M) (hN : M ^ 24 ≤ N)
    (hn : ¬Eligible (M ^ 220) (M ^ 220) ((M : ℝ) ^ 220 / (N : ℝ) ^ 2) ((M : ℝ) ^ 220 / N) p) :
    ‖planarMean N p‖ ≤ 1 / (M : ℝ) := by
  have hM₀ : 0 < M := by omega
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  rw [planarMean_factor]
  apply ineligible_mean p (norm_scalarMean_le_one ..) (norm_scalarMean_le_one ..)
    (scalarMean_major hM hN) (scalarMean_major hM hN) _ _ _ _ hn
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hM₀ (by decide)
  · exact Nat.pow_le_pow_right hM₀ (by decide)
  · rw [← add_div, ← two_mul]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc 2 * (M : ℝ) ^ 13 ≤ M * (M : ℝ) ^ 13 := by
           gcongr; exact_mod_cast (show 2 ≤ M by omega)
         _ = (M : ℝ) ^ 14 := by ring
         _ ≤ _ := pow_le_pow_right₀ hM₁ (by decide)
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hM₁ (by decide)) (Nat.cast_nonneg _)

private theorem meanScale_of_pow {M N : ℕ} (hM : 64 ≤ M) (hN : N = M ^ 50000) : M ^ 24 ≤ N := by
  rw [hN]
  exact pow_le_pow_right' ((by decide : 1 ≤ 64).trans hM) (by decide : 24 ≤ 50000)

/-- Direct scalar inverse at the Gram parameters. -/
theorem scalarMean_major_pow {M N : ℕ} {α β : T} (hM : 64 ≤ M) (hN : N = M ^ 50000)
    (hh : 1 / (M : ℝ) < ‖scalarMean N α β‖) :
    Maj (M ^ 4) ((M : ℝ) ^ 13 / (N : ℝ) ^ 2) α ∧ Maj (M ^ 4) ((M : ℝ) ^ 16 / N) β :=
  scalarMean_major ((by decide : 8 ≤ 64).trans hM) (meanScale_of_pow hM hN) hh

/-- Direct planar estimate at the Gram parameters. -/
theorem planarMean_ineligible_pow {M N : ℕ} {p : PlanarAtom} (hM : 64 ≤ M) (hN : N = M ^ 50000)
    (hn : ¬Eligible (M ^ 220) (M ^ 220) ((M : ℝ) ^ 220 / (N : ℝ) ^ 2) ((M : ℝ) ^ 220 / N) p) :
    ‖planarMean N p‖ ≤ 1 / (M : ℝ) :=
  planarMean_ineligible ((by decide : 8 ≤ 64).trans hM) (meanScale_of_pow hM hN) hn

/-- The same physical singleton estimate if the free radial coefficient `p.c`
is not major. This case can occur even for an eligible atom. -/
theorem planarMean_radial_minor {M N : ℕ} {p : PlanarAtom} (hM : 8 ≤ M) (hN : M ^ 24 ≤ N)
    (hc : ¬Maj (M ^ 3000) ((M : ℝ) ^ 3000 / (N : ℝ) ^ 2) p.c) :
    ‖planarMean N p‖ ≤ 1 / (M : ℝ) := by
  by_contra! hh
  rw [planarMean_factor, norm_mul] at hh
  have hy := hh.trans_le (mul_le_of_le_one_left (norm_nonneg _) (norm_scalarMean_le_one N p.α p.β))
  have h₁ : 1 ≤ M := by omega
  exact hc ((scalarMean_major hM hN hy).1.mono (pow_le_pow_right' h₁ (by decide))
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.mpr h₁) (by decide)) (sq_nonneg _)))

/-- Atomic physical interaction in the signed frame: the character on the
four-slot gate, with the original normalization `D ori / N²`. -/
def gateInteraction (N : ℕ) (ori : Ang) (p p' : PlanarAtom) : ℂ :=
  ((D ori : ℂ) / (N : ℂ) ^ 2) * ∑ w ∈ gate N ori, e (phase ori w p p')

/-- Convert an entry of a supported finite expansion to an actual four-gate
interaction. Notice the conjugate on the `(L₂,L₃)` atom, not the `(L₁,L₄)` atom. -/
theorem boxPair_eq_gateInteraction (N : ℕ) (ori : Ang) (p p' : PlanarAtom) :
    ((D ori : ℂ) / (N : ℂ) ^ 2) * ∑ x ∈ box N, ∑ y ∈ box N,
      posAtom N p (L₁ ori (x,y), L₄ ori (x,y)) * conj (posAtom N p' (L₂ ori (x,y), L₃ ori (x,y))) =
      gateInteraction N ori p p' := by
  rw [gateInteraction, gate, Finset.sum_filter, Finset.sum_product]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  let w : Ang := (x,y)
  change posAtom N p (L₁ ori w, L₄ ori w) * conj (posAtom N p' (L₂ ori w, L₃ ori w)) =
    if L₁ ori w ∈ pos N ∧ L₂ ori w ∈ pos N ∧ L₃ ori w ∈ pos N ∧ L₄ ori w ∈ pos N then
      e (phase ori w p p') else 0
  by_cases hall : L₁ ori w ∈ pos N ∧ L₂ ori w ∈ pos N ∧ L₃ ori w ∈ pos N ∧ L₄ ori w ∈ pos N
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hall
    simp only [posAtom, h₁, h₂, h₃, h₄, and_self, if_true, planarValue_eq_e, phase, sub_eq_add_neg,
      e, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  · rw [if_neg hall]
    by_cases hleft : L₁ ori w ∈ pos N ∧ L₄ ori w ∈ pos N
    · have hright : ¬(L₂ ori w ∈ pos N ∧ L₃ ori w ∈ pos N) :=
        fun h => hall ⟨hleft.1, h.1, h.2, hleft.2⟩
      simp [posAtom, hright]
    · simp [posAtom, hleft]

/-- Tensor any two *prescribed* scalar expansions as a list. Each entry is
`(u i * v j, ⟨α i, c j, β i, γ j⟩)`; equal atoms are not silently identified. -/
def tensorList {k l : ℕ} (u : Fin k → ℂ) (α β : Fin k → T) (v : Fin l → ℂ) (c γ : Fin l → T) :
    List (ℂ × PlanarAtom) :=
  (List.ofFn fun i => List.ofFn fun j => (u i * v j, (⟨α i, c j, β i, γ j⟩ : PlanarAtom))).flatten

/-- Eliminating the list uses the original scalar indices, including repeats. -/
theorem tensorList_sum {A : Type*} [AddCommMonoid A] {k l : ℕ} (u : Fin k → ℂ) (α β : Fin k → T)
    (v : Fin l → ℂ) (c γ : Fin l → T) (F : ℂ × PlanarAtom → A) :
    ((tensorList u α β v c γ).map F).sum = ∑ i, ∑ j, F (u i * v j, ⟨α i, c j, β i, γ j⟩) := by
  simp only [tensorList, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

/-- Exact cost (so two `K`-bounded certificates cost at most `K²`). -/
theorem tensorList_cost {k l : ℕ} (u : Fin k → ℂ) (α β : Fin k → T) (v : Fin l → ℂ)
    (c γ : Fin l → T) :
    ((tensorList u α β v c γ).map fun t => ‖t.1‖).sum = (∑ i, ‖u i‖) * ∑ j, ‖v j‖ := by
  rw [tensorList_sum, Finset.sum_mul_sum]
  simp only [norm_mul]

/-- Evaluate the list as a supported tensor on an arbitrary integer pair. -/
theorem tensorList_eval (N : ℕ) {k l : ℕ} (u : Fin k → ℂ) (α β : Fin k → T) (v : Fin l → ℂ)
    (c γ : Fin l → T) (z : Ang) :
    ((tensorList u α β v c γ).map fun t => t.1 * posAtom N t.2 z).sum =
      if z.1 ∈ pos N ∧ z.2 ∈ pos N then
        (∑ i, u i * chirp (α i) (β i) z.1) * ∑ j, v j * chirp (c j) (γ j) z.2 else 0 := by
  rw [tensorList_sum]
  by_cases hz : z.1 ∈ pos N ∧ z.2 ∈ pos N
  · simp only [posAtom, hz, and_self, if_true, planarValue, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp [posAtom, hz]

/-- With physical support, two Cheap certificates give one weighted list that
represents the tensor *everywhere*, not just where the scalar expansions hold. -/
theorem cheapTensorList {N : ℕ} {g h : RF} {K : ℝ} (sg : supp (pos N) g) (sh : supp (pos N) h)
    (cg : Cheap N g K) (ch : Cheap N h K) :
    ∃ L : List (ℂ × PlanarAtom), (L.map fun t => ‖t.1‖).sum ≤ K ^ 2 ∧
      ∀ z : Ang, ((g z.1 * h z.2 : ℝ) : ℂ) = (L.map fun t => t.1 * posAtom N t.2 z).sum := by
  obtain ⟨_, u, α, β, hu, hg⟩ := cg
  obtain ⟨_, v, c, γ, hv, hh⟩ := ch
  refine ⟨tensorList u α β v c γ, ?_, fun z => ?_⟩
  · rw [tensorList_cost, pow_two]
    exact mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hu)
  · rw [tensorList_eval, Complex.ofReal_mul]
    by_cases hx : z.1 ∈ pos N
    · by_cases hy : z.2 ∈ pos N
      · rw [if_pos ⟨hx, hy⟩, hg _ hx, hh _ hy]
      · simp [hy, sh z.2 hy]
    · simp [hx, sg z.1 hx]

end
end E773.GramPhys22
