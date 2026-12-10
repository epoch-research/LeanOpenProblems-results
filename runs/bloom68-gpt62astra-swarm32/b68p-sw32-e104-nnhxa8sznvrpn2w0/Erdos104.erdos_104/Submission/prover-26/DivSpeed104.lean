import Mathlib

/-! # Endpoint-local angular speed palettes from divisor bounds

For a lens pair let `h` be the ratio of its two unit phases; its squared split distance
is `D=2-h-1/h`. The squared logarithmic speed is then a separated relation, because
`δ h/h` is a linear function of `div(h)` and each coefficient of `div(h)` fits in
the sum of two endpoint-local boxes. No common pole support or genus bound is required.
-/

namespace Erdos104.DivSpeed
open Finset
noncomputable section

/-- Descend an additive homomorphism through the image of another one, then extend it
from the image to the entire target using divisibility of the coefficient group. -/
theorem extend_character {G A B : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
    [DivisibleBy B ℤ] (d : G →+ A) (l : G →+ B) (hl : d.ker ≤ l.ker) :
    ∃ L : A →+ B, ∀ g, L (d g) = l g := by
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible B).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift d) (QuotientAddGroup.kerLift_injective d)
    (QuotientAddGroup.lift d.ker l hl)
  exact ⟨L,fun g ↦ by simpa using DFunLike.congr_fun hL ((g : G) : G ⧸ d.ker)⟩

section Differential
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Logarithmic derivative on the multiplicative group, in additive notation. -/
def logarithmic (δ : Derivation k F F) : Additive Fˣ →+ F :=
  AddMonoidHom.mk' (fun u ↦ δ ((u.toMul : Fˣ) : F) / (u.toMul : F)) fun u v ↦ by
    simp only [toMul_add,Units.val_mul,δ.leibniz,smul_eq_mul]
    field_simp
    ring

@[simp] theorem logarithmic_ofMul (δ : Derivation k F F) (u : Fˣ) :
    logarithmic δ (.ofMul u) = δ (u : F) / (u : F) := rfl

/-- `D=2-h-h⁻¹` is the chord-square identity in split coordinates. -/
theorem square_speed (δ : Derivation k F F) {D h : F} (hu : h ≠ 0)
    (hlens : D = 2 - h - h⁻¹) :
    (δ D)^2 = (δ h / h)^2 * D * (D - 4) := by
  subst D
  have h₂ : δ (2 : F) = 0 := δ.map_natCast 2
  simp only [map_sub, h₂, zero_sub, δ.leibniz_inv, smul_eq_mul]
  field_simp
  ring

/-- The split-coordinate unit incidence law gives a phase ratio for any ordered pair
on a radius-one circle. -/
theorem chord_split {z₁ w₁ z₂ w₂ c d : F}
    (h₁ : (z₁-c)*(w₁-d) = 1) (h₂ : (z₂-c)*(w₂-d) = 1) :
    let h := (z₁-c)/(z₂-c)
    h ≠ 0 ∧ (z₁-z₂)*(w₁-w₂) = 2-h-h⁻¹ := by
  have h1 : z₁-c ≠ 0 := by intro hz; simp [hz] at h₁
  have h2 : z₂-c ≠ 0 := by intro hz; simp [hz] at h₂
  refine ⟨div_ne_zero h1 h2, ?_⟩
  have h3 : w₁-d = (z₁-c)⁻¹ := by field_simp; linear_combination h₁
  have h4 : w₂-d = (z₂-c)⁻¹ := by field_simp; linear_combination h₂
  rw [show w₁-w₂=(w₁-d)-(w₂-d) by ring, h3,h4]
  field_simp
  ring
end Differential

section Box
variable {V F : Type*} [AddCommGroup F]

/-- Cardinality of the possible logarithmic speeds contributed by one endpoint. -/
def palette (L : (V →₀ ℤ) →+ F) (b : V →₀ ℤ) : Finset F := by
  classical exact (Icc (-b) b).image L

def cost (b : V →₀ ℤ) : ℕ := ∑ v ∈ b.support, (b v).toNat

private theorem interval_growth (t : ℕ) : 2*t + 1 ≤ 3^t := by
  induction t with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem card_palette (L : (V →₀ ℤ) →+ F) (b : V →₀ ℤ) (hb : 0 ≤ b) :
    (palette L b).card ≤ 3^(cost b) := by
  classical
  calc
    _ ≤ (Icc (-b) b).card := card_image_le
    _ = ∏ v ∈ b.support, (Icc (-(b v)) (b v)).card := by
      rw [Finsupp.card_Icc,Finsupp.support_neg,union_self]; rfl
    _ ≤ ∏ v ∈ b.support, 3^(b v).toNat := by
      apply prod_le_prod' ; intro v _
      rw [Int.card_Icc]
      have := hb v
      change (0 : ℤ) ≤ b v at this
      exact (show (b v + 1 - -(b v)).toNat ≤ 2*(b v).toNat+1 by omega).trans (interval_growth _)
    _ = _ := prod_pow_eq_pow_sum _ _ _

/-- Integer Minkowski sum of two boxes; the two summands need not be principal divisors. -/
theorem split_box (L : (V →₀ ℤ) →+ F) {A B H : V →₀ ℤ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : -(A+B) ≤ H) (hu : H ≤ A+B) :
    ∃ a ∈ palette L A, ∃ b ∈ palette L B, a+b=L H := by
  classical
  let X := (-A) ⊔ (H ⊓ A)
  have h₁ : -A ≤ X := le_sup_left
  have h₂ : X ≤ A := sup_le (neg_nonpos.mpr ha |>.trans ha) inf_le_right
  have h₃ : -B ≤ H-X := by
    intro v
    have hd' := hd v; have hu' := hu v; have hb' := hb v
    change -(A v + B v) ≤ H v at hd'; change H v ≤ A v+B v at hu'; change 0 ≤ B v at hb'
    change -(B v) ≤ H v - max (-(A v)) (min (H v) (A v)); omega
  have h₄ : H-X ≤ B := by
    intro v
    have hu' := hu v; have hb' := hb v
    change H v ≤ A v+B v at hu'; change 0 ≤ B v at hb'
    change H v - max (-(A v)) (min (H v) (A v)) ≤ B v; omega
  refine ⟨L X, mem_image.mpr ⟨X,mem_Icc.mpr ⟨h₁,h₂⟩,rfl⟩,
    L (H-X), mem_image.mpr ⟨_,mem_Icc.mpr ⟨h₃,h₄⟩,rfl⟩, ?_⟩
  rw [map_sub]; abel
end Box

/-- Main abstract divisor-to-speed conversion. The inputs needed from function fields:
`div` is the principal divisor, its kernel consists of constants (hence killed by `δ`),
and the pole data `b i` bound the positive AND negative coefficients of the angular
divisors of lenses incident to endpoints `i,j`. The same palette at endpoint `i` works
simultaneously for every lens and every potential partner `j`. -/
theorem exists_palettes {k F V I : Type*} [Field k] [Field F] [CharZero F] [Algebra k F]
    (δ : Derivation k F F) (div : Additive Fˣ →+ (V →₀ ℤ))
    (hker : ∀ u : Fˣ, div (.ofMul u) = 0 → δ (u : F) = 0)
    (b : I → V →₀ ℤ) (hb : ∀ i, 0 ≤ b i) :
    ∃ S : I → Finset F, (∀ i, (S i).card ≤ 3^(cost (b i))) ∧
      ∀ i j (u : Fˣ) (D : F), D=2-(u:F)-(u:F)⁻¹ →
        -(b i+b j) ≤ div (.ofMul u) → div (.ofMul u) ≤ b i+b j →
        ∃ x ∈ S i, ∃ y ∈ S j, (δ D)^2 = (x+y)^2 * D * (D-4) := by
  have hker' : div.ker ≤ (logarithmic δ).ker := by
    intro u hu
    change δ (u.toMul : F) / (u.toMul : F) = 0
    rw [hker u.toMul hu, zero_div]
  obtain ⟨L,hL⟩ := extend_character div (logarithmic δ) hker'
  refine ⟨fun i ↦ palette L (b i),fun i ↦ card_palette L (b i) (hb i), ?_⟩
  intro i j u D hD hd hu
  obtain ⟨a,ha,v,hv,e⟩ := split_box L (ha := hb i) (hb := hb j) hd hu
  exact ⟨a,ha,v,hv,by rw [e,hL]; exact square_speed δ (Units.ne_zero u) hD⟩

end
end Erdos104.DivSpeed
