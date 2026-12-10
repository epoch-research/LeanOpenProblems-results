import Submission.E713.ShadowAverage

/-! # Directed row groups and their uniform transition kernel -/
namespace E713.Shadow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℝ}

structure Rows (G : SimpleGraph V) (r : ℝ) where
  bag : V → V → Finset V
  group : ∀ x y h, h ∈ bag x y → bag x h = bag x y
  self : ∀ x y h, h ∈ bag x y → y ∈ bag x y
  big : ∀ x y, y ∈ bag x y → r ≤ ((bag x y).card : ℝ)
  wit : V → V → Fin 2 → V
  sep : ∀ x y, y ∈ bag x y → Function.Injective (wit x y)
  left : ∀ x y, y ∈ bag x y → ∀ i, G.Adj (wit x y i) x
  right : ∀ x y h, h ∈ bag x y → ∀ i, G.Adj (wit x y i) h

namespace Rows
variable (R : Rows G r)
abbrev arc (x y : V) := y ∈ R.bag x y
def coupled (x y : V) := R.arc x y ∧ R.arc y x
def density := av fun x ↦ av fun y ↦ bit (R.coupled x y)

/-- Density with respect to a uniform next state (or a uniform next root).
An unavailable row group is a killed move, not a renormalization. -/
def K (h x y : V) : ℝ := bit (h ∈ R.bag x y) * (size V / (R.bag x y).card)
lemma K_nn (h x y : V) : 0 ≤ R.K h x y := mul_nonneg (bit_nn _) (by positivity)
lemma K_swap (h x y : V) : R.K h x y = R.K y x h := by
  unfold K
  by_cases hh : h ∈ R.bag x y
  · rw [R.group _ _ _ hh]; simp [bit,hh,R.self _ _ _ hh]
  · have hy : y ∉ R.bag x h := fun hy ↦ hh (R.group _ _ _ hy ▸ R.self _ _ _ hy)
    simp [bit,hh,hy]
lemma K_cap (hr : 0 < r) (h x y : V) : R.K h x y ≤ size V / r := by
  by_cases hh : h ∈ R.bag x y
  · simp only [K,bit,if_pos hh,one_mul]; gcongr; exact R.big _ _ (R.self _ _ _ hh)
  · simp [K,bit,hh]; positivity
lemma row_mass (h x : V) : av (R.K h x) ≤ 1 := by
  change av (fun y ↦ R.K h x y) ≤ 1
  simp_rw [R.K_swap h x]; simp only [K,av_mul,av_mem]
  by_cases he : (R.bag x h).card = 0
  · simp [he]
  · have hn : 0 < size V := by letI : Nonempty V := ⟨x⟩; exact size_pos V
    field_simp
    exact le_rfl

/-- At fixed states, forbidding at most half the large group loses at most a
factor of two in the mass of this root choice. -/
lemma fresh_mass (x y : V) (ha : R.arc x y) (s : Finset V) (hs : 2*(s.card : ℝ) ≤ r) :
    1/2 ≤ av (fun h ↦ R.K h x y * bit (h ∉ s)) := by
  let F := R.bag x y
  have hn : 0 < size V := by letI : Nonempty V := ⟨x⟩; exact size_pos V
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_,ha⟩
  have he (h : V) : R.K h x y * bit (h ∉ s) = bit (h ∈ F \ s) * (size V / F.card) := by
    by_cases h₁ : h ∈ F <;> by_cases h₂ : h ∈ s <;> simp [K,← show F = R.bag x y from rfl,bit,h₁,h₂]
  simp_rw [he]; rw [av_mul,av_mem]; field_simp
  have hl : (F.card : ℝ) ≤ (F \ s).card + (s.card : ℝ) := by exact_mod_cast (card_le_card_sdiff_add_card (s := F) (t := s))
  have hb := R.big _ _ ha; change r ≤ (F.card : ℝ) at hb
  linarith only [hl,hs,hb]
end Rows
end
end E713.Shadow
