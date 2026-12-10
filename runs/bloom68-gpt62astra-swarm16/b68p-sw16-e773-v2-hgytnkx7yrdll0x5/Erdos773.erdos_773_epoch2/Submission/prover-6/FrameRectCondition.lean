import Submission.FrameLag
import Submission.LagCongruence773

/-! # Conditioning four actual independent triples on their four short rows

The conditional supports and weights may vary arbitrarily with the short row.
Nothing here divides by the mass of a row or conditions on a rectangle. -/

noncomputable section
namespace Erdos773.FrameRectGood
open Finset FrameLag
open scoped BigOperators

private theorem sum_triples {V : Type*} [AddCommMonoid V] (U : Finset Row)
    (A : Row → Finset ℤ) (f : Triple → V) :
    ∑ x ∈ triplesOf U A, f x = ∑ u ∈ U, ∑ a ∈ A u, f (u.1,u.2,a) := by
  unfold triplesOf; rw [sum_map, sum_sigma]; rfl

/-- Finite Fubini on the *original* four triples. Valid for any observable, including a
complex one; the last four domains are the four specified rows' conditional supports. -/
theorem sum_four_triplesOf {V : Type*} [AddCommMonoid V] (U : Finset Row) (A : Row → Finset ℤ)
    (f : Triple → Triple → Triple → Triple → V) :
    (∑ x ∈ triplesOf U A, ∑ y ∈ triplesOf U A, ∑ z ∈ triplesOf U A, ∑ t ∈ triplesOf U A,
      f x y z t) =
    ∑ u ∈ U, ∑ v ∈ U, ∑ w ∈ U, ∑ r ∈ U,
      ∑ a ∈ A u, ∑ b ∈ A v, ∑ c ∈ A w, ∑ d ∈ A r,
        f (u.1,u.2,a) (v.1,v.2,b) (w.1,w.2,c) (r.1,r.2,d) := by
  simp_rw [sum_triples]
  apply sum_congr rfl; intro u _
  rw [sum_comm (s := A u) (t := U)]
  apply sum_congr rfl; intro v _
  simp_rw [sum_comm (s := A v) (t := U)]
  rw [sum_comm (s := A u) (t := U)]
  apply sum_congr rfl; intro w _
  simp_rw [sum_comm (s := A w) (t := U), sum_comm (s := A v) (t := U)]
  rw [sum_comm (s := A u) (t := U)]

/-- Zero extension to a common counting box. Off the true support `q` is unrestricted. -/
def masked (S : Finset ℤ) (q : ℤ → ℝ) (a : ℤ) : ℝ := if a ∈ S then q a else 0

/-- Unnormalized conditional mass on four (possibly different) finite supports. -/
def condRect (S₁ S₂ S₃ S₄ : Finset ℤ) (e₁ e₂ e₃ e₄ : ℤ) (q₁ q₂ q₃ q₄ : ℤ → ℝ) : ℝ :=
  ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ c ∈ S₃, ∑ d ∈ S₄,
    if e₁*a + e₄*d = e₂*b + e₃*c then q₁ a * q₂ b * q₃ c * q₄ d else 0

/-- Exact identification with the integer (not just modular) event counted in #226. -/
theorem condRect_eq_eventMass {S₁ S₂ S₃ S₄ : Finset ℤ} {H : ℕ}
    (h₁ : S₁ ⊆ LagCongruence.box H) (h₂ : S₂ ⊆ LagCongruence.box H)
    (h₃ : S₃ ⊆ LagCongruence.box H) (h₄ : S₄ ⊆ LagCongruence.box H)
    (e₁ e₂ e₃ e₄ : ℤ) (q₁ q₂ q₃ q₄ : ℤ → ℝ) :
    condRect S₁ S₂ S₃ S₄ e₁ e₂ e₃ e₄ q₁ q₂ q₃ q₄ =
      LagCongruence.eventMass H e₁ e₂ e₃ e₄ (masked S₁ q₁) (masked S₂ q₂)
        (masked S₃ q₃) (masked S₄ q₄) := by
  let S := S₁ ×ˢ (S₂ ×ˢ (S₃ ×ˢ S₄))
  let I := LagCongruence.box H
  let Z := I ×ˢ (I ×ˢ (I ×ˢ I))
  let f (v : ℤ × ℤ × ℤ × ℤ) := if e₁*v.1 + e₄*v.2.2.2 = e₂*v.2.1 + e₃*v.2.2.1 then
    q₁ v.1 * q₂ v.2.1 * q₃ v.2.2.1 * q₄ v.2.2.2 else 0
  have hsub : S ⊆ Z := product_subset_product h₁ (product_subset_product h₂ (product_subset_product h₃ h₄))
  calc
    _ = ∑ v ∈ S, f v := by simp only [condRect, S, f, sum_product]
    _ = ∑ v ∈ Z with v ∈ S, f v := by rw [filter_mem_eq_inter, inter_eq_right.mpr hsub]
    _ = _ := by
      simp only [LagCongruence.eventMass, LagCongruence.solutions, sum_filter]
      apply sum_congr rfl; intro v _
      by_cases h : v.1 ∈ S₁
      · by_cases j : v.2.1 ∈ S₂
        · by_cases k : v.2.2.1 ∈ S₃
          · by_cases l : v.2.2.2 ∈ S₄ <;> simp [S, masked, f, h, j, k, l]
          · simp [S, masked, k]
        · simp [S, masked, j]
      · simp [S, masked, h]

variable {α : Type*} {U : Finset α} {A : α → Finset ℤ} {q : α → ℤ → ℝ} {K H₀ : ℝ}

/-- Radius and atom hypotheses only on supported lags. No conditional total mass bound
is needed for the good-rectangle estimate. In particular this covers subprobabilities. -/
structure Conditional (U : Finset α) (A : α → Finset ℤ) (q : α → ℤ → ℝ) (K H₀ : ℝ) : Prop where
  radius : ∀ u ∈ U, ∀ a ∈ A u, |(a:ℝ)| ≤ K*H₀
  atom : ∀ u ∈ U, ∀ a ∈ A u, 0 ≤ q u a ∧ q u a ≤ K/H₀

/-- Apply the signed fixed-four estimate before doing any arithmetic selection on rows. -/
theorem Conditional.fixed_four (L : Conditional U A q K H₀) {D N : ℝ}
    (hK : 0 < K) (hH : 0 < H₀) (hD : 0 < D) (scale : D*H₀ = N) (e : α → ℤ)
    {u v w r : α} (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U) (hr : r ∈ U)
    (hn : e r ≠ 0) (hlo : D ≤ K*(e r).natAbs) (hhi : ((e r).natAbs:ℝ) ≤ K*H₀) :
    N * condRect (A u) (A v) (A w) (A r) (e u) (e v) (e w) (e r) (q u) (q v) (q w) (q r) ≤
      27*K^8*LagCongruence.gcd4 (e u) (e v) (e w) (e r).natAbs := by
  have sub (x) (hx : x ∈ U) : A x ⊆ LagCongruence.box ⌊K*H₀⌋₊ := fun _ ha ↦
    (LagCongruence.mem_box_floor (mul_nonneg hK.le hH.le)).mpr (L.radius x hx _ ha)
  have cap (x) (hx : x ∈ U) : LagCongruence.AtomCap ⌊K*H₀⌋₊ (masked (A x) (q x)) (K/H₀) := by
    intro a _
    by_cases ha : a ∈ A x
    · simpa only [masked, if_pos ha] using L.atom x hx a ha
    · simp [masked, ha, div_nonneg hK.le hH.le]
  rw [condRect_eq_eventMass (sub u hu) (sub v hv) (sub w hw) (sub r hr), ← scale, mul_comm]
  exact (le_div_iff₀ (mul_pos hD hH)).mp (LagCongruence.eventMass_le_scaled hK hH hD
    (e u) (e v) (e w) (e r) hn hlo hhi (cap u hu) (cap v hv) (cap w hw) (cap r hr))

end Erdos773.FrameRectGood
