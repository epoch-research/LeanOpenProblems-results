import Submission.GapFiber
import Submission.Determinant

/-! # Diagonal of the second Cauchy inequality after factor absorption -/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

structure Region (S : Finset Key) (Z : Finset Pair) (X H : ℕ) : Prop where
  keys : ∀ s ∈ S, 0 < s.1.1 ∧ 0 < s.1.2 ∧ s.2.1 ≠ 0 ∧ |s.2.1| ≤ (H : ℤ) ∧
    0 ≤ s.2.2 ∧ s.2.2 < |s.2.1|
  points : ∀ z ∈ Z, 0 < z.1 ∧ 0 < z.2
  size : ∀ s ∈ S, ∀ z ∈ Z, incident s z → s.1.1 * z.2 ≤ X ∧ s.1.2 * z.1 ≤ X

namespace Region
variable {S : Finset Key} {Z : Finset Pair} {X H : ℕ} (h : Region S Z X H)

def diag (S : Finset Key) (Z : Finset Pair) :=
  (S ×ˢ Z).filter fun u => incident u.1 u.2

def index (u : Key × Pair) := pair (u.1.1.1*u.2.2) (u.1.1.2*u.2.1)

def code (p : NPair) (u : Key × Pair) :=
  (u.2.2.natAbs, u.2.1.natAbs, residueCode p u.1.2.2)

include h

lemma nearby (u : Key × Pair) (hu : u ∈ diag S Z) : close X H (index u) := by
  obtain ⟨h₁,hi⟩ := mem_filter.mp hu
  obtain ⟨hs,hz⟩ := mem_product.mp h₁
  obtain ⟨hd,he,hf,hf',_⟩ := h.keys _ hs
  obtain ⟨hx,hy⟩ := h.points _ hz
  obtain ⟨ha,hb⟩ := h.size _ hs _ hz hi
  exact close_of_bounds (mul_pos hd hy) (mul_pos he hx) ha hb (hi.1.symm ▸ hf) (by rw [hi.1];exact hf')

lemma info {p : NPair} {u : Key × Pair} (hu : u ∈ fiber (diag S Z) index p) :
    u.1.1.1*u.2.2 = p.1 ∧ u.1.1.2*u.2.1 = p.2 ∧ u.1.2.1 = (p.1:ℤ)-p.2 ∧
    0 < u.2.1 ∧ 0 < u.2.2 ∧ 0 ≤ u.1.2.2 ∧ u.1.2.2 < |u.1.2.1| ∧
    u.1.2.1 ∣ u.2.2 - u.1.2.2*u.2.1 := by
  obtain ⟨hu,hp⟩ := mem_fiber.mp hu
  obtain ⟨h₁,hi⟩ := mem_filter.mp hu
  obtain ⟨hs,hz⟩ := mem_product.mp h₁
  obtain ⟨hd,he,_,_,ha,ha'⟩ := h.keys _ hs
  obtain ⟨hx,hy⟩ := h.points _ hz
  obtain ⟨h₁,h₂⟩ := pair_eq (mul_pos hd hy) (mul_pos he hx) hp
  exact ⟨h₁,h₂, by rw [← hi.1,h₁,h₂],hx,hy,ha,ha',hi.2⟩

lemma encode {p : NPair} (hp : close X H p) :
    Set.MapsTo (code p) ↑(fiber (diag S Z) index p)
      ↑(p.1.divisors ×ˢ p.2.divisors ×ˢ range (p.1.gcd p.2)) := by
  intro u hu
  obtain ⟨h₁,h₂,hf,hx,hy,ha,ha',_⟩ := h.info hu
  have hu₁ := (mem_Ioc.mp hp.1).1
  have hu₂ := (mem_Ioc.mp hp.2.1).1
  rw [hf] at ha'
  have hdiv {a b : ℤ} {n : ℕ} (he : a*b = n) : b.natAbs ∣ n := by
    rw [← Int.natCast_dvd_natCast, Int.natAbs_dvd, ← he]; exact dvd_mul_left ..
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv h₁,hu₁.ne'⟩,mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨hdiv h₂,hu₂.ne'⟩,mem_range.mpr (residueCode_lt ha ha' hu₁)⟩⟩

lemma unique {p : NPair} (hp : close X H p) : Set.InjOn (code p) ↑(fiber (diag S Z) index p) := by
  intro u hu v hv hcode
  obtain ⟨h₁,h₂,hf,hx,hy,ha,ha',hd⟩ := h.info hu
  obtain ⟨h₁',h₂',hf',hx',hy',hb,_,hd'⟩ := h.info hv
  simp only [code,Prod.mk.injEq] at hcode
  obtain ⟨hey,hex,hr⟩ := hcode
  have ex : v.2.1 = u.2.1 := by omega
  have ey : v.2.2 = u.2.2 := by omega
  rw [ex] at h₂'
  rw [ey] at h₁'
  rw [ex,ey,hf'] at hd'
  rw [hf] at hd ha'
  have he : u.1.2.2 = v.1.2.2 := by
    have hf0 : (p.1:ℤ) - p.2 ≠ 0 := abs_pos.mp (ha.trans_lt ha')
    refine residueCode_inj ha hb hf0 ?_ (mem_Ioc.mp hp.1).1 hr
    conv_rhs => rw [← h₂]
    convert dvd_mul_of_dvd_left (dvd_sub hd' hd) u.1.1.2 using 1
    all_goals first | rfl | ring
  exact Prod.ext (Prod.ext (Prod.ext (mul_right_cancel₀ hy.ne' (h₁.trans h₁'.symm))
    (mul_right_cancel₀ hx.ne' (h₂.trans h₂'.symm))) (Prod.ext (hf.trans hf'.symm) he))
    (Prod.ext ex.symm ey.symm)

theorem count {p : NPair} (hp : close X H p) :
    ((fiber (diag S Z) index p).card : ℝ) ≤ 1 * (p.1.gcd p.2 * height p^2) := by
  have ht := Nat.cast_le (α := ℝ) |>.mpr (card_le_card_of_injOn _ (h.encode hp) (h.unique hp))
  rw [card_product,card_product,card_range,Nat.cast_mul,Nat.cast_mul] at ht
  rw [one_mul,sq]
  exact ht.trans (by
    rw [← mul_assoc, mul_comm _ (p.1.gcd p.2:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (height_fst p) (height_snd p)
      (tau_nonneg _) ((tau_nonneg _).trans (height_fst _))) (Nat.cast_nonneg _))

end Region

lemma diag_sum (S : Finset Key) (Z : Finset Pair) (g : Pair → ℝ) :
    squareDiagonal S Z g = ∑ u ∈ Region.diag S Z, g u.2 ^ 2 := by
  unfold Region.diag
  rw [sum_filter,sum_product]
  rfl

/-- For `X` the maximum product, `H` the maximum first lag. In particular
these can be taken of orders `MN·H` and `H` for the unbalanced dispersion. -/
theorem diagonal_unbalanced {S : Finset Key} {Z : Finset Pair} {X H k : ℕ} {C : ℝ}
    (h : Region S Z X H) (hH : H ≤ X) (hc : 0 ≤ C) (g : Pair → ℝ)
    (hg : ∀ z ∈ Z, |g z| ≤ C * (τ z.1.natAbs * τ z.2.natAbs)^k) :
    squareDiagonal S Z g ≤ C^2 * pairCost X H (2+2*k*2) := by
  rw [diag_sum,← one_mul (C^2)]
  refine fiber_bound (sq_nonneg C) zero_le_one hH _ Region.index _ h.nearby ?_ ?_
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact h.count (h.nearby _ hu)
  · intro u hu
    let p := Region.index u
    obtain ⟨hs,hz⟩ := mem_product.mp (mem_filter.mp hu).1
    have h' := h.nearby _ hu
    have hx : τ u.2.1.natAbs ≤ height p := by
      refine (tau_dvd (mem_Ioc.mp h'.2.1).1 ?_).trans (height_snd _)
      simp only [Region.index,pair,Int.natAbs_mul]
      exact dvd_mul_left ..
    have hy : τ u.2.2.natAbs ≤ height p := by
      refine (tau_dvd (mem_Ioc.mp h'.1).1 ?_).trans (height_fst _)
      simp only [Region.index,pair,Int.natAbs_mul]
      exact dvd_mul_left ..
    rw [← sq_abs,pow_mul,pow_mul (height _) 2 k,← mul_pow,sq (height _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ((hg _ hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (tau_nonneg _) (tau_nonneg _)) ?_ _) hc)) _
    exact mul_le_mul hx hy (tau_nonneg _) (zero_le_one.trans h'.height_one)

end
end Erdos1057.Dispersion
