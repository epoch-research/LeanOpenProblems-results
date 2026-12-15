import Submission.GapFiber

/-! # Counting on `mn = qrx + 1` with a bounded auxiliary index -/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

/-- The extra coordinate may be the first lag in balanced dispersion.
`r` may be a dummy label equal to one. -/
structure Link {ι : Type*} (S : Finset ι) (X : ℕ) (T : Finset ℤ) where
  m : ι → ℤ
  n : ι → ℤ
  q : ι → ℤ
  r : ι → ℤ
  x : ι → ℤ
  t : ι → ℤ
  pos : ∀ i ∈ S, 0 < m i ∧ 0 < n i ∧ 0 < q i ∧ 0 < r i ∧ 0 < x i
  eq : ∀ i ∈ S, m i * n i = q i * (r i * x i) + 1
  size : ∀ i ∈ S, m i * n i ≤ X
  extra : ∀ i ∈ S, t i ∈ T
  unique : ∀ i ∈ S, ∀ j ∈ S, m i = m j → n i = n j → q i = q j → r i = r j →
    x i = x j → t i = t j → i = j

namespace Link
variable {ι : Type*} {S : Finset ι} {X : ℕ} {T : Finset ℤ} (L : Link S X T)

def idx (i : ι) : NPair := pair (L.m i * L.n i) (L.q i * (L.r i * L.x i))

def repr (i : ι) := (L.n i |>.natAbs, L.q i |>.natAbs, L.r i |>.natAbs, L.t i)

lemma near (i) (hi : i ∈ S) : close X 1 (L.idx i) := by
  obtain ⟨hm,hn,hq,hr,hx⟩ := L.pos i hi
  have he := L.eq i hi
  have hs := L.size i hi
  refine close_of_bounds (mul_pos hm hn) (mul_pos hq (mul_pos hr hx)) hs (by omega)
    (by omega) ?_
  rw [he,add_sub_cancel_left]
  norm_num

set_option maxHeartbeats 500000 in
lemma count {p : NPair} (h : close X 1 p) :
    ((fiber S L.idx p).card : ℝ) ≤ (T.card : ℝ) * (p.1.gcd p.2 * height p^3) := by
  have hu := (mem_Ioc.mp h.1).1
  have hv := (mem_Ioc.mp h.2.1).1
  have hc : (fiber S L.idx p).card ≤
      (p.1.divisors ×ˢ p.2.divisors ×ˢ p.2.divisors ×ˢ T).card := by
    apply card_le_card_of_injOn L.repr
    · intro i hi
      obtain ⟨hi0,rfl⟩ := mem_fiber.mp hi
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hu.ne'⟩, mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨?_,hv.ne'⟩,mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨?_,hv.ne'⟩, L.extra _ hi0⟩⟩⟩
      all_goals simp [idx,pair,repr,Int.natAbs_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    · intro i hi j hj e
      obtain ⟨hi0,h₁⟩ := mem_fiber.mp hi
      obtain ⟨hj0,h₂⟩ := mem_fiber.mp hj
      obtain ⟨hm,hn,hq,hr,hx⟩ := L.pos i hi0
      obtain ⟨hm',hn',hq',hr',hx'⟩ := L.pos j hj0
      simp only [repr,Prod.mk.injEq] at e
      have en : L.n i = L.n j := by omega
      have eq : L.q i = L.q j := by omega
      have er : L.r i = L.r j := by omega
      obtain ⟨ha,hb⟩ := pair_eq (mul_pos hm hn) (mul_pos hq (mul_pos hr hx)) h₁
      obtain ⟨ha',hb'⟩ := pair_eq (mul_pos hm' hn') (mul_pos hq' (mul_pos hr' hx')) h₂
      rw [en] at ha
      rw [eq,er] at hb
      exact L.unique _ hi0 _ hj0 (mul_right_cancel₀ hn'.ne' (ha.trans ha'.symm)) en eq er
        (mul_left_cancel₀ hr'.ne' (mul_left_cancel₀ hq'.ne' (hb.trans hb'.symm))) e.2.2.2
  simp only [card_product] at hc
  calc
    _ ≤ τ p.1 * (τ p.2 * (τ p.2 * T.card)) := by unfold τ; exact_mod_cast hc
    _ = T.card * (1 * (τ p.1 * τ p.2 * τ p.2)) := by ring
    _ ≤ _ := by
      have hg : 1 ≤ (p.1.gcd p.2 : ℝ) := by
        exact_mod_cast (show 1 ≤ p.1.gcd p.2 from Nat.gcd_pos_of_pos_left p.2 hu)
      rw [pow_succ,sq]
      have ha := tau_nonneg p.1
      have hb := tau_nonneg p.2
      have hp : 0 ≤ height p := zero_le_one.trans h.height_one
      exact mul_le_mul_of_nonneg_left (mul_le_mul hg (mul_le_mul (mul_le_mul (height_fst p)
        (height_snd p) hb hp) (height_snd p) hb (mul_nonneg hp hp)) (by positivity)
        (by positivity)) (by positivity)

lemma x_le (i : ι) (hi : i ∈ S) : τ (L.x i).natAbs ≤ height (L.idx i) := by
  refine (tau_dvd (mem_Ioc.mp (L.near _ hi).2.1).1 ?_).trans (height_snd _)
  simp [idx,pair,Int.natAbs_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_left ..) _

lemma r_le (i : ι) (hi : i ∈ S) : τ (L.r i).natAbs ≤ height (L.idx i) := by
  refine (tau_dvd (mem_Ioc.mp (L.near _ hi).2.1).1 ?_).trans (height_snd _)
  simp [idx,pair,Int.natAbs_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

lemma n_le (i : ι) (hi : i ∈ S) : τ (L.n i).natAbs ≤ height (L.idx i) := by
  refine (tau_dvd (mem_Ioc.mp (L.near _ hi).1).1 ?_).trans (height_fst _)
  simp [idx,pair,Int.natAbs_mul]

theorem sum_bound {k : ℕ} {C : ℝ} (hx : 1 ≤ X) (hc : 0 ≤ C) (f : ι → ℝ)
    (hf : ∀ i ∈ S, f i ≤ C * height (L.idx i)^k) :
    ∑ i ∈ S, f i ≤ T.card * C * pairCost X 1 (3+k) := by
  refine fiber_bound hc (Nat.cast_nonneg _) hx S L.idx _ L.near ?_ hf
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact L.count (L.near _ hi)

end Link
end
end Erdos1057.Dispersion
