import Submission.IntervalBound

/-!
# A smoothed low-frequency estimate for a B₃ set in an interval

We smooth the ordered pair sums by adding an integer in `[0,H)`. In a collision
`x + y + h = u + v + k`, fixing `v,h,k` determines the signed triple `x+y-u`
up to ordering, unless `u = x` or `u = y`. The exceptional collisions cost
at most `2 * |A|³ * H`. Orthogonality then bounds any packet of frequencies.
-/

namespace Erdos241.Green

open Finset Filter
open scoped BigOperators ComplexConjugate Topology

/-- Absolute value of the (unnormalized, positive sign) Fourier coefficient. -/
noncomputable def mass (A : Finset ℕ) (K j : ℕ) : ℝ :=
  ‖∑ a ∈ A, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) / (K : ℂ))‖

/-- Width of the smoothing window. -/
noncomputable def width (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (5 / 6 : ℝ)⌉₊ + 1

/-- Ambient period: large enough that the smoothed pair sums do not wrap. -/
noncomputable def period (N : ℕ) : ℕ := 2 * N + width N

theorem two_mul_le_period (N : ℕ) : 2 * N ≤ period N := Nat.le_add_right ..

private abbrev Triple := ℕ × ℕ × ℕ

private def triples (A : Finset ℕ) (H : ℕ) : Finset Triple := A ×ˢ (A ×ˢ range H)

private def total (t : Triple) : ℕ := t.1 + t.2.1 + t.2.2

private def collisions (A : Finset ℕ) (H : ℕ) : Finset (Triple × Triple) :=
  ((triples A H) ×ˢ (triples A H)).filter fun r => total r.1 = total r.2

private lemma mem_collisions {A : Finset ℕ} {H : ℕ} {r : Triple × Triple} :
    r ∈ collisions A H ↔ (r.1 ∈ triples A H ∧ r.2 ∈ triples A H) ∧ total r.1 = total r.2 := by
  unfold collisions
  rw [mem_filter, mem_product]

private lemma signed_unique {A : Finset ℕ} (hB : IntervalCounting.Unique A)
    {x y u x' y' u' : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A)
    (hx' : x' ∈ A) (hy' : y' ∈ A) (hu' : u' ∈ A) (hux : u ≠ x) (huy : u ≠ y)
    (hs : x + y + u' = x' + y' + u) :
    u = u' ∧ ((x = x' ∧ y = y') ∨ (x = y' ∧ y = x')) := by
  have hm := hB ({x}+{y}+{u'}) ({x'}+{y'}+{u}) (by simp) (by simp)
    (by simpa using And.intro hx (And.intro hy hu'))
    (by simpa using And.intro hx' (And.intro hy' hu)) (by simpa [Nat.add_assoc] using hs)
  have hmem : u ∈ ({x}+{y}+{u'} : Multiset ℕ) := hm ▸ (by simp)
  simp at hmem
  have he : u = u' := by tauto
  subst u'
  have hxy := add_right_cancel hm
  have hxmem : x ∈ ({x'}+{y'} : Multiset ℕ) := hxy ▸ (by simp)
  simp at hxmem; omega

private lemma collision_good_bound {A : Finset ℕ} (hB : IntervalCounting.Unique A) (H : ℕ) :
    ((collisions A H).filter (fun r => r.2.1 ≠ r.1.1 ∧ r.2.1 ≠ r.1.2.1)).card ≤
      2 * A.card * H^2 := by
  classical
  let π := fun r : Triple × Triple =>
    (r.2.2.1, r.1.2.2, r.2.2.2, decide (r.1.1 ≤ r.1.2.1))
  have hg : ((collisions A H).filter (fun r => r.2.1 ≠ r.1.1 ∧ r.2.1 ≠ r.1.2.1)).card ≤
      (A ×ˢ (range H ×ˢ (range H ×ˢ (univ : Finset Bool)))).card := by
    apply card_le_card_of_injOn π
    · rintro ⟨⟨x,y,h⟩, u,v,k⟩ hr
      simp only [mem_coe, mem_filter, mem_collisions, mem_product, triples] at hr
      simp only [π, mem_coe, mem_product, mem_univ, and_true]; tauto
    · rintro ⟨⟨x,y,h⟩, u,v,k⟩ hr ⟨⟨x',y',h'⟩, u',v',k'⟩ hr' he
      simp only [mem_coe, mem_filter, mem_collisions, mem_product, triples, total] at hr hr'
      simp only [π, Prod.mk.injEq, decide_eq_decide] at he
      obtain ⟨⟨⟨⟨hx, hy, _⟩, hu, _, _⟩, hs⟩, hux, huy⟩ := hr
      obtain ⟨⟨⟨⟨hx', hy', _⟩, hu', _, _⟩, hs'⟩, _⟩ := hr'
      have hs₀ := signed_unique hB hx hy hu hx' hy' hu' hux huy (by omega)
      simp only [Prod.mk.injEq]; omega
  simpa [sq, mul_comm, mul_left_comm, mul_assoc] using hg

private lemma collision_bound {A : Finset ℕ} (hB : IntervalCounting.Unique A) (H : ℕ) :
    (collisions A H).card ≤ 2 * A.card * H^2 + 2 * A.card^3 * H := by
  classical
  let G := fun r : Triple × Triple => r.2.1 ≠ r.1.1 ∧ r.2.1 ≠ r.1.2.1
  have hgood := collision_good_bound hB H
  have hbad : ((collisions A H).filter (fun r => ¬G r)).card ≤ 2 * A.card^3 * H := by
    let π := fun r : Triple × Triple =>
      (r.1.1, r.1.2.1, r.2.2.1, r.1.2.2, decide (r.2.1 = r.1.1))
    have hb : ((collisions A H).filter (fun r => ¬G r)).card ≤
        (A ×ˢ (A ×ˢ (A ×ˢ (range H ×ˢ (univ : Finset Bool))))).card := by
      apply card_le_card_of_injOn π
      · rintro ⟨⟨x,y,h⟩, u,v,k⟩ hr
        simp only [mem_coe, mem_filter, mem_collisions, mem_product, triples] at hr
        simp only [π, mem_coe, mem_product, mem_univ, and_true]; tauto
      · rintro ⟨⟨x,y,h⟩, u,v,k⟩ hr ⟨⟨x',y',h'⟩, u',v',k'⟩ hr' he
        simp only [mem_coe, mem_filter, mem_collisions, G, total] at hr hr'
        simp only [π, Prod.mk.injEq, decide_eq_decide] at he
        simp only [Prod.mk.injEq]; omega
    simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hb
  rw [← (collisions A H).card_filter_add_card_filter_not G]
  exact Nat.add_le_add hgood hbad

private def pairCollisions (A : Finset ℕ) (H : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((A ×ˢ range H) ×ˢ (A ×ˢ range H)).filter fun r => r.1.1 + r.1.2 = r.2.1 + r.2.2

-- After cancelling `u` from a pair-sum collision, precisely a one-label
-- collision in the same window remains. Keeping its count gives the centered estimate.
private lemma collision_bound_refined {A : Finset ℕ} (hB : IntervalCounting.Unique A) (H : ℕ) :
    (collisions A H).card ≤ 2 * A.card * H^2 + 2 * A.card * (pairCollisions A H).card := by
  classical
  let G := fun r : Triple × Triple => r.2.1 ≠ r.1.1 ∧ r.2.1 ≠ r.1.2.1
  have hgood := collision_good_bound hB H
  have hbad : ((collisions A H).filter (fun r => ¬G r)).card ≤
      2 * A.card * (pairCollisions A H).card := by
    let π := fun r : Triple × Triple => (r.2.1,
      (((if r.2.1 = r.1.1 then r.1.2.1 else r.1.1), r.1.2.2), (r.2.2.1, r.2.2.2)),
      decide (r.2.1 = r.1.1))
    have hb : ((collisions A H).filter (fun r => ¬G r)).card ≤
        (A ×ˢ ((pairCollisions A H) ×ˢ (univ : Finset Bool))).card := by
      apply card_le_card_of_injOn π
      · rintro ⟨⟨x,y,h⟩, u,v,k⟩ hr
        simp only [mem_coe, mem_filter, mem_collisions, G, mem_product, triples, total] at hr
        simp only [π, mem_coe, mem_product, pairCollisions, mem_filter, mem_univ, and_true]
        split_ifs with he <;> exact ⟨hr.1.1.2.1, ⟨⟨by tauto, by tauto⟩, by tauto⟩, by omega⟩
      · rintro ⟨⟨x,y,h⟩, u,v,k⟩ hr ⟨⟨x',y',h'⟩, u',v',k'⟩ hr' he
        simp only [mem_coe, mem_filter, G] at hr hr'
        simp only [π, Prod.mk.injEq, decide_eq_decide] at he
        simp only [Prod.mk.injEq]; split_ifs at he <;> omega
    simpa [mul_comm, mul_left_comm, mul_assoc] using hb
  rw [← (collisions A H).card_filter_add_card_filter_not G]
  exact Nat.add_le_add hgood hbad

private lemma char_neg {K : ℕ} [NeZero K] (t : ZMod K) :
    ZMod.stdAddChar (-t) = conj (ZMod.stdAddChar t) := by
  change ↑(ZMod.toCircle (-t)) = conj (ZMod.toCircle t : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Unnormalized Parseval for the Fourier transform of a finite list of points. -/
private lemma parseval {α : Type*} {K : ℕ} [NeZero K] (T : Finset α) (f : α → ZMod K) :
    (∑ j : ZMod K, ‖∑ t ∈ T, ZMod.stdAddChar (f t * j)‖ ^ 2) =
      (K : ℝ) * ((T ×ˢ T).filter fun r => f r.1 = f r.2).card := by
  classical
  have hsq (j : ZMod K) :
      (‖∑ t ∈ T, ZMod.stdAddChar (f t * j)‖ : ℂ) ^ 2 =
        ∑ r ∈ T ×ˢ T, ZMod.stdAddChar ((f r.1 - f r.2) * j) := by
    rw [← Complex.mul_conj', map_sum, sum_mul, sum_product]
    simp only [mul_sum, sub_eq_add_neg, add_mul, neg_mul, AddChar.map_add_eq_mul, char_neg]
  have horth (a b : ZMod K) :
      (∑ j : ZMod K, ZMod.stdAddChar ((a-b)*j)) = if a = b then (K:ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar K (sub_ne_zero.mpr h))
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hsq]
  rw [sum_comm]
  simp_rw [horth]
  rw [← sum_filter]
  simp [mul_comm]

private noncomputable def wave {K : ℕ} [NeZero K] (A : Finset ℕ) (j : ZMod K) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar ((a : ZMod K) * j)

private lemma wave_neg {K : ℕ} [NeZero K] (A : Finset ℕ) (j : ZMod K) :
    wave A (-j) = conj (wave A j) := by simp [wave, mul_neg, char_neg]

private lemma nat_char {K : ℕ} [NeZero K] (a j : ℕ) :
    ZMod.stdAddChar ((a : ZMod K) * (j : ZMod K)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (j : ℂ) / (K : ℂ)) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 1; ring

private lemma cast_inj {a b K : ℕ} (ha : a < K) (hb : b < K)
    (he : (a : ZMod K) = (b : ZMod K)) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he

private lemma packet_le {K : ℕ} [NeZero K] (S : Finset ℕ) (hs0 : 0 ∉ S)
    (hs : ∀ j ∈ S, 2*j < K) (w : ZMod K → ℝ) (hn : ∀ j, 0 ≤ w j)
    (heven : ∀ j, w (-j) = w j) :
    w 0 + 2 * ∑ j ∈ S, w (j : ZMod K) ≤ ∑ j : ZMod K, w j := by
  classical
  let T := S.image (fun j : ℕ => (j : ZMod K))
  let U := S.image (fun j : ℕ => -(j : ZMod K))
  have hsmall {j} (hj : j ∈ S) : j < K := by have := hs j hj; omega
  have hz {j} (hj : j ∈ S) : (j : ZMod K) ≠ 0 := by
    intro h
    have he : j = 0 := cast_inj (hsmall hj) (NeZero.pos K) (by simpa using h)
    exact hs0 (he ▸ hj)
  have hTU : Disjoint T U := by
    rw [disjoint_left]
    intro j hj hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    obtain ⟨b, hb, hab⟩ := mem_image.mp hk
    have ht : a + b < K := by have := hs a ha; have := hs b hb; omega
    have he : ((a+b : ℕ) : ZMod K) = 0 := by rw [Nat.cast_add, ← hab, neg_add_cancel]
    have : a+b = 0 := cast_inj ht (NeZero.pos K) (by simpa using he)
    exact hs0 ((show a = 0 by omega) ▸ ha)
  have hzero : 0 ∉ T ∪ U := by
    rw [mem_union]; push Not
    constructor
    · intro h; obtain ⟨a, ha, e⟩ := mem_image.mp h; exact hz ha e
    · intro h; obtain ⟨a, ha, e⟩ := mem_image.mp h; exact hz ha (neg_eq_zero.mp e)
  have hcast : Set.InjOn (fun j : ℕ => (j : ZMod K)) S :=
    fun _ ha _ hb => cast_inj (hsmall ha) (hsmall hb)
  have hneg : Set.InjOn (fun j : ℕ => -(j : ZMod K)) S :=
    fun _ ha _ hb e => hcast ha hb (neg_injective e)
  have h := sum_le_univ_sum_of_nonneg (s := insert 0 (T ∪ U)) hn
  rw [sum_insert hzero, sum_union hTU, sum_image hcast, sum_image hneg] at h
  simpa only [heven, two_mul, add_assoc] using h

private lemma norm_wave_nat {K : ℕ} [NeZero K] (A : Finset ℕ) (j : ℕ) :
    ‖wave A (j : ZMod K)‖ = mass A K j := by simp only [wave, nat_char, mass]

private lemma wave_zero {K : ℕ} [NeZero K] (A : Finset ℕ) :
    wave A (0 : ZMod K) = (A.card : ℂ) := by simp [wave]

private lemma wave_triples {K : ℕ} [NeZero K] (A : Finset ℕ) (H : ℕ) (j : ZMod K) :
    (∑ t ∈ triples A H, ZMod.stdAddChar ((total t : ZMod K) * j)) =
      wave A j ^ 2 * wave (range H) j := by
  simp only [triples, sum_product, total, Nat.cast_add, add_mul, AddChar.map_add_eq_mul,
    wave, sq, ← mul_sum, ← sum_mul]

private lemma smoothed_energy_eq {A : Finset ℕ} {N K H : ℕ} [NeZero K] (hA : A ⊆ Icc 1 N)
    (hK : 2*N + H ≤ K) :
    (∑ j : ZMod K, ‖wave A j‖^4 * ‖wave (range H) j‖^2) = (K : ℝ) * (collisions A H).card := by
  have htlt {t} (ht : t ∈ triples A H) : total t < K := by
    rcases t with ⟨x, y, h⟩
    obtain ⟨hx, hy, hh⟩ := (by simpa only [triples, mem_product, mem_range] using ht :
      x ∈ A ∧ y ∈ A ∧ h < H)
    have := (mem_Icc.mp (hA hx)).2; have := (mem_Icc.mp (hA hy)).2
    dsimp [total]; omega
  have hnowrap : (((triples A H) ×ˢ (triples A H)).filter fun r =>
      (total r.1 : ZMod K) = (total r.2 : ZMod K)) = collisions A H := by
    ext r
    simp only [mem_filter, mem_product, mem_collisions]
    exact ⟨fun ⟨h, he⟩ => ⟨h, cast_inj (htlt h.1) (htlt h.2) he⟩,
      fun ⟨h, he⟩ => ⟨h, congrArg Nat.cast he⟩⟩
  have hp := parseval (triples A H) (fun t => (total t : ZMod K))
  simp only [hnowrap, wave_triples, norm_mul, norm_pow, mul_pow, ← pow_mul] at hp
  rw [show 2*2 = 4 by decide] at hp
  exact hp

private lemma smoothed_energy {A : Finset ℕ} {N K H : ℕ} [NeZero K] (hA : A ⊆ Icc 1 N)
    (hB : IntervalCounting.Unique A) (hK : 2*N + H ≤ K) :
    (∑ j : ZMod K, ‖wave A j‖^4 * ‖wave (range H) j‖^2) ≤
      (K : ℝ) * (2 * A.card * H^2 + 2 * (A.card : ℝ)^3 * H) := by
  rw [smoothed_energy_eq hA hK]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact_mod_cast collision_bound hB H

/-- A finite packet bound, retaining the exact Fourier multiplier of the window.
No asymptotics, normalization, or assumption that the period is prime is needed. -/
theorem packet_bound_weighted {N K H : ℕ} (S : Finset ℕ) (hs0 : 0 ∉ S)
    (hs : ∀ j ∈ S, 2*j < K) (hK : 0 < K) (hwrap : 2*N + H ≤ K)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hB : IntervalCounting.Unique A) :
    (A.card : ℝ)^4 * (H : ℝ)^2 + 2 * ∑ j ∈ S, mass A K j ^ 4 * mass (range H) K j ^ 2 ≤
      (K : ℝ) * (2 * A.card * H^2 + 2 * (A.card : ℝ)^3 * H) := by
  let : NeZero K := ⟨hK.ne'⟩
  let w := fun j : ZMod K => ‖wave A j‖^4 * ‖wave (range H) j‖^2
  have heven (j) : w (-j) = w j := by simp only [w, wave_neg, Complex.norm_conj]
  have h := (packet_le S hs0 hs w (fun j => by dsimp [w]; positivity) heven).trans
    (smoothed_energy hA hB hwrap)
  simpa only [w, wave_zero, Complex.norm_natCast, card_range, norm_wave_nat] using h

private lemma pair_energy_eq {A : Finset ℕ} {N K H : ℕ} [NeZero K] (hA : A ⊆ Icc 1 N)
    (hK : N + H ≤ K) :
    (∑ j : ZMod K, ‖wave A j‖^2 * ‖wave (range H) j‖^2) =
      (K : ℝ) * (pairCollisions A H).card := by
  let sumPair := fun t : ℕ × ℕ => t.1+t.2
  have htlt {t : ℕ × ℕ} (ht : t ∈ A ×ˢ range H) : sumPair t < K := by
    obtain ⟨hx, hh⟩ := mem_product.mp ht
    dsimp [sumPair]; have := (mem_Icc.mp (hA hx)).2; have := mem_range.mp hh; omega
  have hnowrap : (((A ×ˢ range H) ×ˢ (A ×ˢ range H)).filter fun r =>
      (sumPair r.1 : ZMod K) = (sumPair r.2 : ZMod K)) = pairCollisions A H := by
    ext r
    simp only [mem_filter, mem_product, pairCollisions]
    exact ⟨fun ⟨h, he⟩ => ⟨h, cast_inj (htlt (mem_product.mpr h.1))
      (htlt (mem_product.mpr h.2)) he⟩, fun ⟨h, he⟩ => ⟨h, congrArg Nat.cast he⟩⟩
  have hp := parseval (A ×ˢ range H) (fun t => (sumPair t : ZMod K))
  have hprod (j : ZMod K) : (∑ t ∈ A ×ˢ range H, ZMod.stdAddChar ((sumPair t : ZMod K) * j)) =
      wave A j * wave (range H) j := by
    simp only [sumPair, sum_product, Nat.cast_add, add_mul, AddChar.map_add_eq_mul,
      wave, ← mul_sum, ← sum_mul]
  simpa only [hnowrap, hprod, norm_mul, mul_pow] using hp

private lemma window_energy_eq {K H : ℕ} [NeZero K] (hK : H ≤ K) :
    (∑ j : ZMod K, ‖wave (range H) j‖^2) = (K : ℝ) * H := by
  have hp := parseval (range H) (fun t => (t : ZMod K))
  have hdiag : (((range H) ×ˢ (range H)).filter fun r => (r.1 : ZMod K) = (r.2 : ZMod K)) =
      (range H).diag := by
    ext r
    rw [diag_eq_filter]; simp only [mem_filter, mem_product, mem_range]
    exact ⟨fun ⟨h, he⟩ => ⟨h, cast_inj (h.1.trans_le hK) (h.2.trans_le hK) he⟩,
      fun ⟨h, he⟩ => ⟨h, congrArg Nat.cast he⟩⟩
  simpa only [wave, hdiag, diag, card_map, card_range] using hp

private lemma centered_smoothed_energy {A : Finset ℕ} {N K H : ℕ} [NeZero K]
    (hA : A ⊆ Icc 1 N) (hB : IntervalCounting.Unique A) (hK : 2*N + H ≤ K) :
    (∑ j : ZMod K, (‖wave A j‖^2 - A.card)^2 * ‖wave (range H) j‖^2) ≤
      (K : ℝ) * (2 * A.card * H^2 + (A.card : ℝ)^2 * H) := by
  have e4 := smoothed_energy_eq hA hK
  have e2 := pair_energy_eq (K := K) (H := H) hA (by omega)
  have e0 := window_energy_eq (K := K) (H := H) (by omega)
  have hc : ((collisions A H).card : ℝ) ≤ 2 * A.card * H ^ 2 +
      2 * A.card * (pairCollisions A H).card := by exact_mod_cast collision_bound_refined hB H
  have hexpand (j : ZMod K) : (‖wave A j‖^2 - A.card)^2 * ‖wave (range H) j‖^2 =
      (‖wave A j‖^4 * ‖wave (range H) j‖^2) -
        2 * A.card * (‖wave A j‖^2 * ‖wave (range H) j‖^2) +
        (A.card : ℝ)^2 * ‖wave (range H) j‖^2 := by ring
  simp only [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum, e4, e2, e0]
  nlinarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) K)]

/-- Subtracting the diagonal `|A|` from the transform of the difference multiset
cancels the one-label collision term exactly. The residual finite diagonal error
is `|A|² H`, instead of the uncentered `2 |A|³ H`. -/
theorem centered_packet_bound {N K H : ℕ} (S : Finset ℕ) (hs0 : 0 ∉ S)
    (hs : ∀ j ∈ S, 2*j < K) (hK : 0 < K) (hwrap : 2*N + H ≤ K)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hB : IntervalCounting.Unique A) :
    ((A.card : ℝ)^2 - A.card)^2 * (H : ℝ)^2 +
      2 * ∑ j ∈ S, (mass A K j ^ 2 - A.card)^2 * mass (range H) K j ^ 2 ≤
      (K : ℝ) * (2 * A.card * H^2 + (A.card : ℝ)^2 * H) := by
  let : NeZero K := ⟨hK.ne'⟩
  let w := fun j : ZMod K => (‖wave A j‖^2 - A.card)^2 * ‖wave (range H) j‖^2
  have heven (j) : w (-j) = w j := by simp only [w, wave_neg, Complex.norm_conj]
  have h := (packet_le S hs0 hs w (fun j => by dsimp [w]; positivity) heven).trans
    (centered_smoothed_energy hA hB hwrap)
  simpa only [w, wave_zero, Complex.norm_natCast, card_range, norm_wave_nat] using h

/-- At a low frequency the rectangular window retains most of its mass. -/
theorem window_mass_lower (H K j : ℕ) :
    (H : ℝ) * (1 - 2 * Real.pi * j * ((H : ℝ) / K)) ≤ mass (range H) K j := by
  let z (a : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a * j / K)
  let d := 2 * Real.pi * j * ((H : ℝ) / K)
  have hpt {a} (ha : a ∈ range H) : ‖1 - z a‖ ≤ d := by
    let x : ℝ := 2 * Real.pi * j * ((a : ℝ) / K)
    have hz : z a = Complex.exp (Complex.I * (x : ℂ)) := by
      dsimp [z, x]; push_cast; congr 1; ring
    rw [norm_sub_rev, hz]
    have hx : 0 ≤ x := by dsimp [x]; positivity
    calc
      _ ≤ ‖x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = x := Real.norm_of_nonneg hx
      _ ≤ d := by
        dsimp [x, d]
        gcongr
        exact_mod_cast (mem_range.mp ha).le
  have hd : ‖(H : ℂ) - ∑ a ∈ range H, z a‖ ≤ (H : ℝ) * d := calc
    _ = ‖∑ a ∈ range H, (1 - z a)‖ := by simp [sum_sub_distrib]
    _ ≤ ∑ a ∈ range H, ‖1 - z a‖ := norm_sum_le ..
    _ ≤ ∑ _a ∈ range H, d := sum_le_sum fun _ ha => hpt ha
    _ = _ := by simp
  have ht := (norm_sub_norm_le (H : ℂ) (∑ a ∈ range H, z a)).trans hd
  rw [Complex.norm_natCast] at ht
  change (H : ℝ)*(1-d) ≤ ‖∑ a ∈ range H, z a‖
  linarith

private noncomputable def scale (N : ℕ) : ℝ := (N : ℝ)^(-(1/6 : ℝ))

private lemma scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/6 : ℝ))).comp tendsto_natCast_atTop_atTop

private lemma scale_nonneg (N : ℕ) : 0 ≤ scale N := Real.rpow_nonneg (by positivity) _

private lemma width_upper {N : ℕ} (hN : 1 ≤ N) :
    (width N : ℝ) ≤ 3 * scale N * N := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : 1 ≤ (N : ℝ)^(5/6:ℝ) := Real.one_le_rpow hN' (by norm_num)
  have he : scale N * N = (N : ℝ)^(5/6:ℝ) := by
    have he' := Real.rpow_add (lt_of_lt_of_le zero_lt_one hN') (-(1/6:ℝ)) 1
    norm_num at he'
    exact he'.symm
  have h := Nat.ceil_lt_add_one (le_trans zero_le_one hpow)
  simp only [width, Nat.cast_add, Nat.cast_one]
  rw [mul_assoc, he]
  linarith

private lemma width_lower (N : ℕ) : (N : ℝ)^(5/6:ℝ) ≤ width N := by
  simp only [width, Nat.cast_add, Nat.cast_one]
  linarith [Nat.le_ceil ((N : ℝ)^(5/6:ℝ))]

private lemma card_sq_error {A : Finset ℕ} {N : ℕ} (hN : 1 ≤ N)
    (hA : A ⊆ Icc 1 N) (hB : IntervalCounting.Unique A) :
    (A.card : ℝ)^2 ≤ 144 * scale N * width N := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube : (A.card : ℝ)^3 ≤ 1728 * N := by
    by_cases h : (A.card : ℝ) ≤ 12
    · have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 3
      linarith
    · have hb : (A.card : ℝ)^3 ≤ 4*N + 6*(A.card : ℝ)^2 := by
        exact_mod_cast IntervalCounting.card_cube_bound A hA hB
      nlinarith only [hb, mul_nonneg (show 0 ≤ (A.card : ℝ)-12 by linarith)
        (sq_nonneg (A.card : ℝ)), hN']
  have hm : (A.card : ℝ) ≤ 12 * (N : ℝ)^(1/3:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num; exact hcube
  have hNpos : 0 < (N : ℝ) := by linarith
  have he : ((N : ℝ)^(1/3:ℝ))^2 = scale N * (N : ℝ)^(5/6:ℝ) := by
    rw [← Real.rpow_mul_natCast hNpos.le, scale, ← Real.rpow_add hNpos]; norm_num
  calc
    _ ≤ (12 * (N : ℝ)^(1/3:ℝ))^2 := pow_le_pow_left₀ (by positivity) hm 2
    _ = 144 * scale N * (N : ℝ)^(5/6:ℝ) := by rw [mul_pow, he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (width_lower N) (by positivity [scale_nonneg N])

/-- The relative width of the smoothing window vanishes. -/
theorem width_div_tendsto_zero :
    Tendsto (fun N : ℕ => (width N : ℝ) / N) atTop (𝓝 0) := by
  apply squeeze_zero' (g := fun N => 3 * scale N) (.of_forall fun N => by positivity)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).mpr (width_upper hN)
  · simpa using scale_tendsto.const_mul 3

/-- In particular the ambient period is asymptotic to `2 * N`. -/
theorem period_div_tendsto_two :
    Tendsto (fun N : ℕ => (period N : ℝ) / N) atTop (𝓝 2) := by
  have ht := width_div_tendsto_zero.const_add 2
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [period, add_div, hn]

private lemma unweight (S : Finset ℕ) (a b : ℕ → ℝ) {M H L : ℝ} (hn : 0 ≤ L)
    (hH : L ≤ H) (hb : ∀ j ∈ S, L ≤ b j) :
    (M^4 + 2 * ∑ j ∈ S, a j ^ 4) * L^2 ≤
      M^4 * H^2 + 2 * ∑ j ∈ S, a j ^ 4 * b j ^ 2 := by
  rw [add_mul, mul_assoc (2:ℝ), sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hH 2) (by positivity))
    (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (hb j hj) 2) (by positivity)) (by norm_num))

/-- Any fixed packet of nonzero low frequencies, together with the zero mode,
has fourth-power mass at most `(4 + η) * N * |A|`, uniformly in the B₃ set. -/
theorem packet_bound (S : Finset ℕ) (hs0 : 0 ∉ S) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → IntervalCounting.Unique A →
      (A.card : ℝ)^4 + 2 * ∑ j ∈ S, mass A (period N) j ^ 4 ≤
        (4 + η) * (N : ℝ) * A.card := by
  let J := S.sup id
  have hjJ {j} (hj : j ∈ S) : j ≤ J := le_sup (f := id) hj
  let c := 6 * Real.pi * J
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hdlim : Tendsto (fun N => 1 - c * scale N) atTop (𝓝 1) := by
    have h := ((show Continuous (fun t : ℝ => 1 - c*t) by fun_prop).tendsto 0).comp scale_tendsto
    simpa [Function.comp_def] using h
  -- Both the period error and the exceptional-collision error are O(N^(-1/6)).
  have hcoef : ∀ᶠ N : ℕ in atTop, (2 + 3*scale N) * (2 + 288*scale N) ≤
      (4 + η) * (1 - c*scale N)^2 := by
    let p (t : ℝ) := (2 + 3*t)*(2 + 288*t) - (4 + η)*(1-c*t)^2
    have hcont : Continuous p := by dsimp [p]; fun_prop
    have hp : p 0 < 0 := by dsimp [p]; linarith
    filter_upwards [((hcont.tendsto 0).comp scale_tendsto).eventually_lt_const hp] with N hN
    exact (sub_nonpos.mp (le_of_lt hN))
  filter_upwards [hcoef, hdlim.eventually_const_lt zero_lt_one, eventually_ge_atTop (J+1)]
    with N hcoef hd hNJ
  intro A hA hB
  let H := width N
  let K := period N
  let s := scale N
  let d := 1 - c*s
  have hN : 1 ≤ N := by omega
  have hs : 0 ≤ s := scale_nonneg N
  have hdpos : 0 < d := hd
  have hd1 : d ≤ 1 := sub_le_self _ (mul_nonneg hc hs)
  have hH : 0 < H := Nat.zero_lt_succ _
  have hK : 2*N ≤ K := two_mul_le_period N
  have hK0 : 0 < K := by omega
  have hHK : 2*N + H ≤ K := le_rfl
  have hNH : (H : ℝ) ≤ 3*s*N := width_upper hN
  have hKle : (K : ℝ) ≤ (2 + 3*s)*N := by
    have he : (K : ℝ) = 2*N + H := by simp [K, period, H]
    rw [he, add_mul]; linarith
  have hrat : (H : ℝ) / K ≤ 3*s := by
    apply (div_le_iff₀ (by exact_mod_cast hK0)).mpr
    exact hNH.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (show N ≤ K by omega))
      (by positivity))
  have hret (j) (hj : j ∈ S) : (H : ℝ)*d ≤ mass (range H) K j := by
    have hJ : (j : ℝ) ≤ J := by exact_mod_cast hjJ hj
    have he : 2*Real.pi*j*((H : ℝ)/K) ≤ c*s := calc
      _ ≤ 2*Real.pi*J*(3*s) := by gcongr
      _ = _ := by dsimp [c]; ring
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (Nat.cast_nonneg H)).trans
      (window_mass_lower H K j)
  have hL : 0 < (H : ℝ)*d := mul_pos (by exact_mod_cast hH) hdpos
  have hLH : (H : ℝ)*d ≤ H := mul_le_of_le_one_right (Nat.cast_nonneg H) hd1
  have hu := unweight S (mass A K) (mass (range H) K) (M := (A.card : ℝ)) hL.le hLH hret
  have hpacket := hu.trans (packet_bound_weighted S hs0
    (fun j hj => by have := hjJ hj; omega) hK0 hHK A hA hB)
  have hsq : (A.card : ℝ)^2 ≤ 144*s*H := card_sq_error hN hA hB
  have herr : 2*(A.card : ℝ)*H^2 + 2*(A.card : ℝ)^3*H ≤ (2+288*s)*A.card*H^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2*(A.card : ℝ)*H by positivity)]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hL)).mp
  calc
    _ ≤ _ := hpacket
    _ ≤ ((2+3*s)*N) * ((2+288*s)*A.card*H^2) :=
      mul_le_mul hKle herr (by positivity) (by positivity)
    _ = ((2+3*s)*(2+288*s))*((N:ℝ)*A.card*H^2) := by ring
    _ ≤ ((4+η)*d^2)*((N:ℝ)*A.card*H^2) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

end Erdos241.Green
