import Mathlib

/-!
# Sharpening a dense set of affine returns to the integers

A short difference first gives an approximation of width `2*w`. Counting integer
levels of the resulting slow affine function on the *same* set of hits sharpens
this to width `72*K^2*w/N`. No assumption on the intercept is needed.
-/

namespace Erdos773.DenseReturn

open Finset

/-- The real number `x` is within `e` of an integer. -/
def NearInt (x e : ℝ) : Prop := ∃ k : ℤ, |x - k| ≤ e

/-- Conversion between the real-lift convention and the circle norm (in turns). -/
theorem nearInt_iff_norm {x e : ℝ} : NearInt x e ↔ ‖(x : UnitAddCircle)‖ ≤ e := by
  rw [UnitAddCircle.norm_eq]
  exact ⟨fun ⟨k, hk⟩ => (round_le x k).trans hk, fun h => ⟨round x, h⟩⟩

/-- An integer set of scaled diameter at most `D` has `card * d ≤ D + d`.
The multiplied form is valid even at zero scale. -/
theorem card_mul_le_of_spread (S : Finset ℤ) {d D : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hspread : ∀ a ∈ S, ∀ b ∈ S, ((a : ℝ) - b) * d ≤ D) :
    (S.card : ℝ) * d ≤ D + d := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using add_nonneg hD hd
  let a := S.min' hS
  let b := S.max' hS
  have hab : a ≤ b := S.min'_le_max' hS
  have hsub : S ⊆ Icc a b := fun x hx => mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hc : (S.card : ℤ) ≤ ((Icc a b).card : ℤ) := by exact_mod_cast card_le_card hsub
  rw [Int.card_Icc_of_le a b (by omega)] at hc
  have hc' : (S.card : ℝ) ≤ (b : ℝ) + 1 - a := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right hc' hd, hspread b (S.max'_mem _) a (S.min'_mem _)]

/-- Pigeonholing floor cells of real width `B` produces a positive integer gap `≤ B`. -/
theorem exists_close_pair {S : Finset ℤ} {D B : ℝ} (hD : 0 ≤ D) (hB : 0 < B)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, (a : ℝ) - b ≤ D)
    (hcard : D + 2*B < (S.card : ℝ)*B) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (b : ℝ) - a ≤ B := by
  classical
  let f (h : ℤ) : ℤ := ⌊(h : ℝ) / B⌋
  have cell (h : ℤ) : (f h : ℝ)*B ≤ h ∧ (h : ℝ) < ((f h : ℝ)+1)*B :=
    ⟨(le_div_iff₀ hB).mp (Int.floor_le _), (div_lt_iff₀ hB).mp (Int.lt_floor_add_one _)⟩
  have hc := card_mul_le_of_spread (S.image f) hB.le (add_nonneg hD hB.le) (by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    linarith only [(cell a).1, (cell b).2, hspan a ha b hb])
  have hlt : (S.image f).card < S.card := by
    by_contra! hh
    have hh' : (S.card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hh
    linarith only [hcard, hc, mul_le_mul_of_nonneg_right hh' hB.le]
  obtain ⟨a, ha, b, hb, hne, he⟩ := exists_ne_map_eq_of_card_image_lt hlt
  have gap (x y : ℤ) (hxy : f x = f y) : (y : ℝ) - x ≤ B := by
    have hy := (cell y).2
    rw [← hxy] at hy
    linarith only [hy, (cell x).1]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, ha, b, hb, h, gap _ _ he⟩
  · exact ⟨b, hb, a, ha, h, gap _ _ he.symm⟩

/-- Count hits by their integer levels. Distinct levels span at most `D*|θ|+2*t`;
within one level, the input diameter times `|θ|` is at most `2*t`. Multiplication
by `|θ|` avoids dividing by a possibly zero slope. -/
theorem count_affine_returns {S : Finset ℤ} {D θ c t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t)
    (hspan : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - b| ≤ D)
    (hhit : ∀ h ∈ S, NearInt (θ * (h : ℝ) + c) t) :
    (S.card : ℝ) * |θ| ≤ (D*|θ| + 2*t + 1) * (2*t + |θ|) := by
  classical
  choose! z hz using hhit
  have diff (a : ℤ) (ha : a ∈ S) (b : ℤ) (hb : b ∈ S) :
      |θ*((a : ℝ) - b) - ((z a : ℝ) - z b)| ≤ 2*t := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hz a ha)
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hz b hb)
    rw [abs_le]
    constructor <;> linarith only [ha₁, ha₂, hb₁, hb₂]
  have levels : ((S.image z).card : ℝ) ≤ D*|θ| + 2*t + 1 := by
    apply le_trans (b := ((S.image z).card : ℝ)*1) (by simp)
    apply card_mul_le_of_spread _ zero_le_one (by positivity)
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    have hθ : θ*((a : ℝ) - b) ≤ D*|θ| := calc
      _ ≤ |θ*((a : ℝ) - b)| := le_abs_self _
      _ = |(a : ℝ) - b| * |θ| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hspan a ha b hb) (abs_nonneg θ)
    linarith only [hθ, (abs_le.mp (diff a ha b hb)).1]
  have fiber (j : ℤ) : ((S.filter fun h => z h = j).card : ℝ) * |θ| ≤ 2*t + |θ| := by
    apply card_mul_le_of_spread _ (abs_nonneg θ) (by positivity)
    intro a ha b hb
    obtain ⟨ha, ea⟩ := mem_filter.mp ha
    obtain ⟨hb, eb⟩ := mem_filter.mp hb
    have he := diff a ha b hb
    rw [ea, eb, sub_self, sub_zero, abs_mul, mul_comm] at he
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg θ)).trans he
  have part : (S.card : ℝ) = ∑ j ∈ S.image z, ((S.filter fun h => z h = j).card : ℝ) := by
    exact_mod_cast card_eq_sum_card_image z S
  calc
    (S.card : ℝ)*|θ| = ∑ j ∈ S.image z, ((S.filter fun h => z h = j).card : ℝ)*|θ| := by
      rw [part, sum_mul]
    _ ≤ ∑ _j ∈ S.image z, (2*t+|θ|) := sum_le_sum fun j _ => fiber j
    _ = ((S.image z).card : ℝ)*(2*t+|θ|) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right levels (by positivity)

/-- Absorb the part of the level count proportional to `N*d`. -/
private theorem sharpen {N K m d t w : ℝ} (hK : 1 ≤ K) (hN : 0 < N)
    (hm : N ≤ m*K) (hw₀ : 0 ≤ w) (hw : w*(256*K^2) ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 2*w) (ht : 0 ≤ t) (ht' : t ≤ 8*K*w)
    (hc : m*d ≤ (4*N*d + 2*t + 1)*(2*t+d)) : d ≤ 72*K^2*w/N := by
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hr : 2*t+d ≤ 18*K*w := by
    linarith only [ht', hd', mul_le_mul_of_nonneg_right hK hw₀]
  have hKr := mul_le_mul_of_nonneg_left hr hK₀
  have hsmall : 8*(K*(2*t+d)) ≤ 1 := by
    linarith only [hKr, hw, mul_nonneg (sq_nonneg K) hw₀]
  have hr₀ : 0 ≤ 2*t+d := by positivity
  have ht₁ : 2*t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ 8*K by linarith) hr₀
    linarith only [h, hsmall, hd]
  have hc' := hc.trans (mul_le_mul_of_nonneg_right
    (show 4*N*d + 2*t + 1 ≤ 4*N*d + 2 by linarith only [ht₁]) hr₀)
  apply (le_div_iff₀ hN).2
  linarith only [mul_le_mul_of_nonneg_right hm hd, mul_le_mul_of_nonneg_right hc' hK₀,
    mul_le_mul_of_nonneg_right hsmall (mul_nonneg hN.le hd), hKr]

/-- Translation-invariant form of the dense-return inverse. The scale `N` and the
inverse density `K` are real; the gap and the nearest-integer witness are integral.
The scale condition is only linear in `K`. -/
theorem dense_return_of_span {S : Finset ℤ} {N K β γ w : ℝ} (hK : 1 ≤ K)
    (hN : 256*K ≤ N) (hspan : ∀ a ∈ S, ∀ b ∈ S, |(a : ℝ) - b| ≤ 4*N)
    (hcard : N/K ≤ (S.card : ℝ)) (hw : w ≤ 1/(256*K^2))
    (hhit : ∀ h ∈ S, NearInt (β*(h : ℝ) + γ) w) :
    ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ 8*K ∧ ∃ k : ℤ, |(s : ℝ)*β - k| ≤ 72*K^2*w/N := by
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hN₀ : 0 < N := lt_of_lt_of_le (by positivity : 0 < 256*K) hN
  have hm := (div_le_iff₀ hK₀).mp hcard
  obtain ⟨a, ha, b, hb, hab, hgap⟩ := exists_close_pair (by positivity : 0 ≤ 4*N)
    (by positivity : 0 < 8*K) (fun a ha b hb => (le_abs_self _).trans (hspan a ha b hb))
    (by linarith only [hm, hN, hK])
  let s := (b-a).toNat
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsZ : (s : ℤ) = b-a := by dsimp [s]; omega
  have hsR : (s : ℝ) = (b : ℝ)-a := by exact_mod_cast hsZ
  have hsu : (s : ℝ) ≤ 8*K := hsR ▸ hgap
  obtain ⟨ma, hma⟩ := hhit a ha
  obtain ⟨mb, hmb⟩ := hhit b hb
  let k := mb-ma
  let θ : ℝ := (s : ℝ)*β - k
  have hw₀ : 0 ≤ w := (abs_nonneg _).trans hma
  have hθ : |θ| ≤ 2*w := by
    dsimp only [θ, k]
    rw [hsR, Int.cast_sub, abs_le]
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp hma
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hmb
    constructor <;> linarith only [ha₁, ha₂, hb₁, hb₂]
  have hit (h : ℤ) (hh : h ∈ S) : NearInt (θ*(h : ℝ) + (s : ℝ)*γ) ((s : ℝ)*w) := by
    obtain ⟨m, hm'⟩ := hhit h hh
    refine ⟨(s : ℤ)*m - k*h, ?_⟩
    calc
      _ = |(s : ℝ)*(β*(h : ℝ) + γ - m)| := by
        congr 1
        dsimp only [θ]
        push_cast
        ring
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg s)]
        exact mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg s)
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hw₀
  have hc := count_affine_returns (by positivity : 0 ≤ 4*N) ht hspan hit
  exact ⟨s, hs, hsu, k, sharpen hK hN₀ hm hw₀ ((le_div_iff₀ (by positivity)).mp hw)
    (abs_nonneg θ) hθ ht (mul_le_mul_of_nonneg_right hsu hw₀) hc⟩

/-- Dense returns on the signed box `[-2*N,2*N]` give a denominator at most
`8*K` and error at most `72*K^2*w/N`. The intercept `γ` is arbitrary. -/
theorem dense_return {S : Finset ℤ} {N K β γ w : ℝ} (hK : 1 ≤ K)
    (hN : 256*K ≤ N) (hbox : ∀ h ∈ S, |(h : ℝ)| ≤ 2*N)
    (hcard : N/K ≤ (S.card : ℝ)) (hw : w ≤ 1/(256*K^2))
    (hhit : ∀ h ∈ S, NearInt (β*(h : ℝ) + γ) w) :
    ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ 8*K ∧ ∃ k : ℤ, |(s : ℝ)*β - k| ≤ 72*K^2*w/N := by
  apply dense_return_of_span hK hN _ hcard hw hhit
  intro a ha b hb
  calc
    |(a : ℝ) - b| ≤ |(a : ℝ) - 0| + |(0 : ℝ) - b| := abs_sub_le _ _ _
    _ ≤ _ := by simp only [sub_zero, zero_sub, abs_neg]; linarith only [hbox a ha, hbox b hb]

/-- Natural-scale version with an integer interval and a division-free cardinality
hypothesis (so no loss from truncated natural division). -/
theorem dense_return_nat {S : Finset ℤ} {N K : ℕ} {β γ w : ℝ} (hK : 0 < K)
    (hN : 256*K ≤ N) (hbox : S ⊆ Icc (-(2*(N : ℤ))) (2*(N : ℤ)))
    (hcard : N ≤ K*S.card) (hw : w ≤ 1/(256*(K : ℝ)^2))
    (hhit : ∀ h ∈ S, NearInt (β*(h : ℝ) + γ) w) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 8*K ∧ ∃ k : ℤ, |(s : ℝ)*β - k| ≤ 72*(K : ℝ)^2*w/N := by
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨s, hs, hu, k, hk⟩ := dense_return (K := (K : ℝ)) (N := (N : ℝ))
    (by exact_mod_cast hK) (by exact_mod_cast hN) (fun h hh => by
      rw [abs_le]
      exact_mod_cast mem_Icc.mp (hbox hh)) ((div_le_iff₀ hKr).2 (by
      rw [mul_comm]; exact_mod_cast hcard)) hw hhit
  exact ⟨s, hs, by exact_mod_cast hu, k, hk⟩

/-- Packet-sized signed box `|h| ≤ 4*N`. This rescales `N,K` together by two,
without changing the lower density hypothesis. -/
theorem dense_return_packet {S : Finset ℤ} {N K : ℕ} {β γ w : ℝ} (hK : 0 < K)
    (hN : 256*K ≤ N) (hbox : ∀ h ∈ S, |h| ≤ 4*(N : ℤ))
    (hcard : N ≤ K*S.card) (hw : w ≤ 1/(1024*(K : ℝ)^2))
    (hhit : ∀ h ∈ S, NearInt (β*(h : ℝ) + γ) w) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 16*K ∧ ∃ k : ℤ, |(s : ℝ)*β - k| ≤ 144*(K : ℝ)^2*w/N := by
  have hbox' : S ⊆ Icc (-(2*((2*N : ℕ) : ℤ))) (2*((2*N : ℕ) : ℤ)) := by
    intro h hh
    obtain ⟨hl, hu⟩ := abs_le.mp (hbox h hh)
    rw [mem_Icc]
    push_cast
    omega
  have hm : 2*N ≤ (2*K)*S.card := by simpa only [mul_assoc] using Nat.mul_le_mul_left 2 hcard
  have hw' : w ≤ 1/(256*((2*K : ℕ) : ℝ)^2) := by
    push_cast
    convert hw using 1
    ring
  obtain ⟨s, hs, hu, k, hk⟩ := dense_return_nat (by omega : 0 < 2*K) (by omega)
    hbox' hm hw' hhit
  refine ⟨s, hs, by omega, k, ?_⟩
  push_cast at hk
  convert hk using 1
  ring

/-- The same estimate with density `η` instead of its reciprocal `K`. -/
theorem dense_return_density {S : Finset ℤ} {N η β γ w : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hN : 256 ≤ η*N) (hbox : ∀ h ∈ S, |(h : ℝ)| ≤ 2*N)
    (hcard : η*N ≤ (S.card : ℝ)) (hw : w ≤ η^2/256)
    (hhit : ∀ h ∈ S, NearInt (β*(h : ℝ) + γ) w) :
    ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ 8/η ∧ ∃ k : ℤ, |(s : ℝ)*β - k| ≤ 72*w/(η^2*N) := by
  have hK : 1 ≤ 1/η := (le_div_iff₀ hη).2 (by simpa)
  have hN' : 256*(1/η) ≤ N := by
    rw [mul_one_div, div_le_iff₀ hη, mul_comm]; exact hN
  have hm : N/(1/η) ≤ (S.card : ℝ) := by simpa [div_div_eq_mul_div, mul_comm] using hcard
  have hw' : w ≤ 1/(256*(1/η)^2) := by
    convert hw using 1
    field_simp
  obtain ⟨s, hs, hu, k, hk⟩ := dense_return hK hN' hbox hm hw' hhit
  refine ⟨s, hs, by simpa only [mul_one_div] using hu, k, ?_⟩
  convert hk using 1
  ring

end Erdos773.DenseReturn
