import Submission.HereditaryCore713
import Submission.HereditaryDRC713
import Submission.HereditaryTies713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The actual robust relation beats the cubic DRC threshold
The support of the relation is a finite density-maximizing set. Crucially,
rectangles are bounded on their *union*, so no disjoint-sides hypothesis is used.
-/
namespace Erdos713.Hereditary
open Finset SimpleGraph OneSide
open scoped Classical
noncomputable section
variable {V : Type*}

private theorem sq_vol (s : Finset V) : (vol s)^2 = (s.card : ℝ)^3 := by
  rw [vol,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring

theorem weak_bound (G : SimpleGraph V) (s : Finset V) : (mass (weak G 4000) s s : ℝ) ≤ 100*vol s := by
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by unfold vol; positivity)
  rw [mul_pow,sq_vol]
  have h : (mass (weak G 4000) s s : ℝ)^2 ≤ 2*4000*(s.card : ℝ)^3 := by exact_mod_cast weak_mass_sq G 4000 s
  linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s.card) 3]

private theorem crop_scale {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 1000000 < L) :
    ∃ r : ℕ, 4000 ≤ r ∧ 4000*n ≤ r^2 ∧ 8*(r:ℝ) ≤ L * Real.sqrt n ∧ L * Real.sqrt n ≤ 16*r := by
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have root := Real.one_le_sqrt.mpr one
  have hnum : 1000000 < L * Real.sqrt n := lt_of_lt_of_le hL (le_mul_of_one_le_right (by linarith) root)
  let r := ⌊L * Real.sqrt n / 8⌋₊
  have low : L * Real.sqrt n / 8 < r + 1 := Nat.lt_floor_add_one _
  have high : (r : ℝ) ≤ L * Real.sqrt n / 8 := Nat.floor_le (by linarith)
  have h₁ : (4000 : ℝ) ≤ r := by linarith
  have h₂ : L * Real.sqrt n ≤ 16*r := by linarith
  refine ⟨r,by exact_mod_cast h₁,?_,by linarith,h₂⟩
  have h₃ : 64 * Real.sqrt n ≤ (r:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ L-1024 by linarith) (Real.sqrt_nonneg n)]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h₄
  exact_mod_cast (show (4000:ℝ)*n ≤ (r:ℝ)^2 by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem rect_scale {s R T : Finset V} {J : SimpleGraph V} {L : ℝ} (hL : 1000000 < L)
    (hRs : R ⊆ s) (hTs : T ⊆ s) (hRT : R.card ≤ T.card)
    (hmax : ∀ t ⊆ s, (mass J t t : ℝ) ≤ L*vol t) {r : ℕ}
    (hedge : r^2 ≤ mass J R T) (hs : 0 < s.card) (hr : L*Real.sqrt s.card ≤ 16*r) :
    200000*s.card^2 < T.card^3 := by
  let U := R ∪ T
  have hsU : U ⊆ s := union_subset hRs hTs
  have hU : (U.card : ℝ) ≤ 2*(T.card : ℝ) := by
    exact_mod_cast (show U.card ≤ 2*T.card by have := card_union_le R T; dsimp [U]; omega)
  have hsq : Real.sqrt U.card ≤ 2*Real.sqrt T.card := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; linarith [Nat.cast_nonneg (α := ℝ) T.card]
  have hv : vol U ≤ 4*(T.card : ℝ)*Real.sqrt T.card := calc
    _ ≤ (2*(T.card:ℝ))*(2*Real.sqrt T.card) := mul_le_mul hU hsq (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring
  have hmass : (r:ℝ)^2 ≤ mass J U U := by
    exact_mod_cast hedge.trans (mass_mono J subset_union_left subset_union_right)
  have Lpos : 0 < L := by linarith
  have high := (hmass.trans (hmax _ hsU)).trans (mul_le_mul_of_nonneg_left hv Lpos.le)
  have sqr := pow_le_pow_left₀ (mul_nonneg Lpos.le (Real.sqrt_nonneg _)) hr 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at sqr
  have small : L*(s.card:ℝ) ≤ 1024*(T.card : ℝ)*Real.sqrt T.card := by
    apply (le_of_mul_le_mul_left ?_ Lpos)
    nlinarith only [sqr,high]
  have pos : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have step := (mul_lt_mul_of_pos_right hL pos).trans_le small
  have hh : (1000000*(s.card:ℝ))^2 < (1024*(T.card:ℝ)*Real.sqrt T.card)^2 := pow_lt_pow_left₀ step (by positivity) (by decide)
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hh
  exact_mod_cast (show (200000:ℝ)*(s.card:ℝ)^2 < (T.card:ℝ)^3 by nlinarith only [hh,sq_nonneg (s.card:ℝ)])

/-- A large density of strong spines forces more than enough actual oriented
robust flags in some finite vertex set of the host. `200000` exceeds both
`47^3 + 11` and `48^3 + 11` for the concrete skeleton. -/
theorem robust_mass_of_strong {G : SimpleGraph V} (host : Finset V)
    (hdense : 1000000*vol host < (mass (strong G 4000) host host : ℝ)) :
    ∃ s ⊆ host, 200000*s.card^5 < (rowMass s (Robust G))^3 := by
  let J := strong G 4000
  obtain ⟨s,L,hsh,hs,hL,budget,hd⟩ := exists_dense_core J host _ (by norm_num) hdense
  obtain ⟨r,hr,hk,high,low⟩ := crop_scale (card_pos.mpr hs) hL
  have deg (h : V) (hh : h ∈ s) : 4*r ≤ (nb J s h).card := by
    have := hd h hh; exact_mod_cast (show (4:ℝ)*r ≤ (nb J s h).card by linarith)
  let row := fun h => (s.filter (Robust G h)).card
  have each (h : V) (hh : h ∈ s) : 200000*s.card^2 < (row h)^3 := by
    obtain ⟨R,hR,hc,he,hq⟩ := crop_row J s (by omega : 0 < r) hk deg hh
    let T := targets J s R 4000
    have hRT : R.card ≤ T.card := hc.trans_le hq
    have hT : T ⊆ s := filter_subset _ _
    have hR' : R ⊆ s := hR.trans (filter_subset _ _)
    have more := rect_scale hL hR' hT hRT budget he (card_pos.mpr hs) low
    have sub : T ⊆ s.filter (Robust G h) := by
      intro z hz; obtain ⟨hm,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm,robust_row hR hz' (fun x hx => by change 4000 ≤ (nb J s x).card; have := deg x hx; omega)⟩
    exact more.trans_le (Nat.pow_le_pow_left (card_le_card sub) _)
  obtain ⟨h,hh,hmin⟩ := exists_min_image s row hs
  have tot : s.card * row h ≤ rowMass s (Robust G) := calc
    _ = ∑ _x ∈ s, row h := by simp
    _ ≤ _ := sum_le_sum hmin
  refine ⟨s,hsh,?_⟩
  calc
    _ = s.card^3 * (200000*s.card^2) := by ring
    _ < s.card^3*(row h)^3 := Nat.mul_lt_mul_of_pos_left (each h hh) (pow_pos (card_pos.mpr hs) _)
    _ = (s.card*row h)^3 := (mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left tot _

end
end Erdos713.Hereditary
