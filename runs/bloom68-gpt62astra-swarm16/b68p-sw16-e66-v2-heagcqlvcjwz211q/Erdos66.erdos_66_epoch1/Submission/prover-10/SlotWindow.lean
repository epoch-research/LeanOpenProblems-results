import Submission.PrimeWindow
import Submission.MakeScalarSlot

/-! # Combining a fixed-sign field coloring with primes in logarithmic windows -/

namespace Erdos66.SlotWindow

open Filter Finset RankBudget SlotCertificate SignFamily MakeScalarSlot

/-- A fixed system of signs admits finite-field chart hues on all compatible large
primes. The exponent bound is integral: in particular there is no uniformity in
`K`, `m` or the implicit constant in the hue bound required here. -/
def HueLaw (K m : ℕ) (σ : Fin K → ℤ) : Prop :=
  ∃ C p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → 2*label K K < p →
    p ≡ 1 [MOD 8] → quadraticChar (ZMod p) (label K K : ℕ) = -1 →
    (∀ t : Fin K, quadraticChar (ZMod p) (label K t.val : ℕ) = σ t) →
    ∃ L N : ℕ, ∃ hue : Radix.Hue K p (Fin N), m^3 ≤ L ∧ N^L ≤ C*p^(2*m) ∧
      CollisionBound hue (4*((m:ℝ)+1))

/-- Choose the sign pattern before the arithmetic progression and the palette constants,
and bound the prime only afterwards. This avoids any circular size requirement. -/
theorem eventually_of_hueLaw (k : ℕ)
    (h : ∀ σ : Fin (K k) → ℤ, (∀ i, σ i=1 ∨ σ i= -1) → HueLaw (K k) (m k) σ) :
    ∀ᶠ X : ℝ in atTop, ∃ b : ℕ, 1 < b ∧ Good k b ∧ X ≤ Real.log b ∧ Real.log b ≤ 64*X := by
  obtain ⟨σ, M, a, hσ, hsum, hM, ha, hprog⟩ := choose_fixed (K k) (K_pos k)
  obtain ⟨C, p₀, hcolor⟩ := h σ hσ
  obtain ⟨p₁, hprof⟩ := eventually_atTop.mp (profile_eventually_of_hue_pow k C)
  let Y := max p₀ (max p₁ (2*label (K k) (K k)))
  filter_upwards [PrimeWindow.eventually_radix_between hM ha (K_pos k) (H_pos k) Y]
    with X hx
  obtain ⟨p,hp,hm,hY,hl,hu⟩ := hx
  have h0 : p₀ < p := (le_max_left ..).trans_lt hY
  have h1 : p₁ < p := ((le_max_left ..).trans (le_max_right ..)).trans_lt hY
  have h2 : 2*label (K k) (K k) < p := ((le_max_right ..).trans (le_max_right ..)).trans_lt hY
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h8,hη,hs⟩ := hprog p hm
  obtain ⟨L,N,hue,hL,hN,hmk⟩ := hcolor p h0 h2 h8 hη hs
  have hgood := good_mul h2 (signBound_of_fixed hsum hs) hue hmk (hprof p h1.le L N hL hN)
  have hb : p ≤ K k * p * H k * p := (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (K_pos _) hp.pos) (H_pos _)))
  exact ⟨_, hp.one_lt.trans_le hb, hgood, hl, hu⟩

end Erdos66.SlotWindow
