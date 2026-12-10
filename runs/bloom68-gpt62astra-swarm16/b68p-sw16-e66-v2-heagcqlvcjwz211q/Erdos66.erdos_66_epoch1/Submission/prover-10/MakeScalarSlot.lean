import Submission.SlotCertificate
import Submission.SlotSigns
import Submission.FixedSigns
import Submission.RadixPhysical
import Submission.LoopBound

/-! # From a colored prime chart to a physical scalar slot

The only information needed from the choice of the prime and the field coloring is a
signed antidiagonal bound, a bound on collisions in one borrow section, and a bound on
the hue alphabet. The natural-valued physical colors also contain the tag, guard and two
quarter-bin labels; `profile_eventually_of_hue_bound` pays for these additional labels.
-/

namespace Erdos66.MakeScalarSlot
open Finset Real Filter RankBudget SlotCertificate SignFamily SlotSigns Radix

/-- The signed antidiagonal estimate used by `SlotSigns.slot_error`. -/
abbrev SignBound (K p : ℕ) [Fact p.Prime] : Prop :=
  ∀ s : ℕ, (∑ ij ∈ anti K s, signed p (label K ij.1.val) * signed p (label K ij.2.val))^4 ≤
    500*(K:ℤ)^3

/-- Use the two sign conclusions from `SignFamily.choose_fixed` without choosing a new
set of signs (the field coloring may depend on the original choice). -/
theorem signBound_of_fixed {K p : ℕ} [Fact p.Prime] {e : Fin K → ℤ}
    (hsum : ∀ s, (∑ ij ∈ anti K s, e ij.1 * e ij.2)^4 ≤ 500*(K:ℤ)^3)
    (he : ∀ i : Fin K, quadraticChar (ZMod p) (label K i.val : ℕ) = e i) :
    SignBound K p := by
  intro s
  simpa only [signed, he] using hsum s

open Classical in
/-- Precisely the hypothesis `hm` of `RawSlot.ambiguous_card_le` for the chosen chart. -/
abbrev CollisionBound {K p N : ℕ} [Fact p.Prime] (hue : Fin K → Fin p → Fin N) (D : ℝ) : Prop :=
  ∀ (T : Fin K) (c : ℕ) (hc : c ≤ 1) e, e ≤ 1 → ∀ U V : Fin p,
    ((univ.filter fun t : Fin K ↦ borrow T.val t.val c = e ∧
      amb (chartFun K p) hue t (mate T t c hc) U V).card : ℝ) ≤ D

theorem CollisionBound.mono {K p N : ℕ} [Fact p.Prime] {hue : Fin K → Fin p → Fin N}
    {D E : ℝ} (h : CollisionBound hue D) (hle : D ≤ E) : CollisionBound hue E :=
  fun T c hc e he U V ↦ (h T c hc e he U V).trans hle

open Classical in
/-- Convenience for a coloring lemma stated with a natural (rather than real) bound. -/
theorem CollisionBound.of_nat {K p N d : ℕ} [Fact p.Prime] {hue : Fin K → Fin p → Fin N}
    {D : ℝ} (h : ∀ (T : Fin K) (c : ℕ) (hc : c ≤ 1) e, e ≤ 1 → ∀ U V : Fin p,
      (univ.filter fun t : Fin K ↦ borrow T.val t.val c = e ∧
        amb (chartFun K p) hue t (mate T t c hc) U V).card ≤ d) (hd : (d:ℝ) ≤ D) :
    CollisionBound hue D := fun T c hc e he U V ↦ (Nat.cast_le.mpr (h T c hc e he U V)).trans hd

/-- The physical palette has two bin labels, a tag, a guard, and one of the `N` hues. -/
noncomputable def paletteSize (k N : ℕ) : ℕ := 16 * K k * H k * N

/-- Entropy input at a *single* prime, in terms of the hue alphabet only. -/
abbrev ProfileBound (k p N : ℕ) : Prop :=
  ∀ r : ℕ, r ≤ k+4 → (r+1:ℝ)^2 * log (((1+2*(paletteSize k N)^2)^(2*G k) : ℕ):ℝ) ≤
    eps r * log p

/-- The prime threshold is chosen before `N` (which can depend on the prime). -/
theorem profile_eventually_of_hue_bound (k : ℕ) (C : ℝ) : ∀ᶠ p : ℕ in atTop,
    ∀ N : ℕ, (N:ℝ) ≤ C*(p:ℝ)^(16/(m k:ℝ)^2) → ProfileBound k p N := by
  let A : ℝ := 16 * (K k:ℝ) * H k
  filter_upwards [RankBudget.profile_eventually k (A*C)] with p hp
  intro N hN r hr
  apply hp r hr (G k) (paletteSize k N)
  · unfold G g; omega
  · calc (paletteSize k N : ℝ) = A * N := by simp [A, paletteSize]
         _ ≤ A * (C*(p:ℝ)^(16/(m k:ℝ)^2)) := mul_le_mul_of_nonneg_left hN (by dsimp [A]; positivity)
         _ = _ := (mul_assoc ..).symm

/-- The natural power bound supplied by a moment coloring suffices as well: take
`L = Moment.blockCount (m k)` and use `Moment.cube_le_blockCount`. This numerical
adapter does not require an import of the number-field or moment construction. -/
theorem profile_eventually_of_hue_pow (k C : ℕ) : ∀ᶠ p : ℕ in atTop,
    ∀ L N : ℕ, (m k)^3 ≤ L → N^L ≤ C*p^(2*m k) → ProfileBound k p N := by
  filter_upwards [profile_eventually_of_hue_bound k 1, eventually_ge_atTop C,
    eventually_ge_atTop (1:ℕ)] with p hprof hp hp1
  intro L N hL hN
  apply hprof
  rw [one_mul]
  by_cases hz : N = 0
  · subst N; simp only [Nat.cast_zero]; positivity
  have hpow : N^((m k)^3) ≤ p^(16*m k) := calc
    _ ≤ N^L := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) hL
    _ ≤ C * p^(2*m k) := hN
    _ ≤ p * p^(2*m k) := Nat.mul_le_mul_right _ hp
    _ = p^(2*m k+1) := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hp1 (by have := m_pos k; omega)
  apply le_of_pow_le_pow_left₀ (n := (m k)^3) (pow_ne_zero _ (m_pos k).ne') (by positivity)
  have hexp : (16/(m k:ℝ)^2) * (((m k)^3 : ℕ):ℝ) = ((16*m k : ℕ):ℝ) := by
    push_cast; field_simp [Nat.cast_ne_zero.mpr (m_pos k).ne']
  rw [← Real.rpow_mul_natCast (by positivity), hexp, Real.rpow_natCast]
  exact_mod_cast hpow

private theorem profile_of_le {k p N a : ℕ} (h : ProfileBound k p N) (ha : a ≤ paletteSize k N)
    (r : ℕ) (hr : r ≤ k+4) :
    (r+1:ℝ)^2 * log (((1+2*a^2)^(2*G k) : ℕ):ℝ) ≤ eps r * log p := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (sq_nonneg _)) (h r hr)
  exact_mod_cast Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha 2)) 1) (2*G k)

private theorem cast_g (k : ℕ) : (g k:ℝ) = (H k:ℝ)*K k := by simp [g, mul_comm]

private theorem close_cost (k : ℕ) : delta k * (g k:ℝ) = (K k:ℝ)*4 + H k*(10*(K k:ℝ)^(3/4:ℝ)) := by
  rw [delta, cast_g, div_mul_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (H_pos k).ne')
    (Nat.cast_ne_zero.mpr (K_pos k).ne'))]; ring

private theorem marked_cost (k : ℕ) : gamma k * (g k:ℝ) = 4 * (4*((m k:ℝ)+1)) * 2 * H k := by
  rw [gamma, g, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (K_pos k).ne')]; ring

section
variable {k p N : ℕ} [Fact p.Prime] (hp : 2*label (K k) (K k) < p) (hsign : SignBound (K k) p)
    (hue : Fin (K k) → Fin p → Fin N) (hm : CollisionBound hue (4*((m k:ℝ)+1)))
    (hprofile : ProfileBound k p N)
include hp hsign hue hm hprofile

/-- The certificate itself, with the original prime and the canonical integer mask and color. -/
noncomputable def make : ScalarSlot k (RawSlot.radix (K k) p (H k)) := by
  classical
  letI : NeZero (K k) := ⟨(K_pos _).ne'⟩
  letI : NeZero (H k) := ⟨(H_pos _).ne'⟩
  let f := chartFun (K k) p
  let S := RawSlot.digits (H:=H k) f
  let col := RawSlot.color (H:=H k) f hue
  have hb : ∀ t u X Y, sliceRep f t u X Y ≤ 2 := slice_chart_le_two hp
  refine {
    S := S
    col := col
    p := p
    prime := Fact.out
    base_eq := by unfold RawSlot.radix g; ring
    size_eq := by dsimp only [S]; rw [RawSlot.digits_card]; unfold g; ring
    bounded := fun _ hz ↦ RawSlot.digits_lt f hz
    close := ?_
    marked := ?_
    pinned := fun _ ha _ hu h₁ h₂ hc ↦ RawSlot.pinned f hue ha hu hc h₁ h₂
    fiber_le := ?_
    loops := ?_
    profile_log := ?_ }
  · intro n hn
    rw [close_cost, cast_g]
    exact RawSlot.row_close_of_slot (H:=H k) f (fun T X J Y _ hc ↦ slot_error hp hsign T X J Y hc)
      n hn (c:=0) (by decide)
  · intro n hn
    rw [marked_cost]
    exact RawSlot.ambiguous_card_le (H:=H k) f hue (by norm_num) hb hm n hn (c:=0) (by decide)
  · intro a _
    change (RawSlot.fiber S col a).card ≤ 2
    exact_mod_cast RawSlot.fiber_card_le (H:=H k) f hue (by norm_num) hb a
  · intro t c
    obtain ⟨V, hv, hV⟩ := RawSlot.loop_cover_of_chart (H:=H k) f hue (M:=16)
      (fun n _ hc ↦ LoopBound.slot_loop_cover (R:=2) f (fun u X Y ↦ hb u u X Y) n hc)
      t.val t.isLt (c:=c.val) (by omega)
    exact ⟨V, hv, fun a ha u hu he hc ↦ hV (a,u) (RawSlot.mem_row.mpr ⟨⟨ha,hu⟩,hc⟩) he⟩
  · apply profile_of_le hprofile
    simpa only [paletteSize, card_univ, Fintype.card_fin] using
      RawSlot.colors_card_le (H:=H k) f hue univ (fun _ _ ↦ mem_univ _)

/-- Fixed-prime adapter in the radix used by the digit chart. -/
theorem good_radix : Good k (RawSlot.radix (K k) p (H k)) := ⟨make hp hsign hue hm hprofile⟩

/-- Fixed-prime adapter in the product form used by the prime-window construction. -/
theorem good_mul : Good k (K k * p * H k * p) := by
  simpa only [RawSlot.radix, mul_assoc] using good_radix hp hsign hue hm hprofile

end

/-- Combined version for prime selection: the threshold depends only on the rank and the
constant in the hue bound, not on the prime, the hue alphabet, or the coloring. -/
theorem good_mul_eventually (k : ℕ) (C : ℝ) : ∀ᶠ p : ℕ in atTop,
    ∀ [Fact p.Prime], 2*label (K k) (K k) < p → SignBound (K k) p →
    ∀ (N : ℕ) (hue : Fin (K k) → Fin p → Fin N), CollisionBound hue (4*((m k:ℝ)+1)) →
      (N:ℝ) ≤ C*(p:ℝ)^(16/(m k:ℝ)^2) → Good k (K k * p * H k * p) := by
  filter_upwards [profile_eventually_of_hue_bound k C] with p h
  intro _ hp hsign N hue hm hN
  exact good_mul hp hsign hue hm (h N hN)

end Erdos66.MakeScalarSlot
