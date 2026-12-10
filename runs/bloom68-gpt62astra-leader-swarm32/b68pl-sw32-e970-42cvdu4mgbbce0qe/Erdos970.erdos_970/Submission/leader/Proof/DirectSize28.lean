import Submission.Proof.FloorParam31
import Submission.Proof.ScaleAp28

/-! # The direct branch at the three arithmetic fields of a sourced cell

`NatBox.low_input` already converts the two-endpoint height to integer-box
coordinates. The low branch of `NatBox.on_radii`, rather than `Direct` alone,
supplies the length of the first cofactor. No assertion about a cell's signed
amplitudes or its coprimality is needed for these three fields.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Ledger28
open HostScale31 Filter

/-- The `long`, `small`, `height` fields of `ClipCell.Sourced`, in that order. -/
abbrev ClipCell.SourcedSizes (u : ClipCell) (κ X : ℝ) (Y v : ℕ) (A : ℤ)
    (i : ℕ × ℕ) (T : ℕ) : Prop :=
  κ * X ≤ Real.log (msize i) ∧ ((v * u.w : ℕ) : ℝ) ≤ X ^ T ∧
    |(A : ℝ)| + (v : ℝ) * Y ≤ X ^ T * (u.s * nsize i * msize i : ℕ)

/-- Consume the genuine low-input receipt, also the one returned by the
key schedule. `hw` identifies the *off* part; `hs` identifies the full frozen
matched part `D.s * D.p * D.p'`, not just the split factor `D.s`.
`hm, hn` identify low box axes, in first-amplitude, second-amplitude order. -/
theorem low_input_sizes {J T : ℕ} (hT : 108 * J ≤ T) {Y : ℕ}
    (hX : 1 ≤ Real.log Y) {D : NatBox}
    (hl : (12 / 25 : ℝ) * Real.log Y ≤ Real.log D.n)
    (h : D.LowInput Y ((Real.log Y) ^ J)) {u : ClipCell} {i : ℕ × ℕ}
    (hw : u.w = D.off) (hs : u.s = D.loBase)
    (hm : D.n = msize i) (hn : D.t = nsize i) :
    u.SourcedSizes (12 / 25) (Real.log Y) Y D.v D.A i T := by
  obtain ⟨hq, K, hK, hcap⟩ := h
  have budget (k : ℕ) (hk : k ≤ 108) : ((Real.log Y) ^ J) ^ k ≤ (Real.log Y) ^ T := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX ((Nat.mul_le_mul_left J hk).trans (by rwa [Nat.mul_comm J]))
  refine ⟨hm ▸ hl, ?_, ?_⟩
  · rw [hw]; exact hq.trans (budget 100 (by decide))
  · calc
      _ ≤ (K : ℝ) * ((D.loBase : ℝ) * D.n * D.t) := hcap
      _ ≤ (Real.log Y) ^ T * ((D.loBase : ℝ) * D.n * D.t) :=
        mul_le_mul_of_nonneg_right (hK.trans (budget 108 le_rfl)) (by positivity)
      _ = _ := by rw [hs, ← hm, ← hn]; push_cast; ring

/-- Raw f400 form: `hl` is the first conclusion of the low branch; `h` is
its `Direct` alternative. In particular no short-period or endpoint inequality
is an extra premise on the ledger side. -/
theorem direct_sizes {J T : ℕ} (hT : 108 * J ≤ T) {Y : ℕ}
    (hX : 1 ≤ Real.log Y) {D : NatBox} {δ : ℝ} (f : D.Factors Y ((Real.log Y) ^ J) δ)
    (hl : (Y : ℝ) ^ (12 / 25 : ℝ) ≤ D.box.n) (h : D.box.Direct Y ((Real.log Y) ^ J))
    {u : ClipCell} {i : ℕ × ℕ} (hw : u.w = D.off) (hs : u.s = D.loBase)
    (hm : D.n = msize i) (hn : D.t = nsize i) :
    u.SourcedSizes (12 / 25) (Real.log Y) Y D.v D.A i T := by
  have hY : 0 < (Y : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hX))
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hY _) hl
  rw [Real.log_rpow hY] at hlog
  exact low_input_sizes hT hX hlog (D.low_input f h) hw hs hm hn

/-- At the actual cut/upper radii, choose `κ = 12/25 > 0` and `T = 110*J`
*before* `Y` and the frozen data. The other two low alternatives are simply
passed through. This is a size conclusion, not a full `Sourced` assertion. -/
theorem sizes_on_radii (b δ₀ : ℝ) (J : ℕ) (hb : 0 ≤ b) (hJ : b + 3 ≤ (J : ℝ)) (hδ₀ : 0 < δ₀) :
    ∀ᶠ Y : ℕ in atTop, let X := Real.log (Y : ℝ)
      ∀ (D : NatBox) (δ : ℝ), δ₀ ≤ δ → δ ≤ 1 / 5000 → D.Factors Y (X ^ J) δ →
      D.Active Y δ ⌊Real.sqrt Y / X ^ (b + 2)⌋₊ ⌊Real.sqrt Y * X ^ b⌋₊ →
      D.box.q₀ ≤ (Y : ℝ) ^ (1 / 1250 : ℝ) →
      D.box.Far Y (X ^ J) ∨ D.box.Mid Y (X ^ J) ∨
        ∀ (u : ClipCell) (i : ℕ × ℕ), u.w = D.off → u.s = D.loBase →
        D.n = msize i → D.t = nsize i → u.SourcedSizes (12 / 25) X Y D.v D.A i (110 * J) := by
  have nc : Tendsto (fun Y : ℕ ↦ (Y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [nc.eventually (NatBox.on_radii b J δ₀ hb hJ hδ₀),
    (Real.tendsto_log_atTop.comp nc).eventually_ge_atTop 1] with Y hr hX
  dsimp only at hr ⊢
  simp only [Real.rpow_natCast] at hr
  intro D δ hδ hδ' f a hq
  obtain ⟨hl, _, hbranches⟩ := (hr D δ hδ hδ' f a).2 hq
  exact hbranches.imp_right (Or.imp_right fun h u i hw hs hm hn ↦
    direct_sizes (Nat.mul_le_mul_right J (by decide)) hX f hl h hw hs hm hn)

end Erdos970.Ledger28
