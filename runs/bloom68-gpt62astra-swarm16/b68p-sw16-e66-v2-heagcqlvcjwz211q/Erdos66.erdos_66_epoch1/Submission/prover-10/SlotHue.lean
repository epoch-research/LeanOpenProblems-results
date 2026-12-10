import Submission.RootHueOrder
import Submission.RootHueMirror
import Submission.SlotSigns
import Submission.RadixKeys
import Submission.PalettePower

/-! # Small hues for the affine parabolic slot

On a fixed tag-borrow section, the two ordinary tag indices have constant sum. The affine
labels therefore have constant sum as integers, and that sum is nonzero in the prime field.
We color each chart abscissa after dividing it by its own label. A collision in the radix
slot then gives the equal normalized hues required by the order mirror bound.
-/

namespace Erdos66.SlotHue

open Finset Radix SignFamily SlotSigns

open Classical in
/-- Natural-cardinality version of the local hypothesis for a physical slot. -/
abbrev CollisionBound {K p N : ℕ} [Fact p.Prime] (hue : Hue K p (Fin N)) (b : ℕ) : Prop :=
  ∀ (T : Fin K) (c : ℕ) (hc : c ≤ 1) e, e ≤ 1 → ∀ X Y : Fin p,
    (univ.filter fun t : Fin K ↦ borrow T.val t.val c = e ∧
      amb (chartFun K p) hue t (mate T t c hc) X Y).card ≤ b

/-- Integral coefficients, chosen before the prime and its reduction map. -/
private abbrev coeff {K : ℕ} (i : Fin K) : ℤ := label K i.val

private lemma natCast_ne_zero {p a : ℕ} (ha : 0 < a) (hlt : a < p) : (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt ha hlt

private lemma coeff_injective {K p : ℕ} (hp : 2 * label K K < p) :
    Function.Injective (fun i : Fin K ↦ (coeff i : ZMod p)) := by
  intro i j hij
  apply Fin.ext
  apply (label_strictMono K).injective
  have lt_p (t : Fin K) : label K t.val < p := by
    have := label_strictMono K t.isLt
    omega
  simpa only [coeff, Int.cast_natCast, ZMod.val_natCast_of_lt (lt_p i),
    ZMod.val_natCast_of_lt (lt_p j)] using congrArg ZMod.val hij

/-- A nonempty section gives a nonzero common field sum, including at a wraparound. -/
private lemma section_sum {K p : ℕ} (hp : 2 * label K K < p) (T : Fin K) {c e : ℕ}
    (hc : c ≤ 1) (I : Finset (Fin K)) (hne : I.Nonempty)
    (hb : ∀ i ∈ I, borrow T.val i.val c = e) :
    ∃ w : ZMod p, w ≠ 0 ∧ ∀ i ∈ I, (coeff i : ZMod p) + coeff (mate T i c hc) = w := by
  let s := T.val + K*e - c
  let W := stride K * (s+2) - 2
  have hsum (i : Fin K) (hi : i ∈ I) : label K i.val + label K (mate T i c hc).val = W :=
    labelSum_eq (by simpa only [hb i hi, s] using tag_sum_eq T i hc)
  obtain ⟨i, hi⟩ := hne
  refine ⟨W, natCast_ne_zero ?_ ?_, ?_⟩
  · rw [← hsum i hi]; exact add_pos (label_pos ..) (label_pos ..)
  · rw [← hsum i hi]
    have := label_strictMono K i.isLt
    have := label_strictMono K (mate T i c hc).isLt
    omega
  · intro j hj
    simp only [coeff, Int.cast_natCast, ← Nat.cast_add, hsum j hj]

private abbrev chartHue {K p N : ℕ} [Fact p.Prime] (hue : ZMod p → Fin N) : Hue K p (Fin N) :=
  fun t x ↦ hue (ZMod.finEquiv p x / (coeff t : ZMod p))

/-- Transport the two abscissas and their first hue equality; the other hue is not needed. -/
private lemma two_roots {K p N : ℕ} [Fact p.Prime] (hue : ZMod p → Fin N) (i j : Fin K)
    (X Y : Fin p) (h : amb (chartFun K p) (chartHue hue) i j X Y) :
    ∃ x x' : ZMod p, x ≠ x' ∧
      RootOrder.rootAt (coeff i : ZMod p) (coeff j) (ZMod.finEquiv p X) (ZMod.finEquiv p Y) x ∧
      RootOrder.rootAt (coeff i : ZMod p) (coeff j) (ZMod.finEquiv p X) (ZMod.finEquiv p Y) x' ∧
      hue (x / (coeff i : ZMod p)) = hue (x' / (coeff i : ZMod p)) := by
  obtain ⟨x, x', hne, hx, hx', hh, _⟩ := h
  have lift (y : Fin p) (hy : root (chartFun K p) i j X Y y) :
      RootOrder.rootAt (coeff i : ZMod p) (coeff j) (ZMod.finEquiv p X) (ZMod.finEquiv p Y)
        (ZMod.finEquiv p y) := by
    unfold root at hy
    simpa [RootOrder.rootAt, coeff, chartFun] using congrArg (ZMod.finEquiv p) hy
  exact ⟨_, _, (ZMod.finEquiv p).injective.ne hne, lift x hx, lift x' hx', hh⟩

/-- A positive fixed denominator survives reduction at every sufficiently large prime. -/
private lemma intCast_ne_zero {a : ℤ} {p : ℕ} (ha : 0 < a) (hlt : a.toNat < p) :
    (a : ZMod p) ≠ 0 := by
  have hcast : (a.toNat : ZMod p) = a := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le]
  rw [← hcast]
  exact natCast_ne_zero (by omega) hlt

/-- Fixed signs admit chart hues on every sufficiently large compatible prime. Both the order
and the palette constant are fixed before the prime is chosen. -/
theorem exists_hue_pow {K : ℕ} (m : ℕ) (hK : 0 < K) (hm : 0 < m) (σ : Fin K → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ C p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p → 2*label K K < p →
      quadraticChar (ZMod p) (label K K : ℕ) = -1 →
      (∀ i : Fin K, quadraticChar (ZMod p) (label K i.val : ℕ) = σ i) →
      ∃ N : ℕ, ∃ hue : Hue K p (Fin N), N^(Moment.blockCount m) ≤ C*p^(2*m) ∧
        CollisionBound hue (4*m) := by
  classical
  let η : ℤ := label K K
  obtain ⟨d⟩ := RootOrder.exists_data (RootOrder.rad coeff σ η)
  obtain ⟨C, q, hcolor⟩ := RootHue.order_color d (RootOrder.mult d) m hm
  let D := RootOrder.common coeff σ η
  have hD : 0 < D := RootOrder.common_pos
    (fun i ↦ by exact_mod_cast label_pos K i.val) (by dsimp [η]; exact_mod_cast label_pos K K)
  refine ⟨C, max q D.toNat, ?_⟩
  intro p _ hp hlabel hη hs
  have hs' (i : Fin K) : quadraticChar (ZMod p) (coeff i) = σ i := by
    simpa only [coeff, Int.cast_natCast] using hs i
  have hη' : quadraticChar (ZMod p) η = -1 := by
    simpa only [η, Int.cast_natCast] using hη
  have hu (i : Fin K) : (coeff i : ZMod p) ≠ 0 := by
    intro h0
    have hv : σ i = 0 := (hs' i).symm.trans (by rw [h0]; simp)
    rcases hσ i with h | h <;> omega
  have hD' : (D : ZMod p) ≠ 0 := intCast_ne_zero hD ((le_max_right ..).trans_lt hp)
  obtain ⟨ρ⟩ := d.specialize Fact.out (RootOrder.rad_isSquare coeff σ η hs' hη' hu)
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := label_strictMono K hK
    have := label_pos K 0
    exact_mod_cast natCast_ne_zero (by decide : 0 < 2) (show 2 < p by omega)
  obtain ⟨N, hue, hN, hcert⟩ := hcolor p ((le_max_left ..).trans_lt hp) h2 ρ
  refine ⟨N, chartHue hue, hN, ?_⟩
  intro T c hc e _ X Y
  let g (i : Fin K) := mate T i c hc
  let I := univ.filter fun i : Fin K ↦ borrow T.val i.val c = e ∧
    amb (chartFun K p) (chartHue hue) i (g i) X Y
  change I.card ≤ 4*m
  rcases I.eq_empty_or_nonempty with hI | hI
  · simp [hI]
  obtain ⟨w, hw, hsum⟩ := section_sum hlabel T hc I hI (fun i hi ↦ (mem_filter.mp hi).2.1)
  exact RootHue.mirror_bound d ρ hue hcert hu hD' (ZMod.finEquiv p X) (ZMod.finEquiv p Y)
    w hw g I hsum (coeff_injective hlabel).injOn
    (fun i hi ↦ two_roots hue i (g i) X Y (mem_filter.mp hi).2.2)

/-- Real palette bound in the form used for the scalar-slot profile. -/
theorem exists_hue {K : ℕ} (m : ℕ) (hK : 0 < K) (hm : 0 < m) (σ : Fin K → ℤ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ (C : ℝ) (p₀ : ℕ), ∀ (p : ℕ) [Fact p.Prime], p₀ < p → 2*label K K < p →
      quadraticChar (ZMod p) (label K K : ℕ) = -1 →
      (∀ i : Fin K, quadraticChar (ZMod p) (label K i.val : ℕ) = σ i) →
      ∃ N : ℕ, ∃ hue : Hue K p (Fin N), (N : ℝ) ≤ C*(p : ℝ)^(16/(m : ℝ)^2) ∧
        CollisionBound hue (4*m) := by
  obtain ⟨C, q, h⟩ := exists_hue_pow m hK hm σ hσ
  refine ⟨(C : ℝ)^(1/(m : ℝ)^3), q, ?_⟩
  intro p _ hp hlabel hη hs
  obtain ⟨N, hue, hN, hcoll⟩ := h p hp hlabel hη hs
  refine ⟨N, hue, ?_, hcoll⟩
  simpa only [Nat.cast_one, one_mul] using PalettePower.scaled_le_rpow_sixteen_div_sq
    hm (Nat.Prime.pos (Fact.out : p.Prime)) (Moment.cube_le_blockCount m) hN
    (B := 1) (A := N) (by simp)

end Erdos66.SlotHue
