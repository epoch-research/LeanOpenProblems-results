import Mathlib

/-! # Numerical prime collisions for weak lists (Common (13))

An owner is keyed by its actual abscissa, not by an abstract occurrence of a
prime. Menus and true glyphs live in the residue ring of the numerical target.
The affine congruence is needed **only at offered hits**: erased/nonunit
columns may simply have an empty menu. All probabilities are finite rationals.
-/

namespace Erdos970.Research.LinePack125
open Finset

structure OwnerBox where
  H : Finset ℕ
  a : ℕ → ℤ
  P : ℕ
  box : ∀ p ∈ H, P ≤ p ∧ p < 2 * P ∧ 0 ≤ a p ∧ a p < (p : ℤ)

structure Bank where
  Q : Finset ℕ
  prime : ∀ q ∈ Q, Nat.Prime q
  weight : ℕ → ℚ
  nonneg : ∀ q ∈ Q, 0 ≤ weight q
  total : ∑ q ∈ Q, weight q = 1

/-- In particular, the threshold for `uniform` is a fraction of the number of
actual primes, not a fraction of the number of integers in the dyad. -/
def Bank.uniform (Q : Finset ℕ) (h : Q.Nonempty) (hp : ∀ q ∈ Q, Nat.Prime q) : Bank where
  Q := Q
  prime := hp
  weight := fun _ => 1 / (Q.card : ℚ)
  nonneg := by intros; positivity
  total := by simp [h.card_ne_zero]

abbrev Glyph := (q : ℕ) → ℕ → ZMod q
abbrev Menu := (q : ℕ) → Finset (ZMod q)

def Compatible (X : OwnerBox) (B : Bank) (g : Glyph) (b : (q : ℕ) → ZMod q) (M : Menu) : Prop :=
  ∀ p ∈ X.H, ∀ q ∈ B.Q, g q p ∈ M q → (X.a p : ZMod q) + p * g q p = b q

def Width (B : Bank) (M : Menu) (S : ℕ) : Prop := ∀ q ∈ B.Q, (M q).card ≤ S

def Fits (B : Bank) (g : Glyph) (M : Menu) (ρ : ℚ) (p : ℕ) : Prop :=
  ρ ≤ ∑ q ∈ B.Q, if g q p ∈ M q then B.weight q else 0

instance (B : Bank) (g : Glyph) (M : Menu) (ρ : ℚ) (p : ℕ) : Decidable (Fits B g M ρ p) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- The signed affine determinant of the three *integer* points. -/
def det (a : ℕ → ℤ) (x y z : ℕ) : ℤ :=
  ((y : ℤ) - x) * (a z - a x) - ((z : ℤ) - x) * (a y - a x)

theorem sameSymbol_dvd_det {a : ℕ → ℤ} {q x y z : ℕ} {w b : ZMod q}
    (hx : (a x : ZMod q) + x * w = b) (hy : (a y : ZMod q) + y * w = b)
    (hz : (a z : ZMod q) + z * w = b) : (q : ℤ) ∣ det a x y z := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simp only [det, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linear_combination ((y : ZMod q) - x) * (hz - hx) - ((z : ZMod q) - x) * (hy - hx)

theorem OwnerBox.det_bound (X : OwnerBox) {x y z : ℕ} (hx : x ∈ X.H) (hy : y ∈ X.H)
    (hz : z ∈ X.H) : (det X.a x y z).natAbs ≤ 4 * X.P ^ 2 := by
  have dx {i j} (hi : i ∈ X.H) (hj : j ∈ X.H) : |(i : ℤ) - j| ≤ X.P := by
    obtain ⟨_, _, _, _⟩ := X.box i hi
    obtain ⟨_, _, _, _⟩ := X.box j hj
    exact abs_le.mpr ⟨by omega, by omega⟩
  have dy {i j} (hi : i ∈ X.H) (hj : j ∈ X.H) : |X.a i - X.a j| ≤ 2 * (X.P : ℤ) := by
    obtain ⟨_, _, _, _⟩ := X.box i hi
    obtain ⟨_, _, _, _⟩ := X.box j hj
    exact abs_le.mpr ⟨by omega, by omega⟩
  have h : |det X.a x y z| ≤ 4 * (X.P : ℤ)^2 := calc
    _ ≤ _ := abs_sub _ _
    _ = _ := by rw [abs_mul, abs_mul]
    _ ≤ (X.P : ℤ) * (2 * X.P) + X.P * (2 * X.P) := add_le_add
      (mul_le_mul (dx hy hx) (dy hz hx) (abs_nonneg _) (by positivity))
      (mul_le_mul (dx hz hx) (dy hy hx) (abs_nonneg _) (by positivity))
    _ = _ := by ring
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- No repeated prime receipts: the product of this whole set divides `|D|`.
`Nat.log Y` is the integer floor log to base `Y`. -/
theorem prime_receipts {R : Finset ℕ} {D : ℤ} {Y : ℕ} (hY : 1 < Y) (hD : D ≠ 0)
    (h : ∀ q ∈ R, Nat.Prime q ∧ Y ≤ q ∧ (q : ℤ) ∣ D) :
    (∏ q ∈ R, q) ∣ D.natAbs ∧ R.card ≤ Nat.log Y D.natAbs := by
  have hn : D.natAbs ≠ 0 := by simpa using hD
  have hs : R ⊆ D.natAbs.primeFactors := by
    intro q hq
    obtain ⟨hp, _, hd⟩ := h q hq
    exact Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd), hn⟩
  have hd := (prod_dvd_prod_of_subset R _ id hs).trans (Nat.prod_primeFactors_dvd D.natAbs)
  refine ⟨hd, Nat.le_log_of_pow_le hY ?_⟩
  calc Y ^ R.card = ∏ _q ∈ R, Y := by simp
       _ ≤ ∏ q ∈ R, q := prod_le_prod' fun q hq => (h q hq).2.1
       _ ≤ _ := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd

/-- The same symbol, at the same numerical target, and actually offered. -/
def common (B : Bank) (g : Glyph) (M : Menu) (x y z : ℕ) : Finset ℕ :=
  B.Q.filter fun q => g q x ∈ M q ∧ g q y = g q x ∧ g q z = g q x

structure Window (B : Bank) (Y : ℕ) (W : ℚ) : Prop where
  base : 1 < Y
  lower : ∀ q ∈ B.Q, Y ≤ q
  cap : ∀ q ∈ B.Q, B.weight q ≤ W

def collisionCap (X : OwnerBox) (Y : ℕ) (W : ℚ) : ℚ := Nat.log Y (4 * X.P ^ 2) * W

theorem common_prime_receipts {X : OwnerBox} {B : Bank} {g : Glyph} {M : Menu}
    {b : (q : ℕ) → ZMod q} (hc : Compatible X B g b M) {x y z : ℕ}
    (hx : x ∈ X.H) (hy : y ∈ X.H) (hz : z ∈ X.H) (hne : det X.a x y z ≠ 0)
    {Y : ℕ} (hY : 1 < Y) (hlo : ∀ q ∈ B.Q, Y ≤ q) :
    (∏ q ∈ common B g M x y z, q) ∣ (det X.a x y z).natAbs ∧
      (common B g M x y z).card ≤ Nat.log Y (4 * X.P ^ 2) := by
  have h := prime_receipts (R := common B g M x y z) hY hne (by
    intro q hq
    obtain ⟨hq, hm, h1, h2⟩ := mem_filter.mp hq
    exact ⟨B.prime _ hq, hlo _ hq, sameSymbol_dvd_det (hc _ hx _ hq hm)
      (h1 ▸ hc _ hy _ hq (h1 ▸ hm)) (h2 ▸ hc _ hz _ hq (h2 ▸ hm))⟩)
  exact ⟨h.1, h.2.trans (Nat.log_mono_right (X.det_bound hx hy hz))⟩

theorem common_mass_le {X : OwnerBox} {B : Bank} {g : Glyph} {M : Menu}
    {b : (q : ℕ) → ZMod q} (hc : Compatible X B g b M) {x y z : ℕ}
    (hx : x ∈ X.H) (hy : y ∈ X.H) (hz : z ∈ X.H) (hne : det X.a x y z ≠ 0)
    {Y : ℕ} {W : ℚ} (win : Window B Y W) :
    ∑ q ∈ common B g M x y z, B.weight q ≤ collisionCap X Y W := by
  obtain ⟨_, hk⟩ := common_prime_receipts hc hx hy hz hne win.base win.lower
  have hw : 0 ≤ W := by
    have hQ : B.Q.Nonempty := by
      by_contra! he
      have := B.total
      simp [he] at this
    obtain ⟨q, hq⟩ := hQ
    exact (B.nonneg q hq).trans (win.cap q hq)
  calc
    _ ≤ ∑ _q ∈ common B g M x y z, W := sum_le_sum fun _ h => win.cap _ (mem_filter.mp h).1
    _ = ((common B g M x y z).card : ℚ) * W := by simp [nsmul_eq_mul]
    _ ≤ collisionCap X Y W := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hw

end Erdos970.Research.LinePack125
