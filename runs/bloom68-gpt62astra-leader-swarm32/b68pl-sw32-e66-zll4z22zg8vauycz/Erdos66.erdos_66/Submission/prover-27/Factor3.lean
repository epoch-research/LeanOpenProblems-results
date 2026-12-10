import Submission.Local

/-! Coordinates and uniform finite coloring contracts for a single prime wall factor. -/

open Finset Filter
namespace Erdos66.Roll.Factor3

/-- Natural-number version of the second coordinate prescribed by the `i`th parabola. -/
def decCoord (p : ℕ) (slope : ℕ → ℕ) (i x : ℕ) : ℕ :=
  (x^2 * (ZMod.val ((slope i : ZMod p)⁻¹))) % p

/-- Root in the first coordinate for an ordered pair of slopes. -/
def root (p : ℕ) (slope : ℕ → ℕ) (i j X Y x : ℕ) : Prop :=
  x < p ∧ (decCoord p slope i x + decCoord p slope j (complement p X x)) % p = Y

/-- Collision tests only the hue of the first endpoint. -/
def collision (p : ℕ) (slope : ℕ → ℕ) (hue : ℕ → ℕ → ℕ) (i j X Y : ℕ) : Prop :=
  ∃ x x', root p slope i j X Y x ∧ root p slope i j X Y x' ∧ x ≠ x' ∧ hue i x = hue i x'

/-- First labels among the collisions in one antidiagonal layer. -/
noncomputable def badLayer (p K : ℕ) (slope : ℕ → ℕ) (hue : ℕ → ℕ → ℕ)
    (X Y h : ℕ) : Finset ℕ := by
  classical
  exact (range K).filter (fun i ↦ i ≤ h ∧ h-i < K ∧ collision p slope hue i (h-i) X Y)

@[simp] theorem mem_badLayer {p K X Y h i : ℕ} {slope hue} :
    i ∈ badLayer p K slope hue X Y h ↔ i < K ∧ i ≤ h ∧ h-i < K ∧ collision p slope hue i (h-i) X Y := by
  classical simp [badLayer]

/-- Precise local palette and collision upper bounds, with an arbitrary slope list. -/
structure Hued (p K H C B : ℕ) (slope : ℕ → ℕ) where
  hue : ℕ → ℕ → ℕ
  palette : ℕ
  hue_lt : ∀ i x, hue i x < palette
  palette_le : palette^H ≤ p^C
  coll_le : ∀ X < p, ∀ Y < p, ∀ h, (badLayer p K slope hue X Y h).card ≤ B

/-- The local-prime hue theorem supplies exactly this proposition at all large primes. -/
def hueOK (p K H C : ℕ) (slope : ℕ → ℕ) : Prop :=
  Nonempty (Hued p K H C (4*Nat.sqrt H+3) slope)

theorem hueOK_iff {p K H C : ℕ} {slope : ℕ → ℕ} : hueOK p K H C slope ↔
    ∃ (hue : ℕ → ℕ → ℕ) (palette : ℕ), (∀ i x, hue i x < palette) ∧ palette^H ≤ p^C ∧
      ∀ X < p, ∀ Y < p, ∀ h, (badLayer p K slope hue X Y h).card ≤ 4 * Nat.sqrt H + 3 := by
  constructor
  · rintro ⟨h⟩; exact ⟨h.hue,h.palette,h.hue_lt,h.palette_le,h.coll_le⟩
  · rintro ⟨u,m,h1,h2,h3⟩; exact ⟨⟨u,m,h1,h2,h3⟩⟩

/-- All local notions agree definitionally with the rolling model's single-factor notions. -/
theorem model_root (M : Model) (c i j X Y x : ℕ) :
    M.root c i j X Y x ↔ root (M.p c) (M.slope c) i j X Y x := Iff.rfl

theorem model_collision (M : Model) (c i j X Y : ℕ) :
    M.collision c i j X Y ↔ collision (M.p c) (M.slope c) (M.hue c) i j X Y := Iff.rfl

open Classical in
theorem card_collision_model (M : Model) (c p K H C B : ℕ) (slope : ℕ → ℕ)
    (S : Hued p K H C B slope) (hp : M.p c = p) (hu : M.slope c = slope) (hh : M.hue c = S.hue)
    (X Y h : ℕ) (hx : X < p) (hy : Y < p) (A D : ℕ) (hA : A ≤ K) (hD : D ≤ K) :
    ((range A).filter (fun i ↦ i ≤ h ∧ h-i < D ∧ M.collision c i (h-i) X Y)).card ≤ B := by
  classical
  refine (card_le_card (t := badLayer p K slope S.hue X Y h) ?_).trans (S.coll_le X hx Y hy h)
  intro i hi
  rcases mem_filter.mp hi with ⟨hi,h1,h2,h3⟩
  exact mem_badLayer.mpr ⟨(mem_range.mp hi).trans_le hA,h1,h2.trans_le hD,
    by simpa only [model_collision,hp,hu,hh] using h3⟩

end Erdos66.Roll.Factor3
