import Submission.Proof.W14.Center
import Submission.Proof.TopJoin3

/-! # Relative rational centers, polylogarithmic height, and signed interval holes -/

namespace CenterJoin28
open Filter Finset Real Pass31.Macro14 JacobJoin3
noncomputable section

/-- The relative height of the SAME pair returned by the secant argument, not of its
translation to the absolute interval. -/
def ht (X : ℕ) (u : ℤ) (v : ℕ) : ℝ := max 2 (max (v : ℝ) (|(u : ℝ)/v|/X))

abbrev onMass (X : ℕ) (l h : ℝ) (A u : ℤ) (v : ℕ) : ℝ :=
  ∑ p ∈ (band X l h).filter (fun p : ℕ => (p:ℤ) ∣ (v:ℤ)*(-A)-u), (1:ℝ)/p

abbrev offMass (a : ℝ) (X : ℕ) (A u : ℤ) (v : ℕ) : ℝ :=
  ∑ p ∈ (band X a (1/2)).filter (fun p : ℕ => ¬ (p:ℤ) ∣ (v:ℤ)*(-A)-u), (1:ℝ)/p

/-- All the fixed, tolerance-independent fields of `HasCenter`, for the relative labels `-A`. -/
structure Marked (X : ℕ) (A u : ℤ) (v : ℕ) : Prop where
  pos : 0 < v
  cop : IsCoprime u (v:ℤ)
  cap : ht X u v ≤ (X : ℝ) ^ (0.001 : ℝ)
  onHi : 1/160 ≤ onMass X 0.39 0.40 A u v
  onLo : 1/64 ≤ onMass X 0.15 0.16 A u v

theorem hasCenter_iff {a ν : ℝ} {X : ℕ} {A : ℤ} :
    HasCenter X a ν (fun _ => -A) ↔
      ∃ (u : ℤ) (v : ℕ), Marked X A u v ∧ offMass a X A u v ≤ ν := by
  constructor
  · rintro ⟨u, v, hv, hred, hcap, hoff, h1, h2⟩
    exact ⟨u, v, ⟨hv, hred, hcap, h1, h2⟩, hoff⟩
  · rintro ⟨u, v, ⟨hv, hred, hcap, h1, h2⟩, hoff⟩
    exact ⟨u, v, hv, hred, hcap, hoff, h1, h2⟩

theorem mem_halfBand {a : ℝ} {X p : ℕ} (hp : p.Prime) (hl : (X:ℝ)^a ≤ p)
    (hh : (p:ℝ) < Real.sqrt X) : p ∈ band (X:ℝ) a (1/2) :=
  mem_band.mpr ⟨hp, hl, by simpa only [Real.sqrt_eq_rpow] using hh⟩

theorem selectedOff_le_offMass {a : ℝ} {X : ℕ} {P : Finset ℕ} (A u : ℤ) (v : ℕ)
    (hP : ∀ p ∈ P, p.Prime) : selectedOff a X A u v P ≤ offMass a X A u v :=
  selectedOff_le A u v hP (fun _ hp hl hh => mem_halfBand hp hl hh)

/-- Actual output of the global fit-to-center law, still with arbitrary fixed precision. -/
abbrev NearLaw (a : ℝ) : Prop :=
  ∀ ν > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ),
    (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → Covers X A P →
    HasCenter X a ν (fun _ => -A)

/-- If the fitted-catalog stage is available, the original relative labels can always be
chosen constant `-A`: no CRT representative or rational height for `A` is needed. -/
theorem nearLaw_of_fits {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100) (hs : SlabLower (5/a))
    (hfit : ∀ ε > (0:ℝ), ∃ k : ℕ, 1 ≤ k ∧ ∃ B > (0:ℝ), ∀ᶠ X : ℕ in atTop,
      ∀ (A : ℤ) (P : Finset ℕ), (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X →
      Covers X A P → Fits X A B ε k) : NearLaw a := by
  intro ν hν
  obtain ⟨ε, hε, hc⟩ := near_center_of_fit ha ha' hν hs
  obtain ⟨k, hk, B, hB, hf⟩ := hfit ε hε
  filter_upwards [hc k hk B hB, hf] with X hX hfX
  intro A P hp hcard hcover
  exact hX A (fun _ => -A) (by intro p _; simp) (hfX A P hp hcard hcover)

/-- A single NATURAL exponent usable by every growing-modulus probe parameter. -/
structure Bounds (K X : ℕ) (u : ℤ) (v : ℕ) : Prop where
  den : (v : ℝ) ≤ (log X)^K
  num : |(u : ℝ)| ≤ (X : ℝ) * (log X)^K

/-- Physical height control at an arbitrary real exponent implies the required pair of
fixed natural-exponent bounds. Note the extra factor of `v` when bounding the numerator. -/
theorem bounds_of_ht {X v : ℕ} {u : ℤ} {E : ℝ} (hv : 0 < v) (hX : 0 < X)
    (hL : 1 ≤ log X) (h : ht X u v ≤ (log X)^E) : Bounds (2*⌈E⌉₊) X u v := by
  let K := ⌈E⌉₊
  have hcap : ht X u v ≤ (log X)^K := h.trans (calc
    (log X)^E ≤ (log X)^(K:ℝ) := rpow_le_rpow_of_exponent_le hL (Nat.le_ceil E)
    _ = (log X)^K := rpow_natCast ..)
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv
  have hX' : (0:ℝ) < X := Nat.cast_pos.mpr hX
  have hd : (v:ℝ) ≤ (log X)^K :=
    (le_max_of_le_right (le_max_left ..) : (v:ℝ) ≤ ht X u v).trans hcap
  have hq := (le_max_of_le_right (le_max_right ..) : |(u:ℝ)/v|/X ≤ ht X u v).trans hcap
  rw [abs_div, abs_of_nonneg hv'.le] at hq
  have hu := (div_le_iff₀ hv').mp ((div_le_iff₀ hX').mp hq)
  refine ⟨hd.trans (pow_le_pow_right₀ hL (by omega : K ≤ 2*K)), ?_⟩
  calc
    |(u:ℝ)| ≤ (log X)^K * X * v := hu
    _ ≤ (log X)^K * X * (log X)^K := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (X:ℝ) * (log X)^(2*⌈E⌉₊) := by rw [two_mul, pow_add]; dsimp [K]; ring

/-- The height theorem uses the fixed marker masses, independent of discarded off mass. -/
abbrev HeightLaw : Prop := ∃ E : ℝ, ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
  (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → Covers X A P →
  Marked X A u v → ht X u v ≤ (log X)^E

/-- Input to the sparse-off branch at a fixed common log exponent. The W9 tests live on
relative sites `n ∈ (0,X]`; a hole means some `A+n` is not covered in the absolute interval. -/
abbrev ProbeLaw (a : ℝ) : Prop := ∀ K : ℕ, ∃ ν > (0:ℝ), ∀ᶠ X : ℕ in atTop,
  ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ), (∀ p ∈ P, p.Prime) →
  (P.card : ℝ) ≤ Real.sqrt X → 0 < v → IsCoprime u (v:ℤ) → Bounds K X u v →
  selectedOff a X A u v P ≤ ν → ∃ n ∈ Ioc 0 (X:ℤ), ∀ p ∈ P, ¬ n ≡ -A [ZMOD (p:ℤ)]

abbrev SignedNoncover : Prop := ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ),
  (∀ p ∈ P, p.Prime) → (P.card : ℝ) ≤ Real.sqrt X → ¬ Covers X A P

/-- Direct adapter for a height lemma with separate denominator and numerator bounds. -/
theorem noncovers_of_bounds {a : ℝ} (hnear : NearLaw a)
    (hh : ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (u : ℤ) (v : ℕ),
      (∀ p ∈ P, p.Prime) → (P.card:ℝ) ≤ Real.sqrt X → Covers X A P →
      Marked X A u v → Bounds K X u v) (hp : ProbeLaw a) : SignedNoncover := by
  apply eventual_noncovers a (fun X => band X a (1/2)) Marked Bounds
  · exact Filter.Eventually.of_forall fun _ _ h l r => mem_halfBand h l r
  · intro ν hν
    filter_upwards [hnear ν hν] with X hX
    exact fun A P hP hcard hC => hasCenter_iff.mp (hX A P hP hcard hC)
  · exact hh
  · intro K
    obtain ⟨ν, hν, h⟩ := hp K
    refine ⟨ν, hν, ?_⟩
    filter_upwards [h] with X hX
    exact fun A P u v hP hcard hm => hX A P u v hP hcard hm.pos hm.cop

/-- The three physical laws imply precisely the signed no-cover input of the Jacobsthal wrapper. -/
theorem noncovers_of_center {a : ℝ} (hnear : NearLaw a) (hh : HeightLaw)
    (hp : ProbeLaw a) : SignedNoncover := by
  apply noncovers_of_bounds hnear _ hp
  obtain ⟨E, he⟩ := hh
  refine ⟨2*⌈E⌉₊, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1:ℕ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with X hE hX hL
  exact fun A P u v hP hcard hc hm => bounds_of_ht hm.pos hX hL (hE A P u v hP hcard hc hm)

end
end CenterJoin28
