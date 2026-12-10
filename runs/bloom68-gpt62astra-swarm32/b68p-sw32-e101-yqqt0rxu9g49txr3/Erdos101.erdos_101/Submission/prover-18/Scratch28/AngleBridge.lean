import Submission.Scratch28.NormalizeNearAxis
import Submission.EightRayAssembly5

/-!
# A dense strict-rank angle on the normalized countersequence

The line labels are the coefficient pairs in `D.S`, and the marked sites are the
pairs in `D.P`. Only the sites are thinned: the strict rank still uses all of `D.S`.
-/

noncomputable section
open scoped Classical
open Finset E101SpecBridge E101SlopeChart E101Reframe EightRayAssembly5

namespace E101AngleBridge

variable {k : ℝ} {q : Fin 4 → Fin (gridSize k + 1)} {D : OrderedDual}

/-- Membership in a palette cell tests the slope of the actual coefficient pair. -/
abbrev InBand (k : ℝ) (q : Fin 4 → Fin (gridSize k + 1)) (l : Pt) (i : Fin 4) : Prop :=
  l.1 ∈ Set.Icc (bandLo k (q i)) (bandHi k (q i))

theorem band_gap (H : QuantizedBands k q D) {l r : Pt} {i j : Fin 4}
    (hl : InBand k q l i) (hr : InBand k q r j) (hij : i < j) :
    aperture k / 2 ≤ r.1 - l.1 := by
  linarith only [hl.2, H.gap i j hij, hr.1]

/-- Even the closed cells have unique indices on the roster, since the gap is positive. -/
theorem unique_slot (hk : 0 < k) (H : QuantizedBands k q D) {l : Pt} (hl : l ∈ D.S) :
    ∃! i : Fin 4, InBand k q l i := by
  obtain ⟨i, hi⟩ := H.roster_covered l hl
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases lt_trichotomy j i with h | h | h
  · linarith only [band_gap H hj hi h, half_pos (aperture_pos hk)]
  · exact h
  · linarith only [band_gap H hi hj h, half_pos (aperture_pos hk)]

/-- One total name map for the entire palette, independent of the site and configuration.
Its value outside the union of the cells is immaterial. -/
def slotName (k : ℝ) (q : Fin 4 → Fin (gridSize k + 1)) (l : Pt) : Fin 4 :=
  if h : ∃ i, InBand k q l i then h.choose else 0

theorem slotName_mem (H : QuantizedBands k q D) {l : Pt} (hl : l ∈ D.S) :
    InBand k q l (slotName k q l) := by
  have h : ∃ i, InBand k q l i := H.roster_covered l hl
  simpa only [slotName, dif_pos h] using h.choose_spec

/-- The global name agrees with each of the physical marked occurrences. -/
theorem slotName_at (hk : 0 < k) (H : QuantizedBands k q D) {p : Pt} (hp : p ∈ D.P) (i : Fin 4) :
    slotName k q (D.l p i) = i :=
  (unique_slot hk H (D.on_slot p hp i).1).unique (slotName_mem H (D.on_slot p hp i).1) (H.slot p hp i)

/-- A roster line may occur at many sites, but always in the same slot. -/
theorem unique_active_slot (hk : 0 < k) (H : QuantizedBands k q D) {l : Pt} (hl : l ∈ D.S) :
    ∃! i : Fin 4, ∃ p ∈ D.P, D.l p i = l := by
  obtain ⟨p, hp, i, rfl⟩ := H.active l hl
  refine ⟨i, ⟨p, hp, rfl⟩, ?_⟩
  rintro j ⟨r, hr, he⟩
  rw [← slotName_at hk H hr j, he, slotName_at hk H hp i]

theorem slotName_gap (H : QuantizedBands k q D) (l : Pt) (hl : l ∈ D.S)
    (r : Pt) (hr : r ∈ D.S) (h : slotName k q l < slotName k q r) :
    aperture k / 2 ≤ r.1 - l.1 := band_gap H (slotName_mem H hl) (slotName_mem H hr) h

theorem slotName_four (hk : 0 < k) (H : QuantizedBands k q D) (p : Pt) (hp : p ∈ D.P) (i : Fin 4) :
    ∃ l ∈ D.S, slotName k q l = i ∧ p.2 = l.1 * p.1 + l.2 :=
  ⟨D.l p i, (D.on_slot p hp i).1, slotName_at hk H hp i, (D.on_slot p hp i).2⟩

/-- No relabelling or coordinate change: `A = D.S`, `events = D.P`, `pos = plane`. -/
def toConfig (hk : 0 < k) (H : QuantizedBands k q D) : Config Pt Pt 1 (aperture k / 2) :=
  Config.ofPairs D.S D.P Prod.fst Prod.snd (slotName k q) H.roster_bound
    (slotName_gap H) (slotName_four hk H) (fun p _ => D.cap p)

/-- Every genuine affine line in the *coefficient* plane contains at most four labels,
including after restriction to an arbitrary subroster. -/
def AffineDualCap (S : Finset Pt) : Prop :=
  ∀ T ⊆ S, ∀ A B C : ℝ, A ≠ 0 ∨ B ≠ 0 → (T.filter fun l => A * l.1 + B * l.2 = C).card ≤ 4

theorem affineDualCap (D : OrderedDual) : AffineDualCap D.S := by
  intro T hT A B C hAB
  rcases eq_or_ne B 0 with rfl | hB
  · -- A vertical line fixes the slope; slope injectivity even gives a cap of one.
    have hA : A ≠ 0 := by simpa using hAB
    refine le_trans (b := 1) (card_le_one.mpr ?_) (by decide)
    intro l hl r hr
    obtain ⟨hlT, hlC⟩ := mem_filter.mp hl
    obtain ⟨hrT, hrC⟩ := mem_filter.mp hr
    apply D.slope_inj (hT hlT) (hT hrT)
    apply (mul_right_inj' hA).mp
    simpa only [zero_mul, add_zero] using hlC.trans hrC.symm
  · -- Otherwise every label on this coefficient line passes through (A/B, C/B).
    apply le_trans (card_le_card ?_) (D.cap (A / B, C / B))
    intro l hl
    obtain ⟨hlT, hlC⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hT hlT, ?_⟩
    change C / B = l.1 * (A / B) + l.2
    rw [← hlC]
    field_simp [hB]

open E101FrontData Asymptotics Filter

/-- Spec negation gives a single palette and positive uniform density, secant factor
and offset. At least half the marked sites remain, with the strict raw angle at each
retained site for *every* Euclidean endpoint (including ties). -/
theorem of_spec_negation
    (hneg : ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) :
    ∃ k > 0, ∃ q : Fin 4 → Fin (gridSize k + 1), ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ K > (0 : ℝ),
    ∃ (D : ℕ → OrderedDual) (G : ℕ → Finset Pt), ∀ n,
      n ≤ (D n).S.card ∧ ρ * ((D n).S.card : ℝ)^2 ≤ (D n).P.card ∧ QuantizedBands k q (D n) ∧
      G n ⊆ (D n).P ∧ (D n).P.card ≤ 2 * (G n).card ∧ (ρ / 2) * ((D n).S.card : ℝ)^2 ≤ (G n).card ∧
      AffineDualCap (D n).S ∧ ∀ p ∈ G n, AngleAt (rawRank (D n).S Prod.fst Prod.snd) (plane p) δ K := by
  obtain ⟨k, hk, q, ρ, hρ, D, hD⟩ := E101Normalize.from_spec_negation hneg
  obtain ⟨δ, hδ, K, hK, h⟩ := uniform_dense_raw_angle (ι := Pt) (α := Pt)
    1 (aperture k / 2) ρ zero_le_one (half_pos (aperture_pos hk)) hρ
  have select (n : ℕ) : ∃ g ⊆ (D n).P, (D n).P.card ≤ 2 * g.card ∧
      ∀ p ∈ g, AngleAt (rawRank (D n).S Prod.fst Prod.snd) (plane p) δ K :=
    h (toConfig hk (hD n).2.2) (hD n).2.1
  choose G hsub hhalf hangle using select
  refine ⟨k, hk, q, ρ, hρ, δ, hδ, K, hK, D, G, fun n => ?_⟩
  have hhalf' : ((D n).P.card : ℝ) ≤ 2 * ((G n).card : ℝ) := by exact_mod_cast hhalf n
  exact ⟨(hD n).1, (hD n).2.1, (hD n).2.2, hsub n, hhalf n, by linarith only [(hD n).2.1, hhalf'],
    affineDualCap (D n), hangle n⟩

end E101AngleBridge
