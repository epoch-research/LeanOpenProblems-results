import Submission.KeyBound

/-!
# Unit circles with a prescribed menu of orthocenters

A circle is counted once if it admits three distinct incident points of `P` whose
orthocenter belongs to `L`. For a witness triple with orthocenter `h`, put `e = h - r`.
When `e ≠ 0`, the ordered chord displacement `q - p` belongs to the intersection of
the radius-two circles centered at `e` and `-e`. When `e = 0`, the chord is a diameter.

`orthCount_le_sqrt` bounds the count by `(24 * L.card + 35) * P.card * Nat.sqrt P.card`.
In `uniform_orthCount` the menu may depend on the point configuration. Bounding its
*size* is a restriction: this does not prove the unrestricted three-rich circle conjecture.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104.OrthocenterKeys

noncomputable section

/-- Unit circles admitting a triangle from `P` whose orthocenter belongs to `L`.
Other points of `P` on the same circle are allowed. -/
def orthSpheres (L P : Finset ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
    p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∈ s ∧ q ∈ s ∧ r ∈ s ∧ p + q + r - (2 : ℕ) • s.center ∈ L}

@[simp] theorem mem_orthSpheres {L P : Finset ℝ²} {s : Sphere ℝ²} :
    s ∈ orthSpheres L P ↔ s.radius = 1 ∧ ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P,
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∈ s ∧ q ∈ s ∧ r ∈ s ∧ p + q + r - (2 : ℕ) • s.center ∈ L :=
  Iff.rfl

/-- Count circles, not choices of witnesses or orthocenters. -/
def orthCount (L P : Finset ℝ²) : ℕ := (orthSpheres L P).ncard

/-- With `d = q - p` and `e = h - r`, the two differences from `e` and `-e`
are doubled unit radius vectors. This identity also holds in the diameter case. -/
theorem displacement_norms {s : Sphere ℝ²} {p q r h : ℝ²}
    (hρ : s.radius = 1) (hp : p ∈ s) (hq : q ∈ s) (hh : h = p + q + r - (2 : ℕ) • s.center) :
    ‖(q - p) - (h - r)‖ = 2 ∧ ‖(q - p) + (h - r)‖ = 2 := by
  have hminus : (q - p) - (h - r) = (2 : ℕ) • (s.center - p) := by rw [hh]; abel
  have hplus : (q - p) + (h - r) = (2 : ℕ) • (q - s.center) := by rw [hh]; abel
  rw [hminus, hplus, RCLike.norm_nsmul ℝ, RCLike.norm_nsmul ℝ, ← dist_eq_norm, ← dist_eq_norm,
    mem_sphere'.mp hp, mem_sphere.mp hq, hρ]
  norm_num

private def candidateSet (e : ℝ²) : Set ℝ² := {d | e ≠ 0 ∧ ‖d - e‖ = 2 ∧ ‖d + e‖ = 2}

private theorem candidateSet_bound (e : ℝ²) :
    (candidateSet e).Finite ∧ (candidateSet e).ncard ≤ 2 := by
  apply (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp
  by_cases he : e = 0
  · simp [candidateSet, he]
  let a : Sphere ℝ² := ⟨e, 2⟩
  let b : Sphere ℝ² := ⟨-e, 2⟩
  have : IsAddTorsionFree ℝ² := .of_isTorsionFree ℝ ℝ²
  have hab : a ≠ b := fun h ↦ (self_ne_neg.mpr he) (congrArg Sphere.center h)
  refine (Set.encard_mono ?_).trans (sphere_inter_encard_le_two hab)
  intro d hd
  change dist d e = 2 ∧ dist d (-e) = 2
  simpa only [dist_eq_norm, sub_neg_eq_add] using hd.2

/-- The two-radius candidates in the whole plane; empty for `e = 0`. -/
def candidates (e : ℝ²) : Finset ℝ² := (candidateSet_bound e).1.toFinset

@[simp] theorem mem_candidates {e d : ℝ²} :
    d ∈ candidates e ↔ e ≠ 0 ∧ ‖d - e‖ = 2 ∧ ‖d + e‖ = 2 :=
  (candidateSet_bound e).1.mem_toFinset

theorem card_candidates_le_two (e : ℝ²) : (candidates e).card ≤ 2 :=
  (Set.ncard_eq_toFinset_card _ (candidateSet_bound e).1).symm.trans_le (candidateSet_bound e).2

/-- Displacement–witness keys from the non-diameter cases of all `(h,r) ∈ L × P`. -/
def keys (L P : Finset ℝ²) : Finset (ℝ² × ℝ²) :=
  (L ×ˢ P).biUnion fun z ↦ candidates (z.1 - z.2) ×ˢ {z.2}

@[simp] theorem mem_keys {L P : Finset ℝ²} {d r : ℝ²} :
    (d, r) ∈ keys L P ↔ r ∈ P ∧ ∃ h ∈ L, d ∈ candidates (h - r) := by
  constructor
  · intro hk
    obtain ⟨⟨h, r'⟩, hz, hk'⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨hh, hr'⟩ := Finset.mem_product.mp hz
    obtain ⟨hd, heq⟩ := Finset.mem_product.mp hk'
    obtain rfl : r = r' := Finset.mem_singleton.mp heq
    exact ⟨hr', h, hh, hd⟩
  · rintro ⟨hr, h, hh, hd⟩
    exact Finset.mem_biUnion.mpr ⟨(h, r), Finset.mem_product.mpr ⟨hh, hr⟩,
      Finset.mem_product.mpr ⟨hd, Finset.mem_singleton_self r⟩⟩

/-- At most two keys are generated for each ordered orthocenter–witness pair. -/
theorem card_keys_le (L P : Finset ℝ²) : (keys L P).card ≤ 2 * L.card * P.card := calc
  _ ≤ ∑ z ∈ L ×ˢ P, (candidates (z.1 - z.2) ×ˢ {z.2}).card := Finset.card_biUnion_le
  _ ≤ (L ×ˢ P).card * 2 := (L ×ˢ P).sum_le_card_nsmul _ _ fun z _ ↦ by
    simpa only [Finset.card_product, Finset.card_singleton, Nat.mul_one] using
      card_candidates_le_two (z.1 - z.2)
  _ = _ := by rw [Finset.card_product]; ring

/-- Each counted circle is hit by the keys or contains a diameter with both endpoints in `P`. -/
theorem orthSpheres_subset (L P : Finset ℝ²) :
    orthSpheres L P ⊆ WitnessKeys.hit (keys L P) P ∪ FixedChord.chordSpheres {2} P := by
  intro s hs
  obtain ⟨hρ, p, hp, q, hq, r, hr, hpq, _, _, hps, hqs, hrs, hL⟩ := mem_orthSpheres.mp hs
  let h := p + q + r - (2 : ℕ) • s.center
  obtain ⟨hminus, hplus⟩ := displacement_norms (r := r) (h := h) hρ hps hqs rfl
  by_cases he : h - r = 0
  · right
    have hd : dist p q = 2 := by
      rw [dist_comm, dist_eq_norm]
      simpa only [he, sub_zero] using hminus
    exact ⟨hρ, p, hp, q, hq, hpq, hps, hqs, Finset.mem_singleton.mpr hd⟩
  · left
    exact WitnessKeys.mem_hit.mpr ⟨hρ, p, hp, q, hq, hpq, hps, hqs, r, hrs,
      mem_keys.mpr ⟨hr, h, hL, mem_candidates.mpr ⟨he, hminus, hplus⟩⟩⟩

private theorem cover_finite (L P : Finset ℝ²) :
    (WitnessKeys.hit (keys L P) P ∪ FixedChord.chordSpheres {2} P).Finite :=
  (WitnessKeys.hit_finite _ P).union (FixedChord.chordSpheres_finite {2} P)

theorem orthSpheres_finite (L P : Finset ℝ²) : (orthSpheres L P).Finite :=
  (cover_finite L P).subset (orthSpheres_subset L P)

/-- For lower bounds it suffices to exhibit a finset of circles and witnesses for each. -/
theorem card_le_orthCount {L P : Finset ℝ²} {T : Finset (Sphere ℝ²)}
    (hT : ∀ s ∈ T, s ∈ orthSpheres L P) : T.card ≤ orthCount L P := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun s hs ↦ hT s hs) (orthSpheres_finite L P)

/-- The counting reduction does not require the two covering sets to be disjoint. -/
theorem orthCount_le_hit_add_chordCount (L P : Finset ℝ²) :
    orthCount L P ≤ (WitnessKeys.hit (keys L P) P).ncard + FixedChord.chordCount {2} P :=
  (Set.ncard_le_ncard (orthSpheres_subset L P) (cover_finite L P)).trans (Set.ncard_union_le ..)

private theorem diameterCount_le (P : Finset ℝ²) :
    FixedChord.chordCount {2} P ≤ 3 * P.card * Nat.sqrt P.card := by
  let n := P.card
  -- Account for the floor in the natural square root, including at `n = 0`.
  have hn : n ≤ 3 * (Nat.sqrt n) ^ 2 := by
    have := Nat.sqrt_le_add n
    have := Nat.le_mul_self (Nat.sqrt n)
    rw [sq]
    omega
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    FixedChord.chordCount {2} P ^ 2 ≤ 3 * n ^ 3 := by
      simpa [n] using FixedChord.chordCount_sq_le {2} P
    _ = 3 * n ^ 2 * n := by ring
    _ ≤ 3 * n ^ 2 * (3 * (Nat.sqrt n) ^ 2) := Nat.mul_le_mul_left _ hn
    _ = (3 * n * Nat.sqrt n) ^ 2 := by ring

/-- A quantitative `O((|L| + 1) n √n)` bound, with `n = P.card`. -/
theorem orthCount_le_sqrt (L P : Finset ℝ²) :
    orthCount L P ≤ (24 * L.card + 35) * P.card * Nat.sqrt P.card := calc
  _ ≤ (WitnessKeys.hit (keys L P) P).ncard + FixedChord.chordCount {2} P :=
    orthCount_le_hit_add_chordCount L P
  _ ≤ (12 * (keys L P).card + 32 * P.card) * Nat.sqrt P.card + 3 * P.card * Nat.sqrt P.card :=
    Nat.add_le_add (WitnessKeys.hit_ncard_le_sqrt _ P) (diameterCount_le P)
  _ ≤ (12 * (2 * L.card * P.card) + 32 * P.card) * Nat.sqrt P.card + 3 * P.card * Nat.sqrt P.card := by
    gcongr
    exact card_keys_le L P
  _ = _ := by ring

/-- Uniform little-o for bounded orthocenter menus. Only `d` and `k` enter the threshold;
`L` can be chosen after seeing `P`. -/
theorem uniform_orthCount (d k : ℕ) : ∃ N : ℕ, ∀ (L P : Finset ℝ²),
    L.card ≤ d → N ≤ P.card → k * orthCount L P ≤ P.card ^ 2 := by
  obtain ⟨N₁, h₁⟩ := WitnessKeys.uniform_hit (2 * d) (2 * k)
  obtain ⟨N₂, h₂⟩ := FixedChord.uniform_chordCount 1 (2 * k)
  refine ⟨max N₁ N₂, fun L P hL hN ↦ ?_⟩
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.mp hN
  have hkeys : (keys L P).card ≤ 2 * d * P.card := (card_keys_le L P).trans (by gcongr)
  have hh := h₁ P (keys L P) hn₁ hkeys
  have hc := h₂ {2} P ⟨by simp, hn₂⟩
  have h := Nat.mul_le_mul_left k (orthCount_le_hit_add_chordCount L P)
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at hh hc
  omega

open Filter in
/-- Along any growing family of configurations with eventually bounded menu size. -/
theorem isLittleO_orthCount {ι : Type*} {l : Filter ι} (L P : ι → Finset ℝ²)
    {d : ℕ} (hL : ∀ᶠ i in l, (L i).card ≤ d) (hP : Tendsto (fun i ↦ (P i).card) l atTop) :
    (fun i ↦ (orthCount (L i) (P i) : ℝ)) =o[l] (fun i ↦ ((P i).card : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_nat_mul_le]
  intro k
  obtain ⟨N, hN⟩ := uniform_orthCount d k
  filter_upwards [hL, tendsto_atTop.mp hP N] with i hi hNi
  simp only [Real.norm_natCast, norm_pow]
  exact_mod_cast hN (L i) (P i) hi hNi

end

end Erdos104.OrthocenterKeys
