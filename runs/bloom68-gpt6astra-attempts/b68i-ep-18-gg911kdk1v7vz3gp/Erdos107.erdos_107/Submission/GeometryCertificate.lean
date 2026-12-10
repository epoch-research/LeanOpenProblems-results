import FormalConjecturesUtil

/-!
# A certificate-soundness bridge for finite planar point configurations

This file is independent of `Submission.Spec`. It proves only conditional
soundness of integer determinant certificates, not the Erdős–Szekeres formula
or its negation. The geometric predicates are the actual predicates exported
by `FormalConjecturesUtil`.
-/

open EuclideanGeometry
open scoped BigOperators

namespace GeometryCertificate

/-- Signed twice-area of a real triangle. -/
def det (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Signed twice-area computed entirely in the integers. -/
def detZ (a b c : ℤ × ℤ) : ℤ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The standard embedding of integer coordinates into the Euclidean plane. -/
noncomputable def point (a : ℤ × ℤ) : ℝ² :=
  WithLp.toLp 2 ![(a.1 : ℝ), (a.2 : ℝ)]

@[simp] theorem point_zero (a : ℤ × ℤ) : point a 0 = (a.1 : ℝ) := rfl
@[simp] theorem point_one (a : ℤ × ℤ) : point a 1 = (a.2 : ℝ) := rfl

/-- Integer coordinates are not identified by the real embedding. -/
theorem point_injective : Function.Injective point := by
  intro a b h
  apply Prod.ext
  · have hx : (a.1 : ℝ) = (b.1 : ℝ) := congrArg (fun v : ℝ² => v 0) h
    exact_mod_cast hx
  · have hy : (a.2 : ℝ) = (b.2 : ℝ) := congrArg (fun v : ℝ² => v 1) h
    exact_mod_cast hy

@[simp] theorem det_point (a b c : ℤ × ℤ) :
    det (point a) (point b) (point c) = (detZ a b c : ℝ) := by
  simp [det, detZ]

/-- Collinearity forces the elementary coordinate determinant to vanish. -/
theorem det_eq_zero_of_collinear {a b c : ℝ²}
    (h : Collinear ℝ ({a, b, c} : Set ℝ²)) : det a b c = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set ℝ²))).mp h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨s, hs⟩ := hv c (by simp)
  rw [hr, hs]
  simp [det, vadd_eq_add]
  ring

/-- The basic determinant-to-noncollinearity bridge, for arbitrary real points. -/
theorem not_collinear_of_det_ne_zero {a b c : ℝ²} (h : det a b c ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
  fun hc => h (det_eq_zero_of_collinear hc)

theorem det_swap (a b c : ℝ²) : det b a c = -det a b c := by
  unfold det
  ring

/-- The three subtriangle areas add to the area of the original triangle. -/
theorem det_sum (a b c d : ℝ²) :
    det b c d + det c a d + det a b d = det a b c := by
  unfold det
  ring

/-- Explicit barycentric coordinate identity; no geometric oracle is used. -/
theorem barycentric_identity (a b c d : ℝ²) (h : det a b c ≠ 0) :
    (det b c d / det a b c) • a + (det c a d / det a b c) • b +
      (det a b d / det a b c) • c = d := by
  apply PiLp.ext
  intro i
  change det b c d / det a b c * a i + det c a d / det a b c * b i +
    det a b d / det a b c * c i = d i
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div, ← add_div, div_eq_iff h]
  fin_cases i
  · change det b c d * a 0 + det c a d * b 0 + det a b d * c 0 = d 0 * det a b c
    unfold det
    ring
  · change det b c d * a 1 + det c a d * b 1 + det a b d * c 1 = d 1 * det a b c
    unfold det
    ring

/-- Strictly positive barycentric coordinates, in the displayed vertex order. -/
def PositiveBarycentric (a b c d : ℝ²) : Prop :=
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
    u • a + v • b + w • c = d

/-- Three positive oriented edge determinants give strictly positive
barycentric coordinates (and in particular a nondegenerate triangle). -/
theorem positiveBarycentric_of_det_pos {a b c d : ℝ²}
    (hab : 0 < det a b d) (hbc : 0 < det b c d) (hca : 0 < det c a d) :
    PositiveBarycentric a b c d := by
  have hD : 0 < det a b c := by
    rw [← det_sum a b c d]
    positivity
  refine ⟨det b c d / det a b c, det c a d / det a b c,
    det a b d / det a b c, div_pos hbc hD, div_pos hca hD, div_pos hab hD, ?_,
    barycentric_identity a b c d hD.ne'⟩
  rw [← add_div, ← add_div, det_sum, div_self hD.ne']

/-- Positive barycentric coordinates imply membership in the triangle's convex hull. -/
theorem PositiveBarycentric.mem_convexHull {a b c d : ℝ²}
    (h : PositiveBarycentric a b c d) : d ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  obtain ⟨u, v, w, hu, hv, hw, hsum, hid⟩ := h
  apply mem_convexHull_of_exists_fintype ![u, v, w] ![a, b, c]
  · intro i
    fin_cases i <;> simp [le_of_lt hu, le_of_lt hv, le_of_lt hw]
  · simpa [Fin.sum_univ_three] using hsum
  · intro i
    fin_cases i <;> simp
  · simpa [Fin.sum_univ_three] using hid

/-- The positive-sign test used by a finite triangle-interior certificate. -/
theorem mem_convexHull_of_det_pos {a b c d : ℝ²}
    (hab : 0 < det a b d) (hbc : 0 < det b c d) (hca : 0 < det c a d) :
    d ∈ convexHull ℝ ({a, b, c} : Set ℝ²) :=
  (positiveBarycentric_of_det_pos hab hbc hca).mem_convexHull

/-- The test is orientation-independent: all three edge signs may be negative. -/
theorem mem_convexHull_of_det_neg {a b c d : ℝ²}
    (hab : det a b d < 0) (hbc : det b c d < 0) (hca : det c a d < 0) :
    d ∈ convexHull ℝ ({a, b, c} : Set ℝ²) := by
  have hac : 0 < det a c d := by rw [det_swap c a d]; linarith
  have hcb : 0 < det c b d := by rw [det_swap b c d]; linarith
  have hba : 0 < det b a d := by rw [det_swap a b d]; linarith
  simpa only [Set.pair_comm c b] using mem_convexHull_of_det_pos hac hcb hba

/-- Either common strict orientation of the three subtriangles is accepted. -/
def SameSignZ (a b c d : ℤ × ℤ) : Prop :=
  (0 < detZ a b d ∧ 0 < detZ b c d ∧ 0 < detZ c a d) ∨
  (detZ a b d < 0 ∧ detZ b c d < 0 ∧ detZ c a d < 0)

/-- Transfer the integer sign test through the real embedding. -/
theorem mem_convexHull_of_sameSignZ {a b c d : ℤ × ℤ} (h : SameSignZ a b c d) :
    point d ∈ convexHull ℝ ({point a, point b, point c} : Set ℝ²) := by
  rcases h with ⟨hab, hbc, hca⟩ | ⟨hab, hbc, hca⟩
  · apply mem_convexHull_of_det_pos <;> rw [det_point]
    · exact_mod_cast hab
    · exact_mod_cast hbc
    · exact_mod_cast hca
  · apply mem_convexHull_of_det_neg <;> rw [det_point]
    · exact_mod_cast hab
    · exact_mod_cast hbc
    · exact_mod_cast hca

/-- Six explicit inequalities expressing distinctness of four indices. -/
def FourDistinct {α : Type*} (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- Every triple of distinct indices has nonzero integer determinant. -/
def GeneralPositionZ {N : ℕ} (p : Fin N → ℤ × ℤ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → detZ (p a) (p b) (p c) ≠ 0

/-- An obstruction in every `k`-index subset: one of four distinct selected
points has the three same-sign edge determinants relative to the other three. -/
def InteriorObstruction {N : ℕ} (k : ℕ) (p : Fin N → ℤ × ℤ) : Prop :=
  ∀ s : Finset (Fin N), s.card = k →
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      FourDistinct a b c d ∧ SameSignZ (p a) (p b) (p c) (p d)

/-- The real point finset associated to the indexed integer configuration. -/
noncomputable def points {N : ℕ} (p : Fin N → ℤ × ℤ) : Finset ℝ² := by
  classical
  exact Finset.univ.image (fun i => point (p i))

/-- When at least three indices exist, general position already implies injectivity. -/
theorem injective_of_generalPositionZ {N : ℕ} {p : Fin N → ℤ × ℤ}
    (hN : 3 ≤ N) (hgp : GeneralPositionZ p) : Function.Injective p := by
  intro a b hab
  by_contra hne
  obtain ⟨c, hca, hcb⟩ := Fin.exists_ne_and_ne_of_two_lt a b (by omega)
  have hdet := hgp a b c hne hca.symm hcb.symm
  apply hdet
  simp [detZ, hab]

/-- Injectivity makes the image finset have exactly the specified number of points. -/
theorem points_card {N : ℕ} {p : Fin N → ℤ × ℤ} (hp : Function.Injective p) :
    (points p).card = N := by
  classical
  simpa [points, Function.comp_def] using
    Finset.card_image_of_injective (Finset.univ : Finset (Fin N)) (point_injective.comp hp)

/-- The certificate's integer general-position condition gives the actual
`NonTrilinear` predicate, without requiring any injectivity hypothesis here. -/
theorem points_nonTrilinear {N : ℕ} {p : Fin N → ℤ × ℤ}
    (hgp : GeneralPositionZ p) : NonTrilinear (points p : Set ℝ²) := by
  classical
  intro a ha b hb c hc hab hbc hac
  simp only [points, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ha hb hc
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb
  obtain ⟨l, rfl⟩ := hc
  have hij : i ≠ j := fun h => hab (congrArg (fun t => point (p t)) h)
  have hil : i ≠ l := fun h => hac (congrArg (fun t => point (p t)) h)
  have hjl : j ≠ l := fun h => hbc (congrArg (fun t => point (p t)) h)
  apply not_collinear_of_det_ne_zero
  rw [det_point]
  exact_mod_cast hgp i j l hij hil hjl

/-- A point in the hull of three other members contradicts precisely the
`ConvexIndep` predicate used by the target specification. -/
theorem not_convexIndep_of_triangle {s : Set ℝ²} {a b c d : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hull : d ∈ convexHull ℝ ({a, b, c} : Set ℝ²)) : ¬ ConvexIndep s := by
  intro hind
  apply hind d hd
  apply convexHull_mono (s := ({a, b, c} : Set ℝ²)) (t := s \ {d}) ?_ hull
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff,
    Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨⟨ha, had⟩, ⟨hb, hbd⟩, ⟨hc, hcd⟩⟩

/-- Lift an arbitrary candidate polygon finset back to its indices and apply
the four-point witness. This proves absence of *all* convex `k`-gons. -/
theorem points_not_hasConvexNGon {N k : ℕ} {p : Fin N → ℤ × ℤ}
    (hp : Function.Injective p) (hcert : InteriorObstruction k p) :
    ¬ HasConvexNGon k (points p : Set ℝ²) := by
  classical
  rintro ⟨S, hSk, hS, hind⟩
  have hpi : Function.Injective (fun i => point (p i)) := point_injective.comp hp
  have hS' : S ⊆ Finset.univ.image (fun i => point (p i)) := hS
  obtain ⟨s, hs⟩ := Finset.subset_univ_image_iff.mp hS'
  have hsk : s.card = k := by
    rw [← Finset.card_image_of_injective s hpi, hs, hSk]
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hfour, hsign⟩ := hcert s hsk
  obtain ⟨_, _, had, _, hbd, hcd⟩ := hfour
  have hm : ∀ i ∈ s, point (p i) ∈ (S : Set ℝ²) := by
    intro i hi
    rw [← hs]
    exact Finset.mem_image_of_mem _ hi
  exact not_convexIndep_of_triangle (hm a ha) (hm b hb) (hm c hc) (hm d hd)
    (hpi.ne had) (hpi.ne hbd) (hpi.ne hcd) (mem_convexHull_of_sameSignZ hsign) hind

/-- Universal soundness of an integer certificate. This is a conditional
bridge, not an assertion that a certificate of any specified ES size exists. -/
theorem certificate_sound {N k : ℕ} (p : Fin N → ℤ × ℤ)
    (hp : Function.Injective p) (hgp : GeneralPositionZ p)
    (hcert : InteriorObstruction k p) :
    (points p).card = N ∧ NonTrilinear (points p : Set ℝ²) ∧
      ¬ HasConvexNGon k (points p : Set ℝ²) :=
  ⟨points_card hp, points_nonTrilinear hgp, points_not_hasConvexNGon hp hcert⟩

/-- For `N ≥ 3`, nonzero triple determinants remove the need to separately
certify injectivity. -/
theorem certificate_sound_of_three_le {N k : ℕ} (p : Fin N → ℤ × ℤ)
    (hN : 3 ≤ N) (hgp : GeneralPositionZ p) (hcert : InteriorObstruction k p) :
    (points p).card = N ∧ NonTrilinear (points p : Set ℝ²) ∧
      ¬ HasConvexNGon k (points p : Set ℝ²) :=
  certificate_sound p (injective_of_generalPositionZ hN hgp) hgp hcert

/-- Optional packaging of the three finite certificate obligations. -/
structure Certificate {N : ℕ} (k : ℕ) (p : Fin N → ℤ × ℤ) : Prop where
  injective : Function.Injective p
  generalPosition : GeneralPositionZ p
  obstruction : InteriorObstruction k p

/-- Packaged version of universal soundness. -/
theorem Certificate.sound {N k : ℕ} {p : Fin N → ℤ × ℤ} (h : Certificate k p) :
    (points p).card = N ∧ NonTrilinear (points p : Set ℝ²) ∧
      ¬ HasConvexNGon k (points p : Set ℝ²) :=
  certificate_sound p h.injective h.generalPosition h.obstruction

/- ## Conditional exclusion of a proposed minimum value

These local definitions intentionally mirror the target's two elementary
number-theoretic definitions, but live only in `GeometryCertificate`.
The following lemmas do not require a theorem that `cardSet k` is nonempty.
-/

/-- A local copy of the cardinality property used to define the ES minimum. -/
def cardSet (k : ℕ) : Set ℕ :=
  {N | ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
    HasConvexNGon k (pts : Set ℝ²)}

/-- A local copy of the minimum, with the same `sInf` convention as the target. -/
noncomputable def f (k : ℕ) : ℕ := sInf (cardSet k)

/-- A positive number excluded from a set of naturals cannot be its infimum.
Positivity is essential: `sInf (∅ : Set ℕ) = 0`. This lemma can also be applied
directly to the parent's own `cardSet`, without using our local copies. -/
theorem nat_sInf_ne_of_not_mem {s : Set ℕ} {m : ℕ}
    (hm : 0 < m) (hnot : m ∉ s) : sInf s ≠ m := by
  intro heq
  have hpos : 0 < sInf s := by simpa only [heq] using hm
  have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
  exact hnot (heq ▸ hmem)

/-- Any explicit finite geometric counterexample excludes its size from `cardSet`. -/
theorem not_mem_cardSet_of_counterexample {k N : ℕ} (pts : Finset ℝ²)
    (hcard : pts.card = N) (hgp : NonTrilinear (pts : Set ℝ²))
    (hno : ¬ HasConvexNGon k (pts : Set ℝ²)) : N ∉ cardSet k := by
  intro hN
  exact hno (hN pts hcard hgp)

/-- Any positive-size geometric counterexample rules out that value of `f`. -/
theorem f_ne_of_counterexample {k N : ℕ} (pts : Finset ℝ²) (hN : 0 < N)
    (hcard : pts.card = N) (hgp : NonTrilinear (pts : Set ℝ²))
    (hno : ¬ HasConvexNGon k (pts : Set ℝ²)) : f k ≠ N :=
  nat_sInf_ne_of_not_mem hN (not_mem_cardSet_of_counterexample pts hcard hgp hno)

/-- Conditional only: a supplied counterexample at the proposed ES cardinality
would rule out that value. No such counterexample is supplied by this file. -/
theorem f_ne_formula_of_counterexample {n : ℕ} (pts : Finset ℝ²)
    (hcard : pts.card = 2 ^ (n - 2) + 1) (hgp : NonTrilinear (pts : Set ℝ²))
    (hno : ¬ HasConvexNGon n (pts : Set ℝ²)) : f n ≠ 2 ^ (n - 2) + 1 :=
  f_ne_of_counterexample pts (Nat.zero_lt_succ _) hcard hgp hno

/-- Connect a supplied finite integer certificate directly to the local minimum. -/
theorem Certificate.excludes_f_value {N k : ℕ} {p : Fin N → ℤ × ℤ}
    (h : Certificate k p) (hN : 0 < N) : f k ≠ N := by
  obtain ⟨hcard, hgp, hno⟩ := h.sound
  exact f_ne_of_counterexample (points p) hN hcard hgp hno

end GeometryCertificate
