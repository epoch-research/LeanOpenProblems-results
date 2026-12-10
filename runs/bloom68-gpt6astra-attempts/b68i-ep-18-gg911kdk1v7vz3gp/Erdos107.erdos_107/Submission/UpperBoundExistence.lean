import Submission.UpperBoundRamsey
import Submission.UpperBoundGeometry

/-!
# The finite-existence part of the Erdős–Szekeres theorem

This file proves a finite upper bound for every `n`, hence nonemptiness of the
set whose infimum defines the ES function.  The bound is recursive and very
non-sharp: neither the classical binomial geometric bound nor the conjectural
`2^(n-2)+1` equality is asserted.  There is no import of `Submission.Spec`.
-/

open EuclideanGeometry GeometryCertificate

namespace UpperBound

/-- Color a finite set by positivity of every increasing triple in it. Only
three-element sets will be queried by the Ramsey theorem. -/
noncomputable def orientationColor {m : ℕ} (p : Fin m → ℝ²)
    (e : Finset (Fin m)) : Bool := by
  classical
  exact decide (∀ i ∈ e, ∀ j ∈ e, ∀ k ∈ e, i < j → j < k → 0 < det (p i) (p j) (p k))

/-- The universal definition of the color agrees with the orientation of the
unique increasing enumeration of a triple. -/
theorem orientationColor_triple {m : ℕ} (p : Fin m → ℝ²)
    (i j k : Fin m) (hij : i < j) (hjk : j < k) :
    orientationColor p {i, j, k} = decide (0 < det (p i) (p j) (p k)) := by
  classical
  have hh : (∀ a ∈ ({i, j, k} : Finset (Fin m)),
      ∀ b ∈ ({i, j, k} : Finset (Fin m)), ∀ c ∈ ({i, j, k} : Finset (Fin m)),
      a < b → b < c → 0 < det (p a) (p b) (p c)) ↔ 0 < det (p i) (p j) (p k) := by
    constructor
    · intro h
      exact h i (by simp) j (by simp) k (by simp) hij hjk
    · intro h a ha b hb c hc hab hbc
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> first | exact h | omega
  simp only [orientationColor, hh]

/-- Ramsey selection on arbitrary indexed points. No coordinate ordering or
coordinate transformation is needed. -/
theorem indexed_ES_upper {n m : ℕ} (hn : 3 ≤ n) (p : Fin m → ℝ²)
    (hp : Function.Injective p)
    (hgp : ∀ i j k, i < j → j < k → det (p i) (p j) (p k) ≠ 0)
    (hm : tripleBound n n ≤ m) : HasConvexNGon n (Set.range p) := by
  classical
  obtain ⟨S, _, hSc, b, hmono⟩ := homogeneous_triples n (orientationColor p)
    Finset.univ (by simpa using hm)
  let e : Fin n ↪o Fin m := S.orderEmbOfFin hSc
  let q : Fin n → ℝ² := fun i => p (e i)
  have he_mem (i : Fin n) : e i ∈ S := S.orderEmbOfFin_mem hSc i
  have hsign (i j k : Fin n) (hij : i < j) (hjk : j < k) :
      decide (0 < det (q i) (q j) (q k)) = b := by
    have hij' := e.strictMono hij
    have hjk' := e.strictMono hjk
    have hik' := e.strictMono (hij.trans hjk)
    have hcol := hmono {e i, e j, e k}
      (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff];
          exact ⟨he_mem i, he_mem j, he_mem k⟩)
      (by simp [Finset.card_insert_of_notMem, hij'.ne, hik'.ne, hjk'.ne])
    rw [orientationColor_triple p _ _ _ hij' hjk'] at hcol
    exact hcol
  have hconv : ConvexIndep (Set.range q) := by
    cases b with
    | false =>
      apply convexIndep_of_det_neg hn q
      intro i j k hij hjk
      have hno := of_decide_eq_false (hsign i j k hij hjk)
      have hne := hgp (e i) (e j) (e k) (e.strictMono hij) (e.strictMono hjk)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact hneg
      · exact (hno hpos).elim
    | true =>
      apply convexIndep_of_det_pos hn q
      intro i j k hij hjk
      exact of_decide_eq_true (hsign i j k hij hjk)
  have hq : Set.range q = (S.image p : Set ℝ²) := by
    rw [Finset.coe_image, ← S.range_orderEmbOfFin hSc]
    exact Set.range_comp p e
  refine ⟨S.image p, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp, hSc]
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i, rfl⟩
  · rwa [← hq]

/-- A finite upper bound for genuine finite sets in general position. This
stronger cardinal-inequality form immediately implies the exact-cardinality
form used in the definition of the ES function. -/
theorem classical_ES_upper_of_le {n : ℕ} (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hc : tripleBound n n ≤ pts.card) (hgp : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon n (pts : Set ℝ²) := by
  classical
  let p : Fin pts.card → ℝ² := fun i => (pts.equivFin.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp pts.equivFin.symm.injective
  have hmem (i : Fin pts.card) : p i ∈ (pts : Set ℝ²) := (pts.equivFin.symm i).property
  have hdet (i j k : Fin pts.card) (hij : i < j) (hjk : j < k) :
      det (p i) (p j) (p k) ≠ 0 :=
    det_ne_zero_of_nonTrilinear hgp (hmem i) (hmem j) (hmem k)
      (hp.ne hij.ne) (hp.ne hjk.ne) (hp.ne (hij.trans hjk).ne)
  have hrange : Set.range p = (pts : Set ℝ²) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact hmem i
    · intro hz
      refine ⟨pts.equivFin ⟨z, hz⟩, ?_⟩
      exact congrArg Subtype.val (pts.equivFin.symm_apply_apply ⟨z, hz⟩)
  have h := indexed_ES_upper hn p hp hdet hc
  rwa [hrange] at h

/-- A subset of a convex-independent set is convex-independent. -/
theorem convexIndep_mono {S T : Set ℝ²} (hT : ConvexIndep T) (hST : S ⊆ T) :
    ConvexIndep S := by
  intro a ha h
  apply hT a (hST ha)
  exact convexHull_mono (Set.sdiff_subset_sdiff_left hST) h

/-- Discarding vertices reduces the requested polygon size, including sizes
zero, one and two in the precise `HasConvexNGon` definition. -/
theorem hasConvexNGon_mono {n m : ℕ} {P : Set ℝ²} (h : HasConvexNGon m P)
    (hnm : n ≤ m) : HasConvexNGon n P := by
  classical
  obtain ⟨S, hSc, hSP, hconv⟩ := h
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq (hSc ▸ hnm)
  exact ⟨T, hTc, Set.Subset.trans hTS hSP, convexIndep_mono hconv hTS⟩

/-- The finite upper bound used for all natural `n`. The `max` only avoids
separate degenerate-size geometric arguments. -/
def upperBound (n : ℕ) : ℕ := tripleBound (max n 3) (max n 3)

/-- The requested standalone theorem, with an explicit recursive witness. -/
theorem classical_ES_upper (n : ℕ) (pts : Finset ℝ²)
    (hc : pts.card = upperBound n) (hgp : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon n (pts : Set ℝ²) := by
  have h := classical_ES_upper_of_le (le_max_right n 3) pts (by rw [hc]; rfl) hgp
  exact hasConvexNGon_mono h (le_max_left n 3)

/-- Classical finite existence, not the conjecturally sharp bound. -/
theorem classical_ES_exists : ∀ n : ℕ, ∃ N : ℕ,
    ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²) := by
  intro n
  exact ⟨upperBound n, classical_ES_upper n⟩

/-- The exact nonemptiness obligation for an `sInf` definition of the ES
function, stated without importing or editing `Submission.Spec`. -/
theorem classical_ES_cardSet_nonempty (n : ℕ) :
    {N : ℕ | ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²)}.Nonempty := classical_ES_exists n

/-- Nonemptiness makes the natural infimum an attained upper threshold. -/
theorem classical_ES_sInf_mem (n : ℕ) :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²)} ∈
    {N : ℕ | ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²)} :=
  Nat.sInf_mem (classical_ES_cardSet_nonempty n)

/-- The same natural infimum is bounded by the explicit recursive witness. -/
theorem classical_ES_sInf_le (n : ℕ) :
    sInf {N : ℕ | ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²)} ≤ upperBound n :=
  Nat.sInf_le (classical_ES_upper n)

end UpperBound

