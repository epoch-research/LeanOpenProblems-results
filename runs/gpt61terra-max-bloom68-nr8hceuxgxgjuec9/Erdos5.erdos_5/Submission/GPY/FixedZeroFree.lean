import Submission.GPY.SWComponents
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Qualitative finite-family zero-free strips

Mathlib proves that nonprincipal Dirichlet L-functions do not vanish on
`Re s ≥ 1`.  Compactness gives a slightly stronger *qualitative* statement:
for a fixed bound on the conductors and a fixed bounded height, there is a
common zero-free strip to the left of `Re s = 1`.

Crucially, the proof supplies no effective dependence of the strip width on
the conductor or height.  It therefore does not prove the quantitative
Siegel–Walfisz estimate required by the GPY/Bombieri–Vinogradov reduction.
-/

open Set Filter Complex Finset
open scoped Topology

set_option maxHeartbeats 2000000

namespace GPY.FixedZeroFree

/-- The compact segment of the line `Re s = 1` of height `U`. -/
noncomputable def lineSegment (U : ℝ) : Set ℂ :=
  (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) '' Set.Icc (-U) U

theorem lineSegment_compact (U : ℝ) : IsCompact (lineSegment U) := by
  unfold lineSegment
  apply isCompact_Icc.image
  fun_prop

theorem lineSegment_re {U : ℝ} {z : ℂ} (hz : z ∈ lineSegment U) : z.re = 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  simp

/-- On a compact segment of the `1`-line, a nonprincipal L-function has a
uniform neighborhood free of zeros. -/
theorem fixed_character_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ,
      1 - δ ≤ s.re → |s.im| ≤ U → DirichletCharacter.LFunction χ s ≠ 0 := by
  let Z : Set ℂ := {s | DirichletCharacter.LFunction χ s = 0}
  have hclosed : IsClosed Z := by
    change IsClosed ((DirichletCharacter.LFunction χ) ⁻¹' ({0} : Set ℂ))
    exact isClosed_singleton.preimage (DirichletCharacter.differentiable_LFunction hχ).continuous
  have hdisj : Disjoint (lineSegment U) Z := by
    apply Set.disjoint_left.mpr
    intro z hz hz0
    have hre := lineSegment_re hz
    have hn := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by linarith)
    exact hn hz0
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist (lineSegment_compact U) hclosed hdisj
  let δ : ℝ := (r : ℝ) / 2
  have hrR : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨δ, hδ, ?_⟩
  intro s hs hre
  by_cases hright : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hright
  · intro hz
    let z : ℂ := 1 + (s.im : ℂ) * Complex.I
    have hzline : z ∈ lineSegment U := by
      refine ⟨s.im, ?_, rfl⟩
      exact (abs_le.mp hre)
    have hsZ : s ∈ Z := hz
    have hsep' := hsep z hzline s hsZ
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hsep'
    have hdist : (r : ℝ) < dist z s :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg r)).mp hsep'
    have hdiff : z - s = ((1 - s.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z]
    have hdist' : dist z s = 1 - s.re := by
      rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    rw [hdist'] at hdist
    dsimp [δ] at hs
    linarith

/-- A bounded modulus, packaged so that its positivity is available as an
instance for the corresponding Dirichlet L-function. -/
abbrev BoundedModulus (Q : ℕ) := (Finset.Icc 2 Q : Finset ℕ)

instance boundedModulus_neZero {Q : ℕ} (q : BoundedModulus Q) : NeZero q.val :=
  ⟨by have := (Finset.mem_Icc.mp q.property).1; omega⟩

/-- A finite family of all characters at moduli in `[2,Q]`. -/
abbrev BoundedCharacters (Q : ℕ) :=
  Σ q : BoundedModulus Q, DirichletCharacter ℂ q.val

/-- Uniform zero-free strip for every nonprincipal character with modulus
at most a *fixed* `Q` and imaginary part at most a *fixed* `U`.  This is
qualitative and deliberately makes no assertion about how `δ` depends on
`Q` and `U`. -/
theorem finite_family_strip (Q : ℕ) (U : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ Q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ s : ℂ,
        1 - δ ≤ s.re → |s.im| ≤ U → DirichletCharacter.LFunction χ s ≠ 0 := by
  classical
  have hex : ∀ qc : BoundedCharacters Q, ∃ d : ℝ, 0 < d ∧
      (qc.2 ≠ 1 → ∀ s : ℂ, 1 - d ≤ s.re → |s.im| ≤ U →
        DirichletCharacter.LFunction qc.2 s ≠ 0) := by
    intro ⟨q, χ⟩
    by_cases hχ : χ = 1
    · exact ⟨1, by norm_num, by simp [hχ]⟩
    · obtain ⟨d, hd, hstrip⟩ := fixed_character_strip χ hχ U
      exact ⟨d, hd, fun _ => hstrip⟩
  choose d hd using hex
  let E : Finset ℝ := insert 1 (Finset.univ.image d)
  have hE : E.Nonempty := ⟨1, by simp [E]⟩
  let δ : ℝ := E.min' hE
  have hδ : 0 < δ := by
    have hm : δ ∈ E := Finset.min'_mem E hE
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]; norm_num
    · obtain ⟨qc, hqc, hval⟩ := Finset.mem_image.mp hm
      rw [← hval]
      exact (hd qc).1
  refine ⟨δ, hδ, ?_⟩
  intro q hq0 hq2 hqQ χ hχ s hs him
  let q' : BoundedModulus Q := ⟨q, Finset.mem_Icc.mpr ⟨hq2, hqQ⟩⟩
  let qc : BoundedCharacters Q := ⟨q', χ⟩
  have hmem : d qc ∈ E := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨qc, Finset.mem_univ _, rfl⟩)
  have hle : δ ≤ d qc := Finset.min'_le E _ hmem
  have hstrip := (hd qc).2 hχ s (by linarith) him
  exact hstrip

#print axioms lineSegment_compact
#print axioms fixed_character_strip
#print axioms finite_family_strip

end GPY.FixedZeroFree
