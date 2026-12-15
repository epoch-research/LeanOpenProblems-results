import Mathlib

/-!
# Algebraic certificate for the four-cycle rounding obstruction

These are kernel-checked finite-dimensional lemmas underlying
`GlobalExchange184Research.md`, Sections 1–2.  They do **not** prove or
refute `Erdos184.erdos_184`, and this file does not import `Submission.Spec`.
The graph constructions, LP optimality, and cycle decompositions in the note
are separate mathematical arguments checked by the companion Python program.
-/

namespace GlobalExchange184

/-- Three pair-coverage equations force the unique half-integral solution. -/
theorem triangle_pairs_unique (a b c : ℚ)
    (hab : a + b = 1) (hac : a + c = 1) (hbc : b + c = 1) :
    a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 := by
  constructor
  · linarith
  constructor <;> linarith

/-- No signed-integer combination of three pair rows equals the all-ones row. -/
theorem triangle_pairs_not_integer (a b c : ℤ) :
    ¬ (a + b = 1 ∧ a + c = 1 ∧ b + c = 1) := by
  rintro ⟨hab, hac, hbc⟩
  omega

/-- Nor is the all-ones row in the binary span. -/
theorem triangle_pairs_not_binary :
    ∀ a b c : ZMod 2, ¬ (a + b = 1 ∧ a + c = 1 ∧ b + c = 1) := by
  decide

/-- Integer errors on the three edges of a label triangle total at least one. -/
theorem triangle_defect_lower (a b c : ℤ) :
    1 ≤ |a + b - 1| + |a + c - 1| + |b + c - 1| := by
  have h₁ : 0 ≤ |a + b - 1| := abs_nonneg _
  have h₂ : 0 ≤ |a + c - 1| := abs_nonneg _
  have h₃ : 0 ≤ |b + c - 1| := abs_nonneg _
  by_contra h
  have hz₁ : |a + b - 1| = 0 := by omega
  have hz₂ : |a + c - 1| = 0 := by omega
  have hz₃ : |b + c - 1| = 0 := by omega
  have he₁ : a + b = 1 := by have := abs_eq_zero.mp hz₁; omega
  have he₂ : a + c = 1 := by have := abs_eq_zero.mp hz₂; omega
  have he₃ : b + c = 1 := by have := abs_eq_zero.mp hz₃; omega
  exact triangle_pairs_not_integer a b c ⟨he₁, he₂, he₃⟩

/-- Unweighted signed-integer discrepancy for all six pairs of four labels. -/
def fourDefect (a b c d : ℤ) : ℤ :=
  |a+b-1| + |a+c-1| + |a+d-1| + |b+c-1| + |b+d-1| + |c+d-1|

/-- Double-count the four triangles of `K₄`: the six-pair defect is at least two. -/
theorem four_defect_lower (a b c d : ℤ) : 2 ≤ fourDefect a b c d := by
  have h₁ := triangle_defect_lower a b c
  have h₂ := triangle_defect_lower a b d
  have h₃ := triangle_defect_lower a c d
  have h₄ := triangle_defect_lower b c d
  dsimp [fourDefect]
  omega

/-- The lower bound two is attained by selecting the first two columns. -/
theorem four_defect_attained : fourDefect 1 1 0 0 = 2 := by
  norm_num [fourDefect]

/-- Weighted discrepancy, one multiplicity for each label pair. -/
def weightedFourDefect (a b c d w₁₂ w₁₃ w₁₄ w₂₃ w₂₄ w₃₄ : ℤ) : ℤ :=
  w₁₂*|a+b-1| + w₁₃*|a+c-1| + w₁₄*|a+d-1| +
  w₂₃*|b+c-1| + w₂₄*|b+d-1| + w₃₄*|c+d-1|

/-- If every pair class contains at least `w` edges, every signed-integer
rounding has `ℓ₁` error at least `2w`. -/
theorem weighted_defect_lower (a b c d w w₁₂ w₁₃ w₁₄ w₂₃ w₂₄ w₃₄ : ℤ)
    (hw : 0 ≤ w) (h₁₂ : w ≤ w₁₂) (h₁₃ : w ≤ w₁₃) (h₁₄ : w ≤ w₁₄)
    (h₂₃ : w ≤ w₂₃) (h₂₄ : w ≤ w₂₄) (h₃₄ : w ≤ w₃₄) :
    2*w ≤ weightedFourDefect a b c d w₁₂ w₁₃ w₁₄ w₂₃ w₂₄ w₃₄ := by
  have hbase := four_defect_lower a b c d
  have h₁ := mul_nonneg (sub_nonneg.mpr h₁₂) (abs_nonneg (a+b-1))
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁₃) (abs_nonneg (a+c-1))
  have h₃ := mul_nonneg (sub_nonneg.mpr h₁₄) (abs_nonneg (a+d-1))
  have h₄ := mul_nonneg (sub_nonneg.mpr h₂₃) (abs_nonneg (b+c-1))
  have h₅ := mul_nonneg (sub_nonneg.mpr h₂₄) (abs_nonneg (b+d-1))
  have h₆ := mul_nonneg (sub_nonneg.mpr h₃₄) (abs_nonneg (c+d-1))
  have h₇ := mul_nonneg hw (sub_nonneg.mpr hbase)
  dsimp [fourDefect] at h₇
  dsimp [weightedFourDefect]
  nlinarith

/-- If opposite pair classes both have minimum size `w`, selecting the first
    two columns attains the weighted lower bound. -/
theorem weighted_defect_attained (w w₁₃ w₁₄ w₂₃ w₂₄ : ℤ) :
    weightedFourDefect 1 1 0 0 w w₁₃ w₁₄ w₂₃ w₂₄ w = 2*w := by
  simp [weightedFourDefect]
  ring

/-! ## A concrete kernel-checked octahedral certificate

An unordered graph edge is encoded by its increasing pair of `Fin 6`
vertices.  `IsSixCircuit` witnesses a cyclic ordering with no repeated
vertex and exactly those six increasing edge pairs. -/

abbrev OctVertex := Fin 6
abbrev OctEdge := OctVertex × OctVertex

def increasingEdge (u v : OctVertex) : OctEdge :=
  if u ≤ v then (u, v) else (v, u)

def sixEdges (a b c d e f : OctVertex) : Finset OctEdge :=
  {increasingEdge a b, increasingEdge b c, increasingEdge c d,
   increasingEdge d e, increasingEdge e f, increasingEdge f a}

def IsSixCircuit (E : Finset OctEdge) : Prop :=
  ∃ a b c d e f : OctVertex,
    ([a,b,c,d,e,f] : List OctVertex).Nodup ∧ E = sixEdges a b c d e f

def octEdges : Finset OctEdge :=
  {(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)}

def octC₁ : Finset OctEdge := {(0,2),(0,5),(1,2),(1,4),(3,4),(3,5)}
def octC₂ : Finset OctEdge := {(0,2),(0,4),(1,3),(1,5),(2,5),(3,4)}
def octC₃ : Finset OctEdge := {(0,3),(0,5),(1,3),(1,4),(2,4),(2,5)}
def octC₄ : Finset OctEdge := {(0,3),(0,4),(1,2),(1,5),(2,4),(3,5)}
def octD  : Finset OctEdge := {(0,3),(0,4),(1,3),(1,5),(2,4),(2,5)}

/-- These are exactly the edges of `K₂,₂,₂`, encoded increasingly. -/
theorem oct_edges_characterization : ∀ u v : OctVertex,
    (u.val < v.val ∧ u.val / 2 ≠ v.val / 2) ↔ (u,v) ∈ octEdges := by
  decide

theorem octC₁_is_circuit : IsSixCircuit octC₁ := by
  refine ⟨0,2,1,4,3,5, ?_, ?_⟩ <;> decide

theorem octC₂_is_circuit : IsSixCircuit octC₂ := by
  refine ⟨0,2,5,1,3,4, ?_, ?_⟩ <;> decide

theorem octC₃_is_circuit : IsSixCircuit octC₃ := by
  refine ⟨0,3,1,4,2,5, ?_, ?_⟩ <;> decide

theorem octC₄_is_circuit : IsSixCircuit octC₄ := by
  refine ⟨0,3,5,1,2,4, ?_, ?_⟩ <;> decide

theorem octD_is_circuit : IsSixCircuit octD := by
  refine ⟨0,4,2,5,1,3, ?_, ?_⟩ <;> decide

/-- The actual integral partition of the base example. -/
theorem oct_actual_partition : Disjoint octC₁ octD ∧ octC₁ ∪ octD = octEdges := by
  decide

def octIndicator (C : Finset OctEdge) (e : OctEdge) : ℤ := if e ∈ C then 1 else 0

/-- Every edge is contained in exactly two of the prescribed four cycles. -/
theorem oct_half_coverage : ∀ e ∈ octEdges,
    octIndicator octC₁ e + octIndicator octC₂ e +
      octIndicator octC₃ e + octIndicator octC₄ e = 2 := by
  decide

/-- The new cycle is the half-signed combination, coordinate by coordinate. -/
theorem oct_half_exchange : ∀ e ∈ octEdges,
    2 * octIndicator octD e = -octIndicator octC₁ e + octIndicator octC₂ e +
       octIndicator octC₃ e + octIndicator octC₄ e := by
  decide

def octSignedSpan (a b c d : ℤ) (e : OctEdge) : ℤ :=
  a * octIndicator octC₁ e + b * octIndicator octC₂ e +
  c * octIndicator octC₃ e + d * octIndicator octC₄ e

/-- No signed integer combination of the prescribed support covers the graph. -/
theorem oct_not_in_integer_span :
    ¬ ∃ a b c d : ℤ, ∀ e ∈ octEdges, octSignedSpan a b c d e = 1 := by
  rintro ⟨a,b,c,d,h⟩
  have h₁₂ := h (0,2) (by decide)
  have h₁₃ := h (0,5) (by decide)
  have h₂₃ := h (1,3) (by decide)
  simp [octSignedSpan, octIndicator, octC₁, octC₂, octC₃, octC₄] at h₁₂ h₁₃ h₂₃
  exact triangle_pairs_not_integer a b c ⟨h₁₂, h₁₃, h₂₃⟩

def octBinaryIndicator (C : Finset OctEdge) (e : OctEdge) : ZMod 2 :=
  if e ∈ C then 1 else 0

def octBinarySpan (a b c d : ZMod 2) (e : OctEdge) : ZMod 2 :=
  a * octBinaryIndicator octC₁ e + b * octBinaryIndicator octC₂ e +
  c * octBinaryIndicator octC₃ e + d * octBinaryIndicator octC₄ e

/-- Even unrestricted symmetric differences of these whole four input
    circuits cannot give the target edge set. -/
theorem oct_not_in_binary_span :
    ¬ ∃ a b c d : ZMod 2, ∀ e ∈ octEdges, octBinarySpan a b c d e = 1 := by
  decide

/-- The new complementary Hamilton cycle is itself outside the binary span. -/
theorem octD_not_in_binary_span :
    ¬ ∃ a b c d : ZMod 2, ∀ e ∈ octEdges,
      octBinarySpan a b c d e = octBinaryIndicator octD e := by
  decide

#print axioms triangle_pairs_unique
#print axioms triangle_pairs_not_integer
#print axioms triangle_pairs_not_binary
#print axioms triangle_defect_lower
#print axioms four_defect_lower
#print axioms four_defect_attained
#print axioms weighted_defect_lower
#print axioms weighted_defect_attained
#print axioms oct_edges_characterization
#print axioms octC₁_is_circuit
#print axioms octC₂_is_circuit
#print axioms octC₃_is_circuit
#print axioms octC₄_is_circuit
#print axioms octD_is_circuit
#print axioms oct_actual_partition
#print axioms oct_half_coverage
#print axioms oct_half_exchange
#print axioms oct_not_in_integer_span
#print axioms oct_not_in_binary_span
#print axioms octD_not_in_binary_span

end GlobalExchange184
