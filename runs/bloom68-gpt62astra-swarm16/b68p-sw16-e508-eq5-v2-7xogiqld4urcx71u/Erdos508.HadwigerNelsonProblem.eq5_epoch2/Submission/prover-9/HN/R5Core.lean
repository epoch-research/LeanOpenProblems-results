import Submission.HN.R5Obstruction
import Submission.HN.R5Geometry

/-! # A finite complex list obstruction and its rim incidences

`W` and `complexEdges` use the indices and the certificate of `R5Obstruction`,
without any change of graph. `mem_complexEdges_iff` identifies the *entire* list
with the nonradial unit pairs in increasing index order. `no_r5_complex_lists`
can therefore be applied without referring to the integer encoding or the SAT proof.

The local sections below are indexed by **incidences**: they share one neighborhood
of zero but are not claimed to agree at a vertex shared by different edges.
No claim that a coloring produces lists is made here. -/

open Filter Topology ComplexConjugate
namespace R5Scratch

/-- The certified plane configuration in standard complex coordinates. -/
noncomputable def W (i : Fin 66) : ℂ := Complex.orthonormalBasisOneI.repr.symm (P i.val)

theorem W_injective : Function.Injective W :=
  Complex.orthonormalBasisOneI.repr.symm.injective.comp points_injective

theorem W_ne_zero (i : Fin 66) : W i ≠ 0 :=
  fun h => points_nonzero i i.isLt (Complex.orthonormalBasisOneI.repr.symm.map_eq_zero_iff.mp h)

theorem W_unit_iff (i : Fin 66) : ‖W i‖ = 1 ↔ i.val < 18 := by
  rw [W, LinearIsometryEquiv.norm_map]
  simpa only [dist_zero_right] using on_circle_iff i i.isLt

private theorem norm_sub_W (i j : Fin 66) : ‖W j - W i‖ = dist (P i) (P j) := by
  rw [← dist_eq_norm, W, W, LinearIsometryEquiv.dist_map, dist_comm]

private theorem W_mk (i : Fin 66) : W i = Complex.mk (P i 0) (P i 1) :=
  (Complex.orthonormalBasisOneI_repr_symm_apply _).trans (Complex.mk_eq_add_mul_I _ _).symm

private theorem im_W_mul_conj (i j : Fin 66) :
    (W j * conj (W i)).im = P i 0 * P j 1 - P i 1 * P j 0 := by
  rw [W_mk i, W_mk j]; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private theorem nonRadial_iff_im (i j : Fin 66) :
    Code.NonRadial (codeAt i) (codeAt j) ↔ (W j * conj (W i)).im ≠ 0 := by
  rw [im_W_mul_conj]
  refine ⟨Code.det_ne_zero, fun hd => (Code.nonRadial_iff _ _).mpr ?_⟩
  intro h
  have hcol : Collinear ℝ ({0,P i,P j} : Set Plane) := h
  obtain ⟨u,hu⟩ := (collinear_iff_of_mem (p₀ := (0:Plane)) (by simp : (0:Plane) ∈ ({0,P i,P j} : Set Plane))).mp hcol
  obtain ⟨a,ha⟩ := hu (P i) (by simp)
  obtain ⟨b,hb⟩ := hu (P j) (by simp)
  apply hd
  rw [ha,hb]; simp only [vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul]; ring

private def finEdge (e : ℕ × ℕ) : Fin 66 × Fin 66 := (Fin.ofNat 66 e.1, Fin.ofNat 66 e.2)
private def edgeVals (e : Fin 66 × Fin 66) : ℕ × ℕ := (e.1.val, e.2.val)

private theorem edgeVals_finEdge {e : ℕ × ℕ} (he : e ∈ edges) : edgeVals (finEdge e) = e := by
  obtain ⟨hs,hb,_⟩ := edge_checks.2 _ he
  exact Prod.ext (Nat.mod_eq_of_lt (lt_trans hs hb)) (Nat.mod_eq_of_lt hb)

/-- One oriented representative of each edge, with honest finite endpoints. -/
def complexEdges : List (Fin 66 × Fin 66) := edges.map finEdge

theorem complexEdges_length : complexEdges.length = 222 := (List.length_map _).trans counts.2.1

theorem complexEdges_nodup : complexEdges.Nodup := by
  refine List.Nodup.map_on ?_ edge_checks.1
  intro e he f hf h
  simpa only [edgeVals_finEdge he, edgeVals_finEdge hf] using congrArg edgeVals h

private theorem mem_complexEdges_val (i j : Fin 66) :
    (i,j) ∈ complexEdges ↔ (i.val,j.val) ∈ edges := by
  constructor
  · intro h
    obtain ⟨p,hp,heq⟩ := List.mem_map.mp h
    have hm : p = (i.val,j.val) := (edgeVals_finEdge hp).symm.trans (congrArg edgeVals heq)
    exact hm ▸ hp
  · intro h
    exact List.mem_map.mpr ⟨_,h,Prod.ext (Fin.ext <| Nat.mod_eq_of_lt i.isLt) (Fin.ext <| Nat.mod_eq_of_lt j.isLt)⟩

theorem complexEdge_geometry {i j : Fin 66} (he : (i,j) ∈ complexEdges) :
    i < j ∧ ‖W j - W i‖ = 1 ∧ (W j * conj (W i)).im ≠ 0 := by
  obtain ⟨hs,_,hd,hn,_⟩ := edge_checks.2 _ ((mem_complexEdges_val i j).mp he)
  exact ⟨hs, (norm_sub_W i j).trans ((Code.unit_iff _ _).mpr hd), (nonRadial_iff_im i j).mp hn⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Finite converse to the original certificate's `edge_checks`. Only exact
integer arithmetic is used here, not decidability of complex norm equalities. -/
private theorem check_complete : ∀ i j : Fin n, i < j → Code.UnitCheck (codeAt i) (codeAt j) →
    Code.NonRadial (codeAt i) (codeAt j) → (i.val,j.val) ∈ edges := by decide

/-- The 222 edges are exactly the nonradial unit pairs (not all unit pairs). -/
theorem mem_complexEdges_iff (i j : Fin 66) : (i,j) ∈ complexEdges ↔
    i < j ∧ ‖W j - W i‖ = 1 ∧ (W j * conj (W i)).im ≠ 0 := by
  refine ⟨complexEdge_geometry, ?_⟩
  rintro ⟨hs,hd,hn⟩
  exact (mem_complexEdges_val i j).mpr (check_complete i j hs
    ((Code.unit_iff _ _).mp ((norm_sub_W i j).symm.trans hd)) ((nonRadial_iff_im i j).mpr hn))

/-- Orientation-free adjacency on the same graph. -/
def CoreAdjacent (i j : Fin 66) : Prop := (i,j) ∈ complexEdges ∨ (j,i) ∈ complexEdges

private theorem swap_im (v w : ℂ) : (w * conj v).im = -(v * conj w).im := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

theorem coreAdjacent_geometry {i j : Fin 66} (h : CoreAdjacent i j) :
    ‖W j - W i‖ = 1 ∧ (W j * conj (W i)).im ≠ 0 := by
  rcases h with h|h
  · exact (complexEdge_geometry h).2
  · obtain ⟨_,hd,hr⟩ := complexEdge_geometry h
    exact ⟨(norm_sub_rev _ _).trans hd, by rw [swap_im]; simpa only [neg_ne_zero] using hr⟩

/-- `W i` as a unit point, given a rim index. -/
noncomputable def rimPoint (i : Fin 66) (hi : i.val < 18) : Circle :=
  ⟨W i, mem_sphere_zero_iff_norm.mpr ((W_unit_iff i).mpr hi)⟩

theorem rim_pair_relative_rotation {i j : Fin 66} (h : CoreAdjacent i j)
    (hi : i.val < 18) (hj : j.val < 18) :
    W j / W i = (Circle.exp (Real.pi/3) : ℂ) ∨ W j / W i = (Circle.exp (-(Real.pi/3)) : ℂ) :=
  R5Geometry.div_eq_rot60_or_neg ((W_unit_iff i).mpr hi) ((W_unit_iff j).mpr hj)
    (coreAdjacent_geometry h).1

theorem rim_pair_rotation {i j : Fin 66} (h : CoreAdjacent i j)
    (hi : i.val < 18) (hj : j.val < 18) :
    rimPoint j hj = Circle.exp (Real.pi/3) * rimPoint i hi ∨
    rimPoint j hj = Circle.exp (-(Real.pi/3)) * rimPoint i hi := by
  rcases rim_pair_relative_rotation h hi hj with he|he
  · exact Or.inl (Circle.ext ((div_eq_iff (W_ne_zero i)).mp he))
  · exact Or.inr (Circle.ext ((div_eq_iff (W_ne_zero i)).mp he))

/-- A distinguished rim end and any of its neighbors (either index order). -/
abbrev RimIncidence := {p : Fin 66 × Fin 66 // p.1.val < 18 ∧ CoreAdjacent p.1 p.2}

noncomputable def edgeLift (a : RimIncidence) : ℂ → Circle :=
  R5Geometry.circleLift (rimPoint a.1.1 a.2.1) (W a.1.2)

theorem measurable_edgeLift (a : RimIncidence) : @Measurable ℂ Circle _ (borel Circle) (edgeLift a) :=
  R5Geometry.measurable_circleLift _ _

theorem edgeLift_spec (a : RimIncidence) : edgeLift a 0 = rimPoint a.1.1 a.2.1 ∧
    ContinuousAt (edgeLift a) 0 ∧ ∀ᶠ e in 𝓝 (0:ℂ),
      ‖W a.1.2 + e - (edgeLift a e : ℂ)‖ = 1 ∧ 0 < ‖W a.1.2 + e‖ ∧ ‖W a.1.2 + e‖ < 2 :=
  R5Geometry.circleLift_spec _ _ (coreAdjacent_geometry a.2.2).1 (coreAdjacent_geometry a.2.2).2

/-- The finitely many incidence sections work on a single neighborhood of zero. -/
theorem eventually_all_edgeLifts : ∀ᶠ e in 𝓝 (0:ℂ), ∀ a : RimIncidence,
    ‖W a.1.2 + e - (edgeLift a e : ℂ)‖ = 1 ∧ 0 < ‖W a.1.2 + e‖ ∧ ‖W a.1.2 + e‖ < 2 :=
  eventually_all.mpr (fun a => (edgeLift_spec a).2.2)

/-- Metric-ball form of the common neighborhood, useful when choosing one displacement. -/
theorem exists_edgeLift_radius : ∃ δ > (0 : ℝ), ∀ e : ℂ, ‖e‖ < δ → ∀ a : RimIncidence,
    ‖W a.1.2 + e - (edgeLift a e : ℂ)‖ = 1 ∧ 0 < ‖W a.1.2 + e‖ ∧ ‖W a.1.2 + e‖ < 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp eventually_all_edgeLifts
  exact ⟨δ, hδ, fun e he => h (by simpa only [dist_zero_right] using he)⟩

/-- Contradiction using just the explicitly listed edges and the first 18 indices. -/
theorem no_r5_complex_edge_lists (A : Fin 66 → Set (Fin 5)) (one : ∀ i, (A i).Nonempty)
    (two : ∀ i : Fin 66, i.val < 18 → ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b)
    (apart : ∀ i j : Fin 66, (i,j) ∈ complexEdges → Disjoint (A i) (A j)) : False := by
  apply no_finite_lists A one two
  intro e he
  exact apart _ _ (List.mem_map.mpr ⟨e,he,rfl⟩)

/-- The same obstruction with solely complex-geometric hypotheses on the lists. -/
theorem no_r5_complex_lists (A : Fin 66 → Set (Fin 5)) (one : ∀ i, (A i).Nonempty)
    (two : ∀ i, ‖W i‖ = 1 → ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b)
    (apart : ∀ i j, ‖W j - W i‖ = 1 → (W j * conj (W i)).im ≠ 0 → Disjoint (A i) (A j)) : False := by
  apply no_r5_complex_edge_lists A one (fun i hi => two i ((W_unit_iff i).mpr hi))
  intro i j he
  exact apart i j (complexEdge_geometry he).2.1 (complexEdge_geometry he).2.2

/-- Separate the three hypotheses used by a rim/body lifting argument: ordinary
unit edges for body/body, transverse unit incidences for rim/body, and two fixed
rotations for rim/rim. Disjointness in just the increasing orientation suffices. -/
theorem no_r5_complex_lists_of_cases (A : Fin 66 → Set (Fin 5)) (one : ∀ i, (A i).Nonempty)
    (two : ∀ i : Fin 66, i.val < 18 → ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b)
    (body : ∀ i j : Fin 66, i < j → 18 ≤ i.val → 18 ≤ j.val → ‖W j - W i‖ = 1 →
      Disjoint (A i) (A j))
    (mixed : ∀ i j : Fin 66, i.val < 18 → 18 ≤ j.val → ‖W j - W i‖ = 1 →
      (W j * conj (W i)).im ≠ 0 → Disjoint (A i) (A j))
    (rim : ∀ i j : Fin 66, i < j → ∀ (hi : i.val < 18) (hj : j.val < 18),
      (rimPoint j hj = Circle.exp (Real.pi/3) * rimPoint i hi ∨
       rimPoint j hj = Circle.exp (-(Real.pi/3)) * rimPoint i hi) → Disjoint (A i) (A j)) : False := by
  apply no_r5_complex_edge_lists A one two
  intro i j he
  obtain ⟨hs, hd, ht⟩ := complexEdge_geometry he
  by_cases hi : i.val < 18
  · by_cases hj : j.val < 18
    · exact rim i j hs hi hj (rim_pair_rotation (Or.inl he) hi hj)
    · exact mixed i j hi (le_of_not_gt hj) hd ht
  · exact body i j hs (le_of_not_gt hi) ((le_of_not_gt hi).trans hs.le) hd

/-- A single witness statement for consumers that do not want to expose the
realization or the certificate's names at all. `E` has one copy per undirected edge. -/
theorem exists_r5_complex_core :
    ∃ (V : Fin 66 → ℂ) (E : List (Fin 66 × Fin 66)),
      Function.Injective V ∧ (∀ i, V i ≠ 0) ∧ (∀ i : Fin 66, ‖V i‖ = 1 ↔ i.val < 18) ∧
      E.Nodup ∧ E.length = 222 ∧
      (∀ i j, (i,j) ∈ E ↔ i < j ∧ ‖V j - V i‖ = 1 ∧ (V j * conj (V i)).im ≠ 0) ∧
      (∀ i j : Fin 66, (i,j) ∈ E → i.val < 18 → j.val < 18 →
        V j / V i = (Circle.exp (Real.pi/3) : ℂ) ∨ V j / V i = (Circle.exp (-(Real.pi/3)) : ℂ)) ∧
      ∀ A : Fin 66 → Set (Fin 5), (∀ i, (A i).Nonempty) →
        (∀ i : Fin 66, i.val < 18 → ∃ a ∈ A i, ∃ b ∈ A i, a ≠ b) →
        (∀ i j, (i,j) ∈ E → Disjoint (A i) (A j)) → False :=
  ⟨W, complexEdges, W_injective, W_ne_zero, W_unit_iff, complexEdges_nodup, complexEdges_length,
   mem_complexEdges_iff, fun _ _ he => rim_pair_relative_rotation (Or.inl he), no_r5_complex_edge_lists⟩

#print axioms W_injective
#print axioms W_ne_zero
#print axioms W_unit_iff
#print axioms complexEdges_length
#print axioms complexEdges_nodup
#print axioms mem_complexEdges_iff
#print axioms rim_pair_relative_rotation
#print axioms rim_pair_rotation
#print axioms measurable_edgeLift
#print axioms edgeLift_spec
#print axioms eventually_all_edgeLifts
#print axioms exists_edgeLift_radius
#print axioms no_r5_complex_edge_lists
#print axioms no_r5_complex_lists
#print axioms no_r5_complex_lists_of_cases
#print axioms exists_r5_complex_core

end R5Scratch
