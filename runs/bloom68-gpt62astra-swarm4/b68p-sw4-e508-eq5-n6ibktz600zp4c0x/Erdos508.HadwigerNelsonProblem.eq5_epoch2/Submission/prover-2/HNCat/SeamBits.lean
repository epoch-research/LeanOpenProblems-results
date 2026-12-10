import Submission.HNCat.SeamCore

/-!
# Alternating closed bit traces on the rim

A jump belongs to both closed bit traces. Its six orbit points require at
least four exceptional vertices: after identifying antipodes, the three
adjacent-edge conditions cover a triangle. Hence two interlacing jump orbits
cannot fit in a set of at most six exceptions.
-/

namespace HNCat

open Set
open scoped Real Topology

variable {M : OpenModel} {o : ℂ} {l m : Digit} (T : TriangleTrace M o l m)

local notation "α₆" => (π / 3 : ℝ)
local notation "γ" => circleMap 0 1

/-- The sixty-degree exchange holds on the two *closures*, including at jumps. -/
theorem TriangleTrace.mem_closure_B_shift (t : ℝ) (b : Bool) :
    t + α₆ ∈ closure (T.B b) ↔ t ∈ closure (T.B (!b)) := by
  let e := Homeomorph.addRight α₆
  have he : e ⁻¹' T.B b = T.B (!b) := Set.ext fun x => T.mem_B_shift x b
  change t ∈ e ⁻¹' closure (T.B b) ↔ _
  rw [e.preimage_closure, he]

private def jumps := closure (T.B false) ∩ closure (T.B true)

private theorem bit_cover : closure (T.B false) ∪ closure (T.B true) = univ := by
  rw [← closure_union, T.dense_union_B.closure_eq]

private theorem jumps_nonempty : (jumps T).Nonempty := by
  have meets (b : Bool) : (univ ∩ closure (T.B b)).Nonempty := by
    rw [univ_inter, closure_nonempty_iff]; exact T.nonempty_B b
  simpa only [univ_inter, jumps] using isPreconnected_closed_iff.mp
    (isPreconnected_univ (α := ℝ)) _ _ isClosed_closure isClosed_closure
    (by simp [bit_cover T]) (meets false) (meets true)

private theorem jumps_shift (t : ℝ) : t + α₆ ∈ jumps T ↔ t ∈ jumps T := by
  simp only [jumps, mem_inter_iff, T.mem_closure_B_shift, Bool.not_false, Bool.not_true, and_comm]

private noncomputable def turn (x : ℝ) (n : ℕ) := x + n * α₆

private theorem turn_succ (x : ℝ) (n : ℕ) : turn x (n + 1) = turn x n + α₆ := by
  simp [turn, add_mul, add_assoc]

private theorem jumps_turn {x : ℝ} (hx : x ∈ jumps T) (n : ℕ) : turn x n ∈ jumps T := by
  induction n with
  | zero => simpa [turn] using hx
  | succ n ih => exact (turn_succ x n) ▸ (jumps_shift T _).mpr ih

private noncomputable def vertex (x : ℝ) (i : Fin 6) := γ (turn x i.val)

/-- On six indices, opposite membership and three covered consecutive edges
force at least two opposite pairs. This is a finite, kernel-decided lemma. -/
private theorem six_cover : ∀ S : Finset (Fin 6),
    (0 ∈ S ∨ 1 ∈ S) → (1 ∈ S ∨ 2 ∈ S) → (2 ∈ S ∨ 3 ∈ S) →
    (0 ∈ S ↔ 3 ∈ S) → (1 ∈ S ↔ 4 ∈ S) → (2 ∈ S ↔ 5 ∈ S) → 4 ≤ S.card := by decide

private theorem four_vertices (E : Finset ℂ) (antip : ∀ z, z ∈ E ↔ -z ∈ E)
    (free : ∀ t, γ t ∉ E → γ (t + α₆) ∉ E → NoJump M T t) {x : ℝ} (hx : x ∈ jumps T) :
    ∃ S : Finset (Fin 6), 4 ≤ S.card ∧ ∀ i ∈ S, vertex x i ∈ E := by
  classical
  have edge (n : ℕ) : γ (turn x n) ∈ E ∨ γ (turn x (n + 1)) ∈ E := by
    rw [turn_succ]; by_contra! h
    exact free _ h.1 h.2 (jumps_turn T hx n)
  have opp (n : ℕ) : γ (turn x n) ∈ E ↔ γ (turn x (n + 3)) ∈ E := by
    have he : turn x (n + 3) = turn x n + π := by push_cast [turn]; ring
    rw [he, show γ (turn x n + π) = -γ (turn x n) by
      simp [circleMap, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]]
    exact antip _
  let S := Finset.univ.filter (fun i : Fin 6 => vertex x i ∈ E)
  refine ⟨S, ?_, fun _ h => (Finset.mem_filter.mp h).2⟩
  have mem (i : Fin 6) : i ∈ S ↔ γ (turn x i.val) ∈ E :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  apply six_cover S <;> simp only [mem]
  · exact edge 0
  · exact edge 1
  · exact edge 2
  · exact opp 0
  · exact opp 1
  · exact opp 2

private theorem lap_inj (x : ℝ) : InjOn γ (Ico x (x + 2 * π)) :=
  injOn_circleMap_of_abs_sub_le' one_ne_zero (by linarith)

private theorem start_mem (x : ℝ) : x ∈ Ico x (x + α₆) :=
  ⟨le_rfl, lt_add_of_pos_right _ (by positivity)⟩

private theorem turn_mem_lap {x y : ℝ} (hy : y ∈ Ico x (x + α₆)) (i : Fin 6) :
    turn y i.val ∈ Ico x (x + 2 * π) := by
  have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast i.is_le
  have h := mul_le_mul_of_nonneg_right hi (show 0 ≤ α₆ by positivity)
  exact ⟨hy.1.trans (le_add_of_nonneg_right (by positivity)), by
    unfold turn; linarith [hy.2]⟩

private theorem vertex_injective (x : ℝ) : Function.Injective (vertex x) := by
  intro i j he
  have h := lap_inj x (turn_mem_lap (start_mem x) i) (turn_mem_lap (start_mem x) j) he
  have h' : (i.val : ℝ) = j.val := mul_right_cancel₀ (by positivity : α₆ ≠ 0) (add_left_cancel h)
  exact Fin.ext (by exact_mod_cast h')

/-- Starting strictly between two consecutive angles gives interlacing,
and hence disjoint, six-orbits in a single half-open lap. -/
private theorem vertices_apart {x y : ℝ} (hy : y ∈ Ioo x (x + α₆)) (i j : Fin 6) :
    vertex x i ≠ vertex y j := by
  intro he
  have h := lap_inj x (turn_mem_lap (start_mem x) i) (turn_mem_lap ⟨hy.1.le, hy.2⟩ j) he
  unfold turn at h
  by_cases hij : i.val ≤ j.val
  · have hle : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
    linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ α₆ by positivity), hy.1]
  · have hj : j.val + 1 ≤ i.val := by omega
    have hle : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ α₆ by positivity), hy.2]

private theorem gap_no_jump (E : Finset ℂ) (card : E.card ≤ 6)
    (antip : ∀ z, z ∈ E ↔ -z ∈ E)
    (free : ∀ t, γ t ∉ E → γ (t + α₆) ∉ E → NoJump M T t)
    {φ t : ℝ} (hφ : φ ∈ jumps T) (ht : t ∈ Ioo φ (φ + α₆)) : NoJump M T t := by
  classical
  intro hj
  obtain ⟨S, hs, hS⟩ := four_vertices T E antip free hφ
  obtain ⟨U, hu, hU⟩ := four_vertices T E antip free (x := t) hj
  have hd : Disjoint (S.image (vertex φ)) (U.image (vertex t)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hw
    exact vertices_apart ht i j he.symm
  have hle := Finset.card_le_card (Finset.union_subset
    (Finset.image_subset_iff.mpr hS) (Finset.image_subset_iff.mpr hU))
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (vertex_injective φ),
    Finset.card_image_of_injective _ (vertex_injective t)] at hle
  omega

/-- The implication for positive sine is periodic. In a lap centered at `φ`
its positive half lies in our chosen cell; shifting once gives the negative half. -/
private theorem alternating_of_cell {φ : ℝ} {b : Bool}
    (hb : Ioo φ (φ + α₆) ⊆ closure (T.B b)) :
    (∀ t, 0 < Real.sin (3 * (t - φ)) → t ∈ closure (T.B b)) ∧
    (∀ t, Real.sin (3 * (t - φ)) < 0 → t ∈ closure (T.B (!b))) := by
  let P (t : ℝ) := 0 < Real.sin (3 * (t - φ)) → t ∈ closure (T.B b)
  have per : Function.Periodic P (2 * α₆) := by
    intro x
    dsimp only [P]
    rw [show 3 * (x + 2 * α₆ - φ) = 3 * (x - φ) + 2 * π by ring, Real.sin_add_two_pi,
      show x + 2 * α₆ = x + α₆ + α₆ by ring, T.mem_closure_B_shift, T.mem_closure_B_shift,
      Bool.not_not]
  have pos (t : ℝ) : P t := by
    obtain ⟨y, hy, he⟩ := per.exists_mem_Ico (by positivity) t (φ - α₆)
    rw [he]; intro h
    apply hb
    refine ⟨?_, by linarith [hy.2]⟩
    by_contra! hn
    exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : 3 * (y - φ) ≤ 0)
      (by linarith [hy.1])).not_gt h
  refine ⟨pos, ?_⟩
  intro t ht
  apply (T.mem_closure_B_shift t b).mp
  apply pos (t + α₆)
  rw [show 3 * (t + α₆ - φ) = 3 * (t - φ) + π by ring, Real.sin_add_pi]
  exact neg_pos.mpr ht

/-- At most six antipodally paired exceptions force alternating closed spare
traces on the six open sectors. No bit is selected at the sector endpoints. -/
theorem exists_seam_bits (E : Finset ℂ) (card : E.card ≤ 6)
    (antip : ∀ z, z ∈ E ↔ -z ∈ E)
    (free : ∀ t, circleMap 0 1 t ∉ E → circleMap 0 1 (t + π / 3) ∉ E → NoJump M T t) :
    ∃ φ : ℝ, ∃ b : Bool,
      (∀ t, 0 < Real.sin (3 * (t - φ)) → t ∈ closure (T.B b)) ∧
      (∀ t, Real.sin (3 * (t - φ)) < 0 → t ∈ closure (T.B (!b))) := by
  obtain ⟨φ, hφ⟩ := jumps_nonempty T
  have gap : Ioo φ (φ + α₆) ∩ jumps T = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨ht, hj⟩ => gap_no_jump T E card antip free hφ ht hj
  have one := isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_Ioo (a := φ) (b := φ + α₆)) _ _ isClosed_closure isClosed_closure
    (by rw [bit_cover T]; exact subset_univ _) gap
  rcases one with h | h
  · exact ⟨φ, false, alternating_of_cell T h⟩
  · exact ⟨φ, true, alternating_of_cell T h⟩

end HNCat
