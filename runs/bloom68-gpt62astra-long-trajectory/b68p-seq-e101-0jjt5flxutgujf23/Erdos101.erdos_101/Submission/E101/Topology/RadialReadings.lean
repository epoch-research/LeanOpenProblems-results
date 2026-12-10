import Submission.E101.Topology.RadialBasic

/-! # Linear readouts at oriented infinity

Read scalars in their own radial closed interval. Clearing the *positive*
normalizing denominator gives a closed relation: over a blind boundary
vector it imposes no condition, not even finiteness or a choice of sign.
-/
namespace E101.Radial
open Filter Topology Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The compact scalar line is the radial interval, with signed endpoints `±1`. -/
def Reads (L : V →ₗ[ℝ] ℝ) (x : Fiber V) (y : Fiber ℝ) : Prop :=
  (height x + |L x.val|) * y.val = L x.val

theorem reads_finite_iff (L : V →ₗ[ℝ] ℝ) (v : V) (y : Fiber ℝ) :
    Reads L (finite v) y ↔ y = finite (L v) := by
  have hp : 0 < 1 + ‖v‖ := by positivity
  have hq : 0 < 1 + |L v| := by positivity
  rw [Reads, height_finite, finite_val, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
    ← mul_one_add, mul_assoc, mul_right_inj' (inv_pos.mpr hp).ne', Subtype.ext_iff, finite_val,
    smul_eq_mul, Real.norm_eq_abs]
  constructor <;> intro h <;> field_simp [hq.ne'] at * <;> linarith only [h]

theorem reads_boundary_pos {L : V →ₗ[ℝ] ℝ} {e : Direction V} (h : 0 < L e.val) (y : Fiber ℝ) :
    Reads L (boundary e) y ↔ y.val = 1 := by simp [Reads, abs_of_pos h, h.ne']

theorem reads_boundary_neg {L : V →ₗ[ℝ] ℝ} {e : Direction V} (h : L e.val < 0) (y : Fiber ℝ) :
    Reads L (boundary e) y ↔ y.val = -1 := by
  simp only [Reads, height_boundary, boundary_val, zero_add, abs_of_neg h, neg_mul]
  constructor <;> intro hy
  · apply (mul_right_inj' h.ne).mp; linarith
  · rw [hy]; ring

theorem reads_boundary_blind {L : V →ₗ[ℝ] ℝ} {e : Direction V} (h : L e.val = 0) (y : Fiber ℝ) :
    Reads L (boundary e) y := by simp [Reads, h]

abbrev PairState (V : Type*) [NormedAddCommGroup V] := Fiber V × Fiber ℝ × Fiber ℝ

/-- Two readings of the *same* fiber point, allowed to be independently blind. -/
def PairReads (L M : V →ₗ[ℝ] ℝ) (z : PairState V) : Prop :=
  Reads L z.1 z.2.1 ∧ Reads M z.1 z.2.2

theorem pairReads_finite (L M : V →ₗ[ℝ] ℝ) (v : V) :
    PairReads L M (finite v, finite (L v), finite (M v)) :=
  ⟨(reads_finite_iff ..).mpr rfl, (reads_finite_iff ..).mpr rfl⟩

variable [FiniteDimensional ℝ V]

theorem isClosed_pairReads (L M : V →ₗ[ℝ] ℝ) : IsClosed {z : PairState V | PairReads L M z} := by
  have hc (A : V →ₗ[ℝ] ℝ) : Continuous fun z : PairState V => A z.1.val :=
    A.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp continuous_fst)
  exact (isClosed_eq (((continuous_height.comp continuous_fst).add (hc L).abs).mul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) (hc L)).inter
    (isClosed_eq (((continuous_height.comp continuous_fst).add (hc M).abs).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) (hc M))

section Divergence
variable {ι : Type*} {l : Filter ι} {v : ι → V} {e : Direction V}

omit [FiniteDimensional ℝ V] in
private theorem restore_read (L : V →ₗ[ℝ] ℝ) (w : V) :
    (height (finite w))⁻¹ * L (finite w).val = L w := by
  simpa only [unscale, map_smul, smul_eq_mul] using congrArg L (unscale_finite w)

/-- A positive leading projection forces actual divergence to `+∞` (no
compact scalar reading or subsequence hypothesis needed). -/
theorem tendsto_read_atTop (h : Tendsto (fun i => finite (v i)) l (𝓝 (boundary e)))
    {L : V →ₗ[ℝ] ℝ} (hs : 0 < L e.val) : Tendsto (fun i => L (v i)) l atTop := by
  have hn := (L.continuous_of_finiteDimensional.comp continuous_subtype_val).tendsto _ |>.comp h
  exact ((inv_height_escape h).atTop_mul_pos hs hn).congr fun i => restore_read ..

/-- The opposite orientation forces divergence to `-∞`. -/
theorem tendsto_read_atBot (h : Tendsto (fun i => finite (v i)) l (𝓝 (boundary e)))
    {L : V →ₗ[ℝ] ℝ} (hs : L e.val < 0) : Tendsto (fun i => L (v i)) l atBot := by
  have hn := (L.continuous_of_finiteDimensional.comp continuous_subtype_val).tendsto _ |>.comp h
  exact ((inv_height_escape h).atTop_mul_neg hs hn).congr fun i => restore_read ..

end Divergence
end
end E101.Radial
