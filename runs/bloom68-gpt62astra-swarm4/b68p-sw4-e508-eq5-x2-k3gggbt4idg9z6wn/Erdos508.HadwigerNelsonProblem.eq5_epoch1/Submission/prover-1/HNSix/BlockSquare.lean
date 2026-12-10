import Mathlib
import Submission.HNSix.BlockMesh

/-! A concrete common square grid for excision. `square o b` has lower-left corner `o`
and side `b`. Index the **closed** coarse cells by `Fin n × Fin n`. -/
namespace HNSix.Blocks
open Set Metric Topology

/-- A square in the complex plane as used for relative interiors and relative frontiers. -/
def square (o : ℂ) (b : ℝ) : Set ℂ :=
  Complex.reProdIm (Icc o.re (o.re + b)) (Icc o.im (o.im + b))

theorem square_compact (o : ℂ) (b : ℝ) : IsCompact (square o b) := isCompact_Icc.reProdIm isCompact_Icc

instance (o : ℂ) (b : ℝ) : CompactSpace (square o b) := isCompact_iff_compactSpace.mp (square_compact o b)

def gridInterval (a w : ℝ) (k : ℕ) : Set ℝ := Icc (a + k*w) (a + (k+1)*w)

/-- `n` cells per side; points on a common edge belong to both cells. -/
def gridCell (o : ℂ) (b : ℝ) (n : ℕ) (k : Fin n × Fin n) : Set (square o b) :=
  Subtype.val ⁻¹' Complex.reProdIm (gridInterval o.re (b/n) k.1.val) (gridInterval o.im (b/n) k.2.val)

theorem gridCell_closed {o : ℂ} {b : ℝ} {n : ℕ} (k : Fin n × Fin n) :
    IsClosed (gridCell o b n k) := (isClosed_Icc.reProdIm isClosed_Icc).preimage continuous_subtype_val

private theorem intervalCover (a w t : ℝ) (m : ℕ) (hx : t ∈ Icc a (a + (m+1)*w)) :
    ∃ k : Fin (m+1), t ∈ gridInterval a w k.val := by
  induction m with
  | zero => exact ⟨0, by simpa [gridInterval] using hx⟩
  | succ m ih =>
    by_cases h : t ≤ a + (m+1)*w
    · obtain ⟨i, hi⟩ := ih ⟨hx.1, h⟩; exact ⟨i.castSucc, hi⟩
    · refine ⟨Fin.last (m+1), ?_⟩
      exact ⟨by simpa using (le_of_not_ge h), hx.2⟩

theorem gridCell_cover {o : ℂ} {b : ℝ} {n : ℕ} (hn : 0 < n) (z : square o b) :
    ∃ k, z ∈ gridCell o b n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hstep : ((m:ℝ)+1) * (b/(m.succ : ℕ)) = b := by push_cast; field_simp
  obtain ⟨i, hi⟩ := intervalCover o.re (b/(m.succ:ℕ)) z.val.re m (hstep.symm ▸ z.property.1)
  obtain ⟨j, hj⟩ := intervalCover o.im (b/(m.succ:ℕ)) z.val.im m (hstep.symm ▸ z.property.2)
  exact ⟨(i,j),hi,hj⟩

private theorem interval_diff {x y a w : ℝ} {k : ℕ} (hx : x ∈ gridInterval a w k)
    (hy : y ∈ gridInterval a w k) : |x - y| ≤ w := by
  apply abs_le.mpr
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

theorem gridCell_diam {o : ℂ} {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (k : Fin n × Fin n) :
    diam (gridCell o b n k) ≤ 2 * (b/n) := by
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  calc dist x y = ‖x.val - y.val‖ := Complex.dist_eq _ _
    _ ≤ |(x.val-y.val).re| + |(x.val-y.val).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * (b/n) := by rw [Complex.sub_re, Complex.sub_im, two_mul]; exact add_le_add
                            (interval_diff hx.1 hy.1) (interval_diff hx.2 hy.2)

/-- Pick one coarse grid for all block regions, and return their actual finite cell-index sets. -/
theorem Excision.square_grid {o : ℂ} {b η : ℝ} {I E : Type*} {T : Set (square o b)}
    {K : I → Set (square o b)} {P : E → Set (square o b)} {W : T → Set E}
    (s : Excision T K P W η) (hb : 0 < b) : ∃ n : ℕ, 0 < n ∧ ∃ t : s.q → Finset (Fin n × Fin n),
      s.Fits (fun v => cellUnion (gridCell o b n) (t v)) := by
  obtain ⟨δ, hδ, hscale⟩ := s.grid_scale
  obtain ⟨n, hn⟩ := exists_nat_gt (2*b / δ)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hmesh : 2 * (b/n) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm δ]
    exact ((div_lt_iff₀ hδ).mp hn).le
  exact ⟨n, by exact_mod_cast hp, _, hscale (gridCell o b n) gridCell_closed
    (gridCell_cover (by exact_mod_cast hp)) (fun k => (gridCell_diam hb.le k).trans hmesh)⟩

/-- The fine cell indexed by a coarse cell and a position in its `m × m` subdivision. -/
def gridChild {n m : ℕ} (k : Fin n × Fin n) (j : Fin m × Fin m) : Fin (n*m) × Fin (n*m) :=
  (finProdFinEquiv (k.1,j.1), finProdFinEquiv (k.2,j.2))

private theorem interval_refined {n m : ℕ} (hm : 0 < m) (a w : ℝ) (hw : 0 ≤ w) (k : Fin n) :
    gridInterval a (m*w) k.val = ⋃ j : Fin m, gridInterval a w (finProdFinEquiv (k,j)).val := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let L := a + k.val * (p.succ*w)
  have hpar : gridInterval a (p.succ*w) k.val = Icc L (L + (p+1)*w) := by
    dsimp [gridInterval, L]; push_cast; ring_nf
  have hchild (j : Fin p.succ) : gridInterval a w (finProdFinEquiv (k,j)).val = gridInterval L w j.val := by
    dsimp [gridInterval, L, finProdFinEquiv]; push_cast; ring_nf
  rw [hpar]; simp_rw [hchild]
  ext t; constructor
  · intro ht; exact mem_iUnion.mpr (intervalCover L w t p ht)
  · intro ht
    obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    have hj' : (j.val:ℝ)+1 ≤ (p:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)
    exact ⟨le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw)) hj.1,
      hj.2.trans (add_le_add (le_refl L) (mul_le_mul_of_nonneg_right hj' hw))⟩

/-- Exact nesting of closed grids; this includes points on all cell boundaries. -/
theorem gridCell_refined {o : ℂ} {b : ℝ} (hb : 0 ≤ b) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (k : Fin n × Fin n) : gridCell o b n k = ⋃ j, gridCell o b (n*m) (gridChild k j) := by
  let w := b / (↑(n*m) : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hstep : (m:ℝ)*w = b / n := by
    dsimp [w]; push_cast; field_simp
  have hcoord (a : ℝ) (k : Fin n) := hstep ▸ interval_refined hm a w hw k
  ext z; constructor
  · intro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((hcoord o.re k.1) ▸ hz.1)
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((hcoord o.im k.2) ▸ hz.2)
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  · intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact ⟨(hcoord o.re k.1).symm ▸ mem_iUnion.mpr ⟨j.1,hj.1⟩,
      (hcoord o.im k.2).symm ▸ mem_iUnion.mpr ⟨j.2,hj.2⟩⟩

/-- An arbitrarily fine integer-multiple refinement of any one coarse grid. -/
theorem grid_refinement_scale {o : ℂ} {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hδ : 0 < δ) : ∃ m : ℕ, 0 < m ∧ ∀ k, diam (gridCell o b (n*m) k) < δ := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨m,hm⟩ := exists_nat_gt (2*b / (δ*n))
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  refine ⟨m, by exact_mod_cast hm', fun k => (gridCell_diam hb.le k).trans_lt ?_⟩
  rw [← mul_div_assoc, Nat.cast_mul, div_lt_iff₀ (mul_pos hn' hm')]
  linarith [(div_lt_iff₀ (mul_pos hδ hn')).mp hm]

end HNSix.Blocks
