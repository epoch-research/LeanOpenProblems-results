import Submission.VW.Interface

/-!
# A collision rules out every slow boundary hit

At one endpoint of a collision the fractional representatives are at least a
step apart, even if the short lifted segment wraps around zero. Grading then
puts *both* walls of that sample's lifted uniform cell beyond the reach of
the entire segment. A stationary segment requires no separation from a wall.
-/

namespace VW.Slow

/-- On a segment of length at most a half-turn, taking representatives in
`[0,1)` cannot decrease the distance. -/
private lemma fract_separation {x y : ℝ} (hspan : |x-y| ≤ 1/2) :
    |x-y| ≤ |Int.fract x - Int.fract y| := by
  by_cases he : ⌊x⌋ = ⌊y⌋
  · simp only [Int.fract, he, sub_sub_sub_cancel_right, le_refl]
  · have hz : (1 : ℝ) ≤ |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr he)
    have eq : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) = (x-y) - (Int.fract x - Int.fract y) := by
      simp only [Int.cast_sub, Int.fract]; ring
    have htri := hz.trans (eq ▸ abs_sub (x-y) (Int.fract x - Int.fract y))
    linarith

private lemma walls_far {B : Finset ℝ} {k N R : ℕ} (hg : Graded B k N R)
    (hk : 0 < (k : ℝ)) (hR : 0 < (R : ℝ)) {x y δ : ℝ}
    (hd : 0 < |δ|) (hmin : 1/(N : ℝ) ≤ |δ|) (hsep : |δ| ≤ |Int.fract x - Int.fract y|)
    (hc : cut B x = cut B y) (m : ℤ) : (k : ℝ)*|δ| < |x - (m : ℝ)/R| := by
  have hc' : cut B (Int.fract x) = cut B (Int.fract y) := by
    simpa only [cut, Int.fract_fract] using hc
  let n := m - (R : ℤ)*⌊x⌋
  have eq : Int.fract x - (n : ℝ)/R = x - (m : ℝ)/R := by
    simp only [Int.fract, n, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
    ring
  have w := hsep.trans (hg (Int.fract_nonneg _) (Int.fract_lt_one _)
    (Int.fract_nonneg _) (Int.fract_lt_one _) hc' n)
  rw [eq] at w
  rcases le_max_iff.mp w with w | w
  · rw [div_mul_eq_div_div_swap] at w
    linarith
  · have hw := (le_div_iff₀ (show 0 < 2*(k : ℝ) by positivity)).mp w
    linarith [mul_pos hk hd]

/-- Points in reach of a sample far from the grid have its *lifted* cell
index (not merely the same index modulo `R`). -/
private lemma same_cell {R : ℕ} (hR : 0 < (R : ℝ)) {x y ε : ℝ}
    (hfar : ∀ m : ℤ, ε < |x - (m : ℝ)/R|) (hnear : |y-x| ≤ ε) :
    ⌊(R : ℝ)*y⌋ = ⌊(R : ℝ)*x⌋ := by
  let m := ⌊(R : ℝ)*x⌋
  have lo : (m : ℝ)/R ≤ x := (div_le_iff₀ hR).mpr (by rw [mul_comm]; exact Int.floor_le _)
  have hi : x < ((m+1 : ℤ) : ℝ)/R := (lt_div_iff₀ hR).mpr (by
    rw [mul_comm, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one _)
  have h₀ := hfar m
  have h₁ := hfar (m+1)
  rw [abs_of_nonneg (sub_nonneg.mpr lo)] at h₀
  rw [abs_of_neg (sub_neg.mpr hi)] at h₁
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hnear
  have lo' : (m : ℝ)/R ≤ y := by linarith
  have hi' : y < ((m+1 : ℤ) : ℝ)/R := by linarith
  apply Int.floor_eq_iff.mpr
  constructor
  · simpa only [mul_comm y] using (div_le_iff₀ hR).mp lo'
  · simpa only [mul_comm y, Int.cast_add, Int.cast_one] using (lt_div_iff₀ hR).mp hi'

private lemma read_cell {R : ℕ} (hR : 0 < R) {x y : ℝ}
    (he : ⌊(R : ℝ)*x⌋ = ⌊(R : ℝ)*y⌋) : bin R x = bin R y ∧ ⌊x⌋ = ⌊y⌋ := by
  have hf : ⌊x⌋ = ⌊y⌋ := by
    simpa only [Int.natCast_mul_floor_div_cancel hR.ne']
      using congrArg (fun z : ℤ ↦ z/(R : ℤ)) he
  have form (w : ℝ) : (bin R w : ℤ) = ⌊(R : ℝ)*w⌋ - (R : ℤ)*⌊w⌋ := by
    rw [bin, Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)),
      Int.fract, mul_sub, ← Int.floor_sub_intCast, Int.cast_mul, Int.cast_natCast]
  refine ⟨?_,hf⟩
  have hb : (bin R x : ℤ) = (bin R y : ℤ) := by rw [form, form, he, hf]
  exact_mod_cast hb

/-- If a slow lifted coordinate has a graded collision at distinct times,
then its uniform bin and integer floor stay fixed at *all* times. -/
theorem rigid_lift {B : Finset ℝ} {k N R : ℕ} (hg : Graded B k N R) (hR : 2*k < R)
    {z δ : ℝ} (hsmall : |δ| < 1/(R : ℝ)) (hmin : δ ≠ 0 → 1/(N : ℝ) ≤ |δ|)
    {s u : Fin k} (hsu : s ≠ u) (hc : cut B (z + (s.val : ℝ)*δ) = cut B (z + (u.val : ℝ)*δ))
    (t : Fin k) : bin R (z + (t.val : ℝ)*δ) = bin R z ∧ ⌊z + (t.val : ℝ)*δ⌋ = ⌊z⌋ := by
  by_cases hδ : δ = 0
  · simp [hδ]
  have hk : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt)
  have hRp : 0 < R := by omega
  have hRp' : 0 < (R : ℝ) := by exact_mod_cast hRp
  let A (v : ℕ) := z + (v : ℝ)*δ
  have diff (v w : ℕ) : |A v - A w| = |(v : ℝ)-w| * |δ| := by
    rw [← abs_mul]; congr 1; dsimp only [A]; ring
  have near (v w : ℕ) (hv : v ≤ k) (hw : w ≤ k) : |A v - A w| ≤ (k : ℝ)*|δ| := by
    rw [diff]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    have hv' : (v : ℝ) ≤ k := by exact_mod_cast hv
    have hw' : (w : ℝ) ≤ k := by exact_mod_cast hw
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) v],
      by linarith [Nat.cast_nonneg (α := ℝ) w]⟩
  have span : (k : ℝ)*|δ| ≤ 1/2 := calc
    _ ≤ (k : ℝ)*(1/R) := mul_le_mul_of_nonneg_left hsmall.le hk.le
    _ = (k : ℝ)/R := by ring
    _ ≤ 1/2 := (div_le_div_iff₀ hRp' (by norm_num : (0 : ℝ) < 2)).mpr (by
      have h := (show 2*(k : ℝ) < R by exact_mod_cast hR); linarith)
  have sep : |δ| ≤ |A s.val - A u.val| := by
    have hne : (s.val : ℤ) - u.val ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (Fin.val_inj.not.mpr hsu))
    rw [diff]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hne)
  have sep' := sep.trans (fract_separation ((near s u s.isLt.le u.isLt.le).trans span))
  have far := walls_far hg hk hRp' (abs_pos.mpr hδ) (hmin hδ) sep' hc
  have fixed (v : ℕ) (hv : v ≤ k) : ⌊(R : ℝ)*A v⌋ = ⌊(R : ℝ)*A s.val⌋ :=
    same_cell hRp' far (near v s hv s.isLt.le)
  simpa only [A, Nat.cast_zero, zero_mul, add_zero] using
    read_cell hRp ((fixed t t.isLt.le).trans (fixed 0 (Nat.zero_le _)).symm)

end VW.Slow
