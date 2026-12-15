import Submission.Mesh

/-!
# A polar mesh of a disk

Use `m` equal angular steps per sixth-turn and `N` radial steps, choosing each
so its contribution to the diameter of a cell is at most `δ / 2`. Split every
cell into two faces, retaining the degenerate faces at the origin.
-/

namespace Erdos508.Parity

open Real

private lemma subdivision {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧ s ≤ ε ∧ N * s = L := by
  obtain ⟨N, hN⟩ := exists_nat_gt (L / ε)
  have hp := (div_pos hL hε).trans hN
  refine ⟨N, L / N, by exact_mod_cast hp, div_pos hL hp, ?_, ?_⟩
  · rw [div_le_iff₀ hp, mul_comm]
    exact ((div_lt_iff₀ hε).mp hN).le
  · exact mul_div_cancel₀ L hp.ne'

private noncomputable def turn (a : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (↑((n : ℝ) * a) * Complex.I)

private lemma turn_norm (a : ℝ) (n : ℕ) : ‖turn a n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma turn_add (a : ℝ) (n k : ℕ) : turn a (n+k) = turn a n * turn a k := by
  unfold turn
  rw [Nat.cast_add, add_mul, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma turn_dist (a : ℝ) (n k : ℕ) :
    dist (turn a n) (turn a (n+k)) = ‖Complex.exp (Complex.I * ↑((k : ℝ) * a)) - 1‖ := by
  rw [turn_add, dist_comm, dist_eq_norm]
  calc
    _ = ‖turn a n * (turn a k - 1)‖ := by rw [mul_sub, mul_one]
    _ = _ := by rw [norm_mul, turn_norm, one_mul, turn, mul_comm _ Complex.I]

private lemma turn_chord {a : ℝ} {m : ℕ} (hm : m * a = π / 3) (n : ℕ) :
    dist (turn a n) (turn a (n+m)) = 1 := by
  rw [turn_dist, hm, Complex.norm_exp_I_mul_ofReal_sub_one,
    show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]
  norm_num

private lemma turn_period {a : ℝ} {m : ℕ} (hm : m * a = π / 3) (n : ℕ) :
    turn a (n+6*m) = turn a n := by
  have h : ((6*m : ℕ) : ℝ) * a = 2 * π := by
    push_cast
    rw [mul_assoc, hm]
    ring
  have hp : turn a (6*m) = 1 := by
    rw [turn, h, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  rw [turn_add, hp, mul_one]

private lemma turn_mid {a : ℝ} {m : ℕ} (hm : m * a = π / 3) : turn a (3*m) = -1 := by
  have h : ((3*m : ℕ) : ℝ) * a = π := by
    push_cast
    rw [mul_assoc, hm]
    ring
  rw [turn, h, Complex.exp_pi_mul_I]

private lemma turn_upper {a : ℝ} {m n : ℕ} (ha : 0 < a) (hm : m * a = π / 3)
    (hn : n < 3*m) : 0 ≤ (turn a n).im := by
  rw [turn, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  have h : (n : ℝ) ≤ 3*m := by exact_mod_cast hn.le
  apply (mul_le_mul_of_nonneg_right h ha.le).trans
  rw [mul_assoc, hm]
  linarith

private lemma turn_lower {a : ℝ} {m n : ℕ} (ha : 0 < a) (hm : m * a = π / 3)
    (h₁ : 3*m ≤ n) (h₂ : n < 6*m) : (turn a n).im ≤ 0 := by
  rw [turn, Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
  have lo : 3 * (m : ℝ) ≤ n := by exact_mod_cast h₁
  have hi : (n : ℝ) ≤ 6 * m := by exact_mod_cast h₂.le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · linarith [mul_le_mul_of_nonneg_right lo ha.le]
  · linarith [mul_le_mul_of_nonneg_right hi ha.le]

private lemma turn_step {δ R a : ℝ} (hR : 0 < R) (ha : 0 < a) (h : a ≤ δ / 2 / R)
    {s : ℝ} (hs : 0 ≤ s) (hsR : s ≤ R) (n : ℕ) :
    dist (s • turn a n) (s • turn a (n+1)) ≤ δ / 2 := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hs, turn_dist, Nat.cast_one, one_mul]
  have hstep := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a)
  rw [Real.norm_eq_abs, abs_of_pos ha] at hstep
  calc
    _ ≤ R * a := mul_le_mul hsR hstep (norm_nonneg _) hR.le
    _ ≤ δ / 2 := by rw [mul_comm]; exact (le_div_iff₀ hR).mp h

private lemma radial_step {δ r : ℝ} (hr : 0 < r) (h : r ≤ δ / 2) (i : ℕ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    dist ((i * r) • z) ((((i+1 : ℕ) : ℝ) * r) • z) ≤ δ / 2 := by
  rw [dist_comm, dist_eq_norm, ← sub_smul, Nat.cast_add, Nat.cast_one, add_mul,
    one_mul, add_sub_cancel_left, norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  exact h

/-- The two triangles traverse their common diagonal in the same direction.
This keeps every circular and radial edge in increasing index order. -/
private def wedge (v : ℕ → ℕ → ℂ) (i j : ℕ) : Bool → Face
  | true => ⟨v i j, v (i+1) j, v (i+1) (j+1)⟩
  | false => ⟨v i j, v i (j+1), v (i+1) (j+1)⟩

private lemma wedge_fine {δ : ℝ} {N : ℕ} (v : ℕ → ℕ → ℂ) (hd : δ / 2 ≤ δ)
    (circle : ∀ i, i ≤ N → ∀ j, dist (v i j) (v i (j+1)) ≤ δ / 2)
    (radial : ∀ i j, dist (v i j) (v (i+1) j) ≤ δ / 2)
    {i : ℕ} (hi : i < N) (j : ℕ) (b : Bool) : (wedge v i j b).Fine δ := by
  have diag : dist (v (i+1) (j+1)) (v i j) ≤ δ := by
    rw [dist_comm]
    apply (dist_triangle _ (v (i+1) j) _).trans
    linarith [radial i j, circle (i+1) hi j]
  cases b
  · exact ⟨(circle i hi.le j).trans hd, (radial i (j+1)).trans hd, diag⟩
  · exact ⟨(radial i j).trans hd, (circle (i+1) hi j).trans hd, diag⟩

/-- Cancel diagonals in each wedge, telescope the radial edges around each
annulus, then telescope the circular edges from the origin to the rim. -/
private lemma polar_sum (N K : ℕ) (v : ℕ → ℕ → ℂ)
    (center : ∀ j, v 0 j = 0) (seam : ∀ i, v i K = v i 0)
    (g : ℂ → ℂ → F) (diag : ∀ x, g x x = 0) :
    ∑ t : Fin N × Fin K × Bool, (wedge v t.1 t.2.1 t.2.2).bd g =
      ∑ j ∈ Finset.range K, g (v N j) (v N (j+1)) := by
  let C (i j : ℕ) := g (v i j) (v i (j+1))
  let D (i j : ℕ) := g (v i j) (v (i+1) j)
  let B (i : ℕ) := ∑ j ∈ Finset.range K, C i j
  have pair (i j : ℕ) : ∑ b, (wedge v i j b).bd g =
      (C (i+1) j - C i j) + (D i (j+1) - D i j) := by
    have neg (x : F) : -x = x := neg_eq_of_add_eq_zero_right (F.add_eq_zero x)
    rw [Fintype.sum_bool]
    simp only [wedge, Face.bd, C, D, sub_eq_add_neg, neg]
    rw [add_add_add_comm, F.add_eq_zero, add_zero]
    ac_rfl
  have row (i : ℕ) : ∑ j : Fin K, ∑ b, (wedge v i j b).bd g = B (i+1) - B i := by
    have close : D i K = D i 0 := by simp only [D, seam]
    rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b, (wedge v i j b).bd g)]
    simp_rw [pair]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (D i), close, sub_self,
      add_zero, Finset.sum_sub_distrib]
  have base : B 0 = 0 := by simp [B, C, center, diag]
  calc
    _ = ∑ i : Fin N, (B (i.val+1) - B i.val) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      exact row i
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => B (i+1) - B i), Finset.sum_range_sub,
        base, sub_zero]

/-- A disk of radius `R ≥ 1` admits a polar mesh with faces of diameter at
most `δ`, sampling the unit circle at the same angles as the rim. -/
theorem exists_mesh (δ R : ℝ) (hd : 0 < δ) (hr : 1 ≤ R) :
    ∃ (T : Type) (_ : Fintype T), Nonempty (Mesh δ R T) := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨m, a, hm, ha, haδ, hma⟩ :=
    subdivision (L := π / 3) (ε := δ / 2 / R) (by positivity) (by positivity)
  obtain ⟨N, r, _, hr₀, hrδ, hNr⟩ := subdivision hR (half_pos hd)
  let v (i j : ℕ) := ((i : ℝ) * r) • turn a j
  have circle (i : ℕ) (hi : i ≤ N) (j : ℕ) : dist (v i j) (v i (j+1)) ≤ δ / 2 := by
    have hle : (i : ℝ) * r ≤ R := by
      rw [← hNr]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr₀.le
    exact turn_step hR ha haδ (by positivity) hle j
  have radial (i j : ℕ) : dist (v i j) (v (i+1) j) ≤ δ / 2 :=
    radial_step hr₀ hrδ i (turn_norm a j)
  have seam (i : ℕ) : v i (6*m) = v i 0 := by
    have hp : turn a (6*m) = turn a 0 := by simpa using turn_period hma 0
    simp only [v, hp]
  have half := half_le_self hd.le
  refine ⟨Fin N × Fin (6*m) × Bool, inferInstance, ⟨{
    tri := fun t => wedge v t.1 t.2.1 t.2.2
    fine := fun t => wedge_fine v half circle radial t.1.isLt t.2.1 t.2.2
    m := m
    pos := hm
    u := turn a
    periodic := turn_period hma
    norm := turn_norm a
    step := fun n => by simpa using (turn_step hR ha haδ zero_le_one hr n).trans half
    chord := turn_chord hma
    first := by simp [turn]
    mid := turn_mid hma
    upper := fun _ => turn_upper ha hma
    lower := fun _ => turn_lower ha hma
    rimstep := fun n => (turn_step hR ha haδ hR.le le_rfl n).trans half
    stokes := ?_
  }⟩⟩
  intro g _ diag
  simpa only [v, hNr] using polar_sum N (6*m) v (by simp [v]) seam g diag

end Erdos508.Parity
