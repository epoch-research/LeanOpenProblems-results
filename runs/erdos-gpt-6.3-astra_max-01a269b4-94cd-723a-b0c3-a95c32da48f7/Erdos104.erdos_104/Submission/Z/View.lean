import Submission.Z.Base

/-! Bounds on normalized crossings in terms of intercepts at the reference lines. -/
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {w : View a} {l t : V} {H : ℝ}

lemma giant_le (a : Frame) : 1 ≤ giant a := by
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ a.hk)

lemma View.home_mem (hw : w.e ∈ w.E) (hl : l ∈ w.L) : w.home l ∈ w.P := by
  refine mem_pairs.mpr ⟨hl, w.page.marks.line w.e hw _, ?_⟩
  change l.1 ≠ if l.1 = 0 then 1 else 0
  split <;> simp_all

lemma View.turn (w : View a) (l t : V) : w.x (l,t) = w.x (t,l) := by
  unfold x
  rw [w.page.n.symm l t]

lemma View.bnd (hl : l ∈ w.L) : |w.m l| ≤ a.K := by
  exact w.page.b.bd l (w.page.line hl)

lemma View.sep (h : (l,t) ∈ w.P) : 1 ≤ a.K * |w.m l - w.m t| := by
  obtain ⟨hl, ht, hlt⟩ := mem_pairs.mp h
  exact w.page.b.sep l (w.page.line hl) t (w.page.line ht) hlt

private lemma View.flip (h : (l,t) ∈ w.P) : (t,l) ∈ w.P := by
  obtain ⟨hl, ht, hlt⟩ := mem_pairs.mp h
  exact mem_pairs.mpr ⟨ht, hl, hlt.symm⟩

lemma View.chord {d : V} (h : (l,t) ∈ w.P) (h' : (l,d) ∈ w.P) :
    |w.Y (l,t) - w.Y (l,d) - w.m l * (w.X (l,t)-w.X (l,d))| ≤ w.ε * |w.X (l,t)-w.X (l,d)| := by
  simp only [X, Y, x, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  rw [← mul_sub, sub_sub_sub_cancel_right, ← mul_sub, sub_sub_sub_cancel_right,
    mul_left_comm (w.m l), ← mul_sub, abs_mul, abs_mul, mul_left_comm w.ε]
  exact mul_le_mul_of_nonneg_left (w.page.slope l t d h h') (abs_nonneg _)

/-- If a point lies within the two chord errors, transversality controls its abscissa. -/
private lemma transverse {K ε m n x y A B : ℝ} (hk : 1 ≤ K) (he : 4*ε*K ≤ 1)
    (hs : 1 ≤ K*|m-n|) (hm : |y-m*x| ≤ ε*|x| + A) (hn : |y-n*x| ≤ ε*|x| + B) :
    |x| ≤ 2*K*(A+B) := by
  have hgap : |m-n| * |x| ≤ (ε*|x| + B) + (ε*|x| + A) := by
    rw [← abs_mul, show (m-n)*x = (y-n*x) - (y-m*x) by ring]
    exact (abs_sub _ _).trans (add_le_add hn hm)
  linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg x),
    mul_le_mul_of_nonneg_right he (abs_nonneg x),
    mul_le_mul_of_nonneg_left hgap (zero_le_one.trans hk)]

lemma View.home_bnd (hw : w.e ∈ w.E) (hl : l ∈ w.L) : |w.X (w.home l)| ≤ 2*a.K * |w.b l| := by
  have h := home_mem hw hl
  have hne : (w.root l).1 ≠ l.1 := (mem_pairs.mp h).2.2.symm
  have hp : (w.root l, M.v w.e l.1) ∈ w.P := w.page.marks.pair hw hne
  have hz : w.x (w.root l, M.v w.e l.1) = 0 := by
    have heq : w.page.n.x (w.root l, M.v w.e l.1) = w.page.n.p w.e :=
      w.page.marks.hit w.e hw _ _ hne
    unfold x
    rw [heq, sub_self, smul_zero]
  have hc := chord (flip h) hp
  simp only [X, Y, turn w (w.root l) l, hz, Prod.fst_zero, Prod.snd_zero, sub_zero] at hc
  have hr : |w.Y (w.home l) - w.m (w.root l) * w.X (w.home l)| ≤ w.ε * |w.X (w.home l)| + 0 := by
    rw [add_zero]; exact hc
  have hm : |w.Y (w.home l) - w.m l * w.X (w.home l)| ≤ w.ε * |w.X (w.home l)| + |w.b l| :=
    le_add_of_nonneg_left (mul_nonneg w.page.b.hε.le (abs_nonneg _))
  simpa only [add_zero] using transverse a.hk w.page.small (sep h) hm hr

private lemma View.eps_bnd (w : View a) : w.ε ≤ a.K := by
  have he : 0 ≤ w.ε := w.page.b.hε.le
  have hs : 4*w.ε*a.K ≤ 1 := w.page.small
  linarith only [a.hk, hs, le_mul_of_one_le_right he a.hk]

/-- Transfer the home intercept to any crossing on the same line. -/
private lemma View.err (hw : w.e ∈ w.E) (h : (l,t) ∈ w.P) :
    |w.Y (l,t) - w.m l * w.X (l,t) - w.b l| ≤ w.ε * |w.X (l,t)| + |w.b l| / 2 := by
  have hl := (mem_pairs.mp h).1
  have hc : |w.Y (l,t) - w.m l * w.X (l,t) - w.b l| ≤ w.ε * |w.X (l,t) - w.X (w.home l)| := by
    rw [show w.Y (l,t) - w.m l * w.X (l,t) - w.b l =
      w.Y (l,t) - w.Y (w.home l) - w.m l * (w.X (l,t) - w.X (w.home l)) by unfold b; ring]
    exact chord h (home_mem hw hl)
  have hx := (abs_sub (w.X (l,t)) (w.X (w.home l))).trans
    (add_le_add le_rfl (home_bnd hw hl))
  have hs : 4*w.ε*a.K ≤ 1 := w.page.small
  refine hc.trans ((mul_le_mul_of_nonneg_left hx w.page.b.hε.le).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (w.b l))]

private lemma giant_sq (a : Frame) : 18*a.K^2 ≤ giant a :=
  mul_le_mul (by norm_num) (pow_le_pow_right₀ a.hk (by decide : 2 ≤ 6)) (sq_nonneg _) (by norm_num)

private lemma giant_lin (a : Frame) : 8*a.K ≤ giant a := by
  linarith only [a.hk, le_self_pow₀ a.hk (by decide : 2 ≠ 0), giant_sq a]

private lemma View.norm_eq (w : View a) (p : Pair) : ‖w.x p‖ = max |w.X p| |w.Y p| := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

lemma View.line_bnd (hw : w.e ∈ w.E) (h : (l,t) ∈ w.P) : |w.b l| ≤ giant a * ‖w.x (l,t)‖ := by
  have hK := zero_le_one.trans a.hk
  have hx : |w.X (l,t)| ≤ ‖w.x (l,t)‖ := by rw [norm_eq]; exact le_max_left _ _
  have hy : |w.Y (l,t)| ≤ ‖w.x (l,t)‖ := by rw [norm_eq]; exact le_max_right _ _
  have he := err hw h
  rw [abs_sub_comm] at he
  have hi := (abs_sub_abs_le_abs_sub _ _).trans he
  have hm := abs_sub (w.Y (l,t)) (w.m l * w.X (l,t))
  rw [abs_mul] at hm
  have h₁ := mul_le_mul (bnd (mem_pairs.mp h).1) hx (abs_nonneg _) hK
  have h₂ := mul_le_mul w.eps_bnd hx (abs_nonneg _) hK
  have h₃ := hy.trans (le_mul_of_one_le_left (norm_nonneg _) a.hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (giant_lin a) (norm_nonneg _))
  linarith only [hi, hm, h₁, h₂, h₃, abs_nonneg (w.Y (l,t))]

private lemma View.offset (hw : w.e ∈ w.E) (h : (l,t) ∈ w.P) (hb : |w.b l| ≤ H) :
    |w.Y (l,t) - w.m l * w.X (l,t)| ≤ w.ε * |w.X (l,t)| + 2*H := by
  have hi := (abs_sub_abs_le_abs_sub _ _).trans (err hw h)
  linarith only [hi, hb, abs_nonneg (w.b l)]

private lemma View.norm_est (hw : w.e ∈ w.E) (h : (l,t) ∈ w.P) (hb : |w.b l| ≤ H)
    (hx : |w.X (l,t)| ≤ 8*a.K*H) : ‖w.x (l,t)‖ ≤ giant a * H := by
  have hH := (abs_nonneg _).trans hb
  have hK := zero_le_one.trans a.hk
  rw [norm_eq]
  refine max_le (hx.trans (mul_le_mul_of_nonneg_right (giant_lin a) hH)) ?_
  have hi := (abs_sub_abs_le_abs_sub _ _).trans (offset hw h hb)
  rw [abs_mul] at hi
  have h₁ := mul_le_mul (bnd (mem_pairs.mp h).1) hx (abs_nonneg _) hK
  have h₂ := mul_le_mul w.eps_bnd hx (abs_nonneg _) hK
  have h₃ := le_mul_of_one_le_left hH (one_le_pow₀ a.hk : 1 ≤ a.K^2)
  linarith only [hi, h₁, h₂, h₃, mul_le_mul_of_nonneg_right (giant_sq a) hH]

lemma View.x_bnd (hw : w.e ∈ w.E) (h : (l,t) ∈ w.P) (hb : |w.b l| ≤ H) (hx : |w.X (l,t)| ≤ H) :
    ‖w.x (l,t)‖ ≤ giant a * H := by
  exact norm_est hw h hb (hx.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hx)
    (by linarith only [a.hk])))

lemma View.cross_bnd (hw : w.e ∈ w.E) (h : (l,t) ∈ w.P) (hb : |w.b l| ≤ H) (ht : |w.b t| ≤ H) :
    ‖w.x (l,t)‖ ≤ giant a * H := by
  have ht' : |w.Y (l,t) - w.m t * w.X (l,t)| ≤ w.ε * |w.X (l,t)| + 2*H := by
    unfold X Y
    rw [turn w l t]
    exact offset hw (flip h) ht
  have hx := transverse a.hk w.page.small (sep h) (offset hw h hb) ht'
  exact norm_est hw h hb (by linarith only [hx])

end Erdos104.Z
