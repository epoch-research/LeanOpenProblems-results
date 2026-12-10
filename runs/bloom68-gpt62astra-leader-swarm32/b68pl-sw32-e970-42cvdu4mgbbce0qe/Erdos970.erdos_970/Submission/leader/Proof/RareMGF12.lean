import FormalConjecturesUtil
import Submission.Proof.Active17

/-! Elementary Bernstein-type moment inequality on a finite product, with an
active-label variance factor. Suitable for sparse residue changes on sieve rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.RareMGF12
open Finset Real

noncomputable def av {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

@[simp] theorem av_const {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) :
    av (fun _ : α => r) = r := by simp [av, Fintype.card_ne_zero]

theorem av_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    av f ≤ av g := by
  unfold av; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _); exact sum_le_sum fun a _ => h a

theorem av_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    av (fun a => f a + g a) = av f + av g := by simp [av, sum_add_distrib, add_div]

theorem av_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    av (fun a => f a - g a) = av f - av g := by simp [av, sum_sub_distrib, sub_div]

theorem av_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    av (fun a => c * f a) = c * av f := by simp [av, ← mul_sum, mul_div_assoc]

theorem abs_av_sub_le {α : Type*} [Fintype α] [Nonempty α] (f g : α → ℝ) {b : ℝ}
    (hf : ∀ a, |f a - g a| ≤ b) : |av f - av g| ≤ b := by
  rw [← av_sub, abs_le]; constructor
  · exact (av_const (-b) (α:=α)).symm.trans_le (av_mono fun a => (abs_le.mp (hf a)).1)
  · exact (av_mono fun a => (abs_le.mp (hf a)).2).trans_eq (av_const b)

/-- Coordinate with at least one possible label; all labels outside `active` are
interchangeable for our observable. We allow the entire alphabet to be active. -/
structure Axis where
  sizeM1 : ℕ
  active : Finset (Fin (sizeM1 + 1))
  cost : ℝ
  cost_nonneg : 0 ≤ cost

abbrev Label (a : Axis) := Fin (a.sizeM1 + 1)
noncomputable def Axis.variance (a : Axis) : ℝ := a.active.card / ((a.sizeM1:ℝ)+1) * a.cost^2

theorem variance_le (a : Axis) (f : Label a → ℝ)
    (hop : ∀ i j, |f i - f j| ≤ a.cost)
    (hoff : ∀ i ∉ a.active, ∀ j ∉ a.active, f i = f j) :
    av (fun i => (f i - av f)^2) ≤ a.variance := by
  classical
  have hcenter (c : ℝ) : av (fun i => (f i - av f)^2) ≤ av (fun i => (f i-c)^2) := by
    have expand (r : ℝ) : av (fun i => (f i-r)^2) = av (fun i => (f i)^2) - 2*r*av f + r^2 := by
      have hx (i : Label a) : (f i-r)^2 = ((f i)^2-2*r*(f i)) + r^2 := by ring
      simp_rw [hx]; rw [av_add, av_sub, av_mul, av_const]
    rw [expand, expand]; nlinarith [sq_nonneg (av f - c)]
  obtain ⟨j,hj⟩ : ∃ j : Label a, ∀ i ∉ a.active, f i = f j := by
    by_cases h : ∃ j : Label a, j ∉ a.active
    · obtain ⟨j,hj⟩ := h; exact ⟨j,fun i hi => hoff i hi j hj⟩
    · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩
  refine (hcenter (f j)).trans ((av_mono (g := fun i => if i ∈ a.active then a.cost^2 else 0) ?_).trans_eq ?_)
  · intro i; split_ifs with hi
    · simpa [sq_abs] using sq_le_sq.mpr (show |f i - f j| ≤ |a.cost| by simpa [abs_of_nonneg a.cost_nonneg] using hop i j)
    · simp [hj i hi]
  · simp [av,Axis.variance]; ring

theorem coordinate_mgf (a : Axis) (f : Label a → ℝ)
    (hop : ∀ i j, |f i - f j| ≤ a.cost)
    (hoff : ∀ i ∉ a.active, ∀ j ∉ a.active, f i = f j)
    (t : ℝ) (ht : |t| * a.cost ≤ 1) :
    av (fun i => Real.exp (t * (f i-av f))) ≤ Real.exp (t^2*a.variance) := by
  have hd (i : Label a) : |t * (f i - av f)| ≤ 1 := by
    rw [abs_mul]; refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)) ht
    simpa using abs_av_sub_le (fun _ : Label a => f i) f (hop i)
  have ha := av_mono (g := fun i => (1 + t * (f i - av f)) + t^2*(f i - av f)^2)
    (fun i => show Real.exp (t*(f i-av f)) ≤ _ by
      nlinarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hd i))).2])
  rw [av_add, av_add, av_const, av_mul, av_sub, av_const, sub_self, mul_zero, add_zero, av_mul] at ha
  calc _ ≤ 1 + t^2 * av (fun i => (f i - av f)^2) := ha
    _ ≤ 1 + t^2*a.variance := by gcongr; exact variance_le a f hop hoff
    _ ≤ _ := by linarith [Real.add_one_le_exp (t^2 * a.variance)]

def Space : List Axis → Type
  | [] => Unit
  | a :: as => Label a × Space as

noncomputable def mean : (as : List Axis) → (Space as → ℝ) → ℝ
  | [], f => f ()
  | _ :: as, f => av fun j => mean as (fun z => f (j,z))

@[simp] theorem mean_const (as : List Axis) (c : ℝ) : mean as (fun _ => c) = c := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [mean,ih]

theorem mean_mono {as : List Axis} {f g : Space as → ℝ} (h : ∀ z, f z ≤ g z) : mean as f ≤ mean as g := by
  induction as with
  | nil => exact h ()
  | cons a as ih => exact av_mono (fun i => ih (fun z => h (i,z)))

theorem mean_sub (as : List Axis) (f g : Space as → ℝ) :
    mean as (fun z => f z - g z) = mean as f - mean as g := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [mean,ih,av_sub]

theorem mean_add (as : List Axis) (f g : Space as → ℝ) :
    mean as (fun z => f z + g z) = mean as f + mean as g := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [mean,ih,av_add]

theorem mean_mul (as : List Axis) (c : ℝ) (f : Space as → ℝ) :
    mean as (fun z => c * f z) = c * mean as f := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [mean,ih,av_mul]

/-- Recursive oscillation and inactivity hypothesis. -/
def Good : (as : List Axis) → (Space as → ℝ) → Prop
  | [], _ => True
  | a :: as, f => (∀ i j z, |f (i,z)-f (j,z)| ≤ a.cost) ∧
                    (∀ i ∉ a.active, ∀ j ∉ a.active, ∀ z, f (i,z) = f (j,z)) ∧
                    (∀ i, Good as (fun z => f (i,z)))

/-- Finite-product Bernstein-style MGF bound, effective for variance from rare
coordinates rather than all squared oscillations. -/
theorem rare_mgf (as : List Axis) (f : Space as → ℝ) (hf : Good as f)
    (t : ℝ) (ht : ∀ a ∈ as, |t| * a.cost ≤ 1) :
    mean as (fun z => Real.exp (t * (f z-mean as f))) ≤
      Real.exp (t^2*(as.map Axis.variance).sum) := by
  induction as with
  | nil => simp [mean]
  | cons a as ih =>
    let g (i : Label a) := mean as (fun z => f (i,z))
    have hop (i j : Label a) : |g i - g j| ≤ a.cost := by
      dsimp [g]; rw [← mean_sub,abs_le]; constructor
      · exact (mean_const as (-a.cost)).symm.trans_le (mean_mono fun z => (abs_le.mp (hf.1 i j z)).1)
      · exact (mean_mono fun z => (abs_le.mp (hf.1 i j z)).2).trans_eq (mean_const as a.cost)
    have hoff (i) (hi : i ∉ a.active) (j) (hj : j ∉ a.active) : g i = g j := by
      dsimp [g]; simp_rw [hf.2.1 i hi j hj]
    have hone := coordinate_mgf a g hop hoff t (ht _ (List.mem_cons_self ..))
    let C := Real.exp (t^2 * (as.map Axis.variance).sum)
    have hinner (i : Label a) : mean as (fun z => Real.exp (t*(f (i,z) - av g))) ≤ C * Real.exp (t*(g i - av g)) := by
      have he (z : Space as) : Real.exp (t*(f (i,z) - av g)) = Real.exp (t*(g i-av g)) * Real.exp (t*(f (i,z)-g i)) := by
        rw [←Real.exp_add]; congr 1; ring
      simp_rw [he]; rw [mean_mul, mul_comm C]; apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact ih _ (hf.2.2 i) (fun a ha => ht _ (List.mem_cons_of_mem _ ha))
    have hu := av_mono hinner
    rw [av_mul] at hu
    change av _ ≤ _
    refine hu.trans ((mul_le_mul_of_nonneg_left hone (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; simp; ring

/-- Two-sided version for real absolute deviations. -/
theorem rare_abs_mgf (as : List Axis) (f : Space as → ℝ) (hf : Good as f)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ a ∈ as, t * a.cost ≤ 1) :
    mean as (fun z => Real.exp (t * |f z-mean as f|)) ≤
      2 * Real.exp (t^2*(as.map Axis.variance).sum) := by
  have h₁ := rare_mgf as f hf t (by simpa only [abs_of_nonneg ht] using h)
  have h₂ := rare_mgf as f hf (-t) (by simpa only [abs_neg,abs_of_nonneg ht] using h)
  have hp := mean_mono (as:=as) (g:=fun z => Real.exp (t*(f z-mean as f)) + Real.exp ((-t)*(f z-mean as f)))
    (fun z => show Real.exp (t * |f z-mean as f|) ≤ _ by
      rcases le_total 0 (f z-mean as f) with hx|hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-t)*(f z-mean as f))]
      · rw [abs_of_nonpos hx,mul_neg,← neg_mul]; linarith [Real.exp_pos (t*(f z-mean as f))])
  rw [mean_add] at hp; rw [neg_sq] at h₂; linarith

/-- An even moment can now be transferred as an explicit polynomial by the elementary
CRT count. The inequality itself holds for all natural absolute moments. -/
theorem rare_moment (as : List Axis) (f : Space as → ℝ) (hf : Good as f)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : ∀ a ∈ as, t * a.cost ≤ 1) :
    t^k * mean as (fun z => |f z-mean as f|^k) ≤
      (k.factorial:ℝ) * (2 * Real.exp (t^2*(as.map Axis.variance).sum)) := by
  have hpos : 0 < (k.factorial:ℝ) := by positivity
  have hb (z : Space as) : (t ^ k) * |f z - mean as f|^k ≤ (k.factorial:ℝ) * Real.exp (t * |f z - mean as f|) := by
    rw [← mul_pow, mul_comm (k.factorial:ℝ)]; exact (div_le_iff₀ hpos).mp
      (Real.pow_div_factorial_le_exp _ (mul_nonneg ht (abs_nonneg _)) k)
  have hu := mean_mono hb
  rw [mean_mul, mean_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (rare_abs_mgf as f hf ht h) hpos.le)

/-- Two-sided Chernoff inequality. -/
theorem rare_tail (as : List Axis) (f : Space as → ℝ) (hf : Good as f)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ a ∈ as, t * a.cost ≤ 1) (u : ℝ) :
    Real.exp (t*u) * mean as (fun z => if u ≤ |f z-mean as f| then (1:ℝ) else 0) ≤
      2 * Real.exp (t^2*(as.map Axis.variance).sum) := by
  classical
  rw [←mean_mul]; refine (mean_mono (g := fun z => Real.exp (t * |f z - mean as f|)) ?_).trans (rare_abs_mgf as f hf ht h)
  intro z; split_ifs with hz
  · rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht)
  · rw [mul_zero]; exact (Real.exp_pos _).le

end Erdos970.RareMGF12
#print axioms Erdos970.RareMGF12.rare_mgf
#print axioms Erdos970.RareMGF12.rare_moment
#print axioms Erdos970.RareMGF12.rare_tail
