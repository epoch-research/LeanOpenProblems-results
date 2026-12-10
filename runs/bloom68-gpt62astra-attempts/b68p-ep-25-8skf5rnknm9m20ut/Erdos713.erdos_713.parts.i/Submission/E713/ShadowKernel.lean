import Submission.E713.ShadowGood
import Submission.E713.ShadowScore

/-! # Fixed-root subprobabilities and their one-time marginals -/
namespace E713.Shadow.Rows
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {r : ℝ} (R : Rows G r)

def step (h : V) (f : V → ℝ) (x : V) := av fun y ↦ R.K h x y * f y
lemma step_mono (h : V) {f g : V → ℝ} (hle : ∀ y, f y ≤ g y) (x : V) : R.step h f x ≤ R.step h g x :=
  av_mono fun y ↦ mul_le_mul_of_nonneg_left (hle y) (R.K_nn ..)
lemma step_bound (h : V) {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ y, f y ≤ c) (x : V) :
    R.step h f x ≤ c := by
  apply (R.step_mono h hf x).trans
  exact (av_mul _ _).le.trans (mul_le_of_le_one_left hc (R.row_mass ..))

def uniform (hn : r ≤ size V) (hr : 0 < r) : Law V r where
  f _ := 1
  nn _ := zero_le_one
  mass := (av_const _).le
  cap _ := (le_div_iff₀ hr).mpr (by simpa using hn)

def push (hr : 0 < r) (μ : Law V r) (h : V) : Law V r where
  f y := av fun x ↦ μ.f x * R.K h x y
  nn _ := av_nn fun x ↦ mul_nonneg (μ.nn _) (R.K_nn ..)
  mass := by
    rw [av_swap]; simp only [av_cmul]; apply le_trans _ μ.mass
    exact av_mono fun x ↦ mul_le_of_le_one_right (μ.nn _) (R.row_mass ..)
  cap y := by
    apply (av_mono (fun x ↦ mul_le_mul_of_nonneg_left (R.K_cap hr h x y) (μ.nn x))).trans
    exact (av_mul _ _).le.trans (mul_le_of_le_one_left (by positivity) μ.mass)

def pay (μ : Law V r) (f : V → ℝ) := av fun x ↦ μ.f x * f x
lemma pay_push (hr : 0 < r) (μ : Law V r) (h : V) (f : V → ℝ) : pay (R.push hr μ h) f = pay μ (R.step h f) := by
  simp only [pay,push,step,← av_mul]; rw [av_swap]; simp only [← av_cmul,mul_assoc]
lemma pay_uniform (hn : r ≤ size V) (hr : 0 < r) (f : V → ℝ) : pay (uniform hn hr) f = av f := by simp only [pay,uniform,one_mul]

def prior (hn : r ≤ size V) (hr : 0 < r) (h : Roots V) : Fin 4 → Law V r :=
  let a := uniform hn hr
  let b := R.push hr a (h 0)
  let c := R.push hr b (h 1)
  ![a,b,c,R.push hr c (h 2)]

private lemma trajectory (h : Roots V) (f : States V → ℝ) : av (fun x ↦ R.weight h x * f x) =
    av (fun a ↦ R.step (h 0) (fun b ↦ R.step (h 1) (fun c ↦ R.step (h 2) (fun d ↦ f ![a,b,c,d]) c) b) a) := by
  rw [av_four]; unfold step weight
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,mul_assoc,← av_cmul] <;> rfl

/-- Later failed moves and closure tests may be dropped, but we never divide by
the probability of surviving them. -/
lemma marginal (hn : r ≤ size V) (hr : 0 < r) (h : Roots V) (i : Fin 4) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    av (fun x ↦ R.weight h x * f (x i)) ≤ pay (R.prior hn hr h i) f := by
  rw [trajectory]
  fin_cases i
  · change _ ≤ pay (uniform hn hr) f; rw [pay_uniform]; apply av_mono; intro a
    apply R.step_bound _ (hf a); intro b; apply R.step_bound _ (hf a); intro c; apply R.step_bound _ (hf a); intro d; rfl
  · change _ ≤ pay (R.push hr (uniform hn hr) (h 0)) f; rw [pay_push,pay_uniform]; apply av_mono; intro a
    apply R.step_mono; intro b; apply R.step_bound _ (hf b); intro c; apply R.step_bound _ (hf b); intro d; rfl
  · change _ ≤ pay (R.push hr (R.push hr (uniform hn hr) (h 0)) (h 1)) f; rw [pay_push,pay_push,pay_uniform]; apply av_mono; intro a
    apply R.step_mono; intro b; apply R.step_mono; intro c; apply R.step_bound _ (hf c); intro d; rfl
  · change _ ≤ pay (R.push hr (R.push hr (R.push hr (uniform hn hr) (h 0)) (h 1)) (h 2)) f
    rw [pay_push,pay_push,pay_push,pay_uniform]; rfl

lemma fresh_score (hn : r ≤ size V) (hr : 0 < r) {D T B : ℝ} (hD : ∀ x, (G.degree x : ℝ) ≤ D)
    (hT : 0 ≤ T) (cap : ∀ x, ((overlaps G T x).card : ℝ) ≤ B) (i : Fin 3) :
    av (fun h ↦ score G (R.prior hn hr h i.castSucc) (h i)) ≤ Real.sqrt (B/r + T*D/size V) := by
  rw [av_three]; fin_cases i
  · change av (fun a ↦ av fun _ : V ↦ av fun _ : V ↦ score G (uniform hn hr) a) ≤ _
    simp only [av_const]; exact score_bound (uniform hn hr) hr hD hT cap
  · apply av_bound; intro a; change av (fun b ↦ av fun _ : V ↦ score G (R.push hr (uniform hn hr) a) b) ≤ _
    simp only [av_const]; exact score_bound _ hr hD hT cap
  · apply av_bound; intro a; apply av_bound; intro b; change av (score G (R.push hr (R.push hr (uniform hn hr) a) b)) ≤ _; exact score_bound (R.push hr (R.push hr (uniform hn hr) a) b) hr hD hT cap

end
end E713.Shadow.Rows
