import FormalConjecturesUtil
/-! # Normalized finite means for the square-Sidon collision form -/
set_option linter.unusedSectionVars false

namespace Erdos773.Native
noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]
/-- Finite-interval average, used with root index, label index or test index. -/
def av (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι
def ip (x y : ι → ℝ) : ℝ := av (fun i => x i * y i)
def L1 (x : ι → ℝ) : ℝ := av (fun i => |x i|)
def Box (x : ι → ℝ) (B : ℝ) : Prop := ∀ i, |x i| ≤ B
def act (k : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := av (fun j => k i j * x j)
def bil (k : ι → ι → ℝ) (x y : ι → ℝ) : ℝ := ip x (act k y)
/-- All probes in a compact convex balanced dictionary ball `H` see bias at most t. -/
def BiasLe (H : Set (ι → ℝ)) (x : ι → ℝ) (t : ℝ) : Prop := ∀ h ∈ H, |ip x h| ≤ t
def AtMass (H : Set (ι → ℝ)) (J : ℝ) (x : ι → ℝ) : Prop := ∃ h ∈ H, x = J • h

lemma av_congr {f g : ι → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)
lemma av_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)
@[simp] lemma av_const (a : ℝ) : av (fun _ : ι => a) = a := by
  classical
  simp [av, Fintype.card_ne_zero, mul_div_cancel_left₀]
lemma av_add (f g : ι → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av, sum_add_distrib, add_div]
lemma av_sub (f g : ι → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]
lemma av_smul (t : ℝ) (f : ι → ℝ) : av (fun i => t * f i) = t * av f := by
  simp [av, ← mul_sum, mul_div_assoc]
lemma abs_av (f : ι → ℝ) : |av f| ≤ av (fun i => |f i|) := by
  simp only [av, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : 0 ≤ (Fintype.card ι : ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
lemma L1_nonneg (x : ι → ℝ) : 0 ≤ L1 x := by unfold L1 av; positivity
lemma L1_le_of_box {x : ι → ℝ} {B : ℝ} (hx : Box x B) : L1 x ≤ B := by
  calc L1 x ≤ av (fun _ : ι => B) := av_mono hx
       _ = B := av_const _
lemma L1_sub_le (x y : ι → ℝ) : L1 (x-y) ≤ L1 x + L1 y := by
  calc L1 (x-y) ≤ av (fun i => |x i|+|y i|) := av_mono fun i => abs_sub _ _
       _ = _ := av_add _ _
lemma ip_comm (x y : ι → ℝ) : ip x y = ip y x := av_congr fun i => mul_comm _ _
lemma ip_smul_right (x y : ι → ℝ) (t : ℝ) : ip x (t • y) = t * ip x y := by
  calc _ = av (fun i => t * (x i * y i)) := av_congr fun i => by simp; ring
       _ = _ := av_smul _ _
lemma ip_smul_left (x y : ι → ℝ) (t : ℝ) : ip (t • x) y = t * ip x y := by
  rw [ip_comm, ip_smul_right, ip_comm y]
lemma ip_sub_left (x y z : ι → ℝ) : ip (x-y) z = ip x z - ip y z := by
  calc _ = av (fun i => x i*z i - y i*z i) := av_congr fun i => by simp [sub_mul]
       _ = _ := av_sub _ _
lemma ip_sub_right (x y z : ι → ℝ) : ip x (y-z) = ip x y - ip x z := by
  rw [ip_comm, ip_sub_left, ip_comm y, ip_comm z]
lemma abs_ip_le {B : ℝ} {x y : ι → ℝ} (hy : Box y B) : |ip x y| ≤ B * L1 x := by
  calc |ip x y| ≤ av (fun i => |x i*y i|) := abs_av _
       _ ≤ av (fun i => B * |x i|) := av_mono fun i => by rw [abs_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _)
       _ = _ := av_smul _ _
lemma box_act {K : ℝ} {k : ι → ι → ℝ} (hk : ∀ i j, |k i j| ≤ K) (x : ι → ℝ) :
    Box (act k x) (K * L1 x) := by
  intro i
  rw [act, L1, ← av_smul]
  exact (abs_av _).trans (av_mono fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hk i j) (abs_nonneg _))
lemma abs_bil (k : ι → ι → ℝ) {K : ℝ} (hk : ∀ i j, |k i j| ≤ K) (x y : ι → ℝ) :
    |bil k x y| ≤ K * L1 x * L1 y := by
  calc _ ≤ (K * L1 y) * L1 x := abs_ip_le (box_act hk y)
       _ = _ := by ring
end
end Erdos773.Native
