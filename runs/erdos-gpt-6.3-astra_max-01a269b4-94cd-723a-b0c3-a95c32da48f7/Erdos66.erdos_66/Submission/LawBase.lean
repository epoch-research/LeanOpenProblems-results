import Mathlib

/-! Elementary finite probability. The sample space need not be finite,
but all laws used below have finite support. -/
namespace Erdos66
open Finset
noncomputable section

structure Law (Ω : Type) where
  avg : (Ω → ℝ) → ℝ
  repr : ∃ (s : Finset Ω) (w : Ω → ℝ), (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x) = 1 ∧
    ∀ f, avg f = ∑ x ∈ s, w x * f x

namespace Law
variable {Ω V W : Type}

open scoped Classical in
def prob (μ : Law Ω) (P : Ω → Prop) : ℝ := μ.avg fun x ↦ if P x then 1 else 0

lemma avg_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g := by
  obtain ⟨s, w, hw, _, hμ⟩ := μ.repr
  simp only [hμ]
  exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (h i) (hw i hi)

@[simp] lemma avg_const (μ : Law Ω) (a : ℝ) : μ.avg (fun _ ↦ a) = a := by
  obtain ⟨s, w, _, hw, hμ⟩ := μ.repr
  rw [hμ, ← sum_mul, hw, one_mul]

lemma avg_add (μ : Law Ω) (f g : Ω → ℝ) :
    μ.avg (fun x ↦ f x + g x) = μ.avg f + μ.avg g := by
  obtain ⟨s, w, _, _, hμ⟩ := μ.repr
  simp only [hμ, mul_add, sum_add_distrib]

lemma avg_mul (μ : Law Ω) (f : Ω → ℝ) (a : ℝ) :
    μ.avg (fun x ↦ f x * a) = μ.avg f * a := by
  obtain ⟨s, w, _, _, hμ⟩ := μ.repr
  simp only [hμ, sum_mul, mul_assoc]

lemma avg_comm (μ : Law Ω) (ν : Law V) (f : Ω → V → ℝ) :
    μ.avg (fun x ↦ ν.avg (f x)) = ν.avg (fun y ↦ μ.avg (fun x ↦ f x y)) := by
  obtain ⟨s, w, _, _, hm⟩ := μ.repr
  obtain ⟨t, v, _, _, hn⟩ := ν.repr
  simp only [hm, hn, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  ring

lemma avg_sum {ι : Type*} (μ : Law Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    μ.avg (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.avg (f i) := by
  obtain ⟨t, w, _, _, hμ⟩ := μ.repr
  simp only [hμ, mul_sum]
  rw [sum_comm]

lemma prob_nonneg (μ : Law Ω) (P : Ω → Prop) : 0 ≤ μ.prob P := by
  rw [← μ.avg_const 0]
  exact μ.avg_mono fun x ↦ by split <;> norm_num

lemma prob_le_one (μ : Law Ω) (P : Ω → Prop) : μ.prob P ≤ 1 := by
  conv_rhs => rw [← μ.avg_const 1]
  exact μ.avg_mono fun x ↦ by split <;> norm_num

lemma prob_mono (μ : Law Ω) {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : μ.prob P ≤ μ.prob Q := by
  apply μ.avg_mono
  intro x
  split_ifs <;> norm_num
  grind

lemma prob_or_le (μ : Law Ω) (P Q : Ω → Prop) :
    μ.prob (fun x ↦ P x ∨ Q x) ≤ μ.prob P + μ.prob Q := by
  unfold prob
  rw [← avg_add]
  exact μ.avg_mono fun x ↦ by split_ifs <;> (first | omega | tauto | norm_num)

lemma prob_union_le {ι : Type*} (μ : Law Ω) (s : Finset ι) (P : ι → Ω → Prop) :
    μ.prob (fun x ↦ ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, μ.prob (P i) := by
  classical
  unfold prob
  rw [← μ.avg_sum s (fun i x ↦ if P i x then 1 else 0)]
  refine μ.avg_mono fun x ↦ ?_
  split
  · rename_i h
    obtain ⟨i, hi, hp⟩ := h
    exact (if_pos hp).symm.le.trans (single_le_sum (f := fun j ↦ if P j x then (1:ℝ) else 0)
      (fun j _ ↦ by split <;> norm_num) hi)
  · exact sum_nonneg fun i _ ↦ by split <;> norm_num

def uniform (s : Finset Ω) (hs : s.Nonempty) : Law Ω where
  avg f := ∑ x ∈ s, (s.card : ℝ)⁻¹ * f x
  repr := by
    refine ⟨s, fun _ ↦ (s.card : ℝ)⁻¹, fun _ _ ↦ by positivity, ?_, fun _ ↦ rfl⟩
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (card_pos.mpr hs).ne'

def coin (p : ℝ) (hp : p ∈ Set.Icc 0 1) : Law Bool where
  avg f := (1-p)*f false + p*f true
  repr := by
    refine ⟨univ, fun b ↦ if b then p else 1-p, ?_, ?_, ?_⟩
    · rintro (_|_) _ <;> simp [hp.1, hp.2]
    · simp
    · intro f
      simp [add_comm]

open scoped Classical in
/-- Independence specified by invariance under resampling any one coordinate. -/
def Indep (μ : Law (V → W)) (s : Finset V) (L : V → Law W) : Prop :=
  ∀ i ∈ s, ∀ f : (V → W) → ℝ,
    μ.avg f = μ.avg (fun ω ↦ (L i).avg fun y ↦ f (Function.update ω i y))

/-- Bernoulli probabilities, extended by truncation outside [0,1]. -/
def bern (p : V → ℝ) (i : V) : Law Bool :=
  coin (max 0 (min 1 (p i))) ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

lemma bern_avg {p : V → ℝ} {i : V} (hp : p i ∈ Set.Icc 0 1) (f : Bool → ℝ) :
    (bern p i).avg f = (1-p i)*f false + p i*f true := by
  simp [bern, coin, min_eq_right hp.2, max_eq_right hp.1]

end Law
end
end Erdos66
