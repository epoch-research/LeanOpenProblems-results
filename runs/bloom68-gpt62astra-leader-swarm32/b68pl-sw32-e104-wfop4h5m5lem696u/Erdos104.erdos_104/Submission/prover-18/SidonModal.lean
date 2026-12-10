import Submission.ParabolicCells

/-! # Stability of the geometric size at a Sidon split

A rectangle-free graph of record pairs with almost full product mass has an almost
full atom in one of its roles. The Latin condition on the third record and a strict
AM-GM estimate on this large atom force one child with almost all *actual* labels in
every role. None of the three parent roles is assumed injective on records.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.ParabolicCells
open Finset
variable {W U V P : Type*}

structure Law (U : Type*) where
  S : Finset U
  w : U → ℝ
  nn : ∀ i∈S, 0≤w i
  total : ∑ i∈S,w i = 1

namespace Law
variable (B : Law U) (C : Law V)
lemma le_one {i} (h : i∈B.S) : B.w i ≤ 1 := B.total ▸ single_le_sum (f := B.w) B.nn h

def edges (R : U → V → Prop) := ∑ i∈B.S, B.w i * ∑ j∈C.S, if R i j then C.w j else 0

/-- Near-full Sidon graphs on two arbitrary finite distributions have a near-atom. -/
theorem dominant (R : U→V→Prop) (hr : NoBox R) {τ : ℝ} (ht : 0<τ) (ht' : τ≤1)
    (h : 1-τ^2/3 ≤ B.edges C R) :
    (∃ i∈B.S, 1-τ≤B.w i) ∨ ∃ j∈C.S, 1-τ≤C.w j := by
  by_contra! H
  obtain ⟨hB,hC⟩ := H
  let v i j := if R i j then C.w j else 0
  let r i := ∑ j∈C.S,v i j
  let e := ∑ i∈B.S,B.w i*r i
  change 1-τ^2/3 ≤ e at h
  have hvar : e^2 ≤ ∑ i∈B.S, B.w i*r i^2 := by
    have H : 0 ≤ ∑ i∈B.S, B.w i*(r i-e)^2 := sum_nonneg fun i hi ↦ mul_nonneg (B.nn i hi) (sq_nonneg _)
    simp_rw [show ∀ i, B.w i*(r i-e)^2 = B.w i*r i^2 - (B.w i*r i)*(2*e) + B.w i*e^2 by intro i;ring, sum_add_distrib,sum_sub_distrib,← sum_mul,B.total,one_mul] at H
    change 0 ≤ (∑ i∈B.S,B.w i*r i^2) - e*(2*e) + e^2 at H
    linarith
  let cap (j k : V) := if j=k then 1 else 1-τ
  have hpair (j k : V) (hj : j∈C.S) (hk : k∈C.S) :
      (∑ i∈B.S, B.w i * (v i j * v i k)) ≤ C.w j * C.w k * cap j k := by
    let S := B.S.filter (fun i ↦ R i j ∧ R i k)
    have he : (∑ i∈B.S, B.w i * (v i j * v i k)) = (C.w j*C.w k)*(∑ i∈S,B.w i) := by
      rw [mul_sum,sum_filter]; apply sum_congr rfl; intro i _
      by_cases a : R i j <;> by_cases b : R i k <;> simp [v,a,b,mul_comm]
    rw [he]; apply mul_le_mul_of_nonneg_left _ (mul_nonneg (C.nn j hj) (C.nn k hk))
    by_cases heq : j=k
    · simp only [cap,heq,if_true]; rw [← B.total]; exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i hi _ ↦ B.nn i hi)
    · simp only [cap,heq,if_false]
      rcases S.eq_empty_or_nonempty with hem | ⟨i,hi⟩
      · simp [hem,ht']
      · have hs : S = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,fun i' hi' ↦
            (hr i' i j k (mem_filter.mp hi').2.1 (mem_filter.mp hi').2.2 (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2).resolve_right heq⟩
        simpa [hs] using (hB i (mem_filter.mp hi).1).le
  have hsq (j : V) (hj : j ∈ C.S) :
      (∑ k∈C.S, C.w j * C.w k * cap j k) = C.w j*(1-τ) + τ*(C.w j)^2 := by
    calc
      _ = ∑ k∈C.S, (C.w k*(C.w j*(1-τ)) + if j=k then τ*(C.w j)^2 else 0) := by
        apply sum_congr rfl; intro k _; by_cases h : j=k <;> simp [cap,h] <;> ring
      _ = _ := by simp [sum_add_distrib,← sum_mul,C.total,hj]
  have hCsum : ∑ j∈C.S, (C.w j)^2 ≤ 1-τ := calc
    _ ≤ ∑ j∈C.S, C.w j*(1-τ) := sum_le_sum fun j hj ↦ by rw [sq]; exact mul_le_mul_of_nonneg_left (hC j hj).le (C.nn j hj)
    _ = _ := by rw [← sum_mul,C.total,one_mul]
  have hrw (i : U) : B.w i * r i^2 = ∑ j∈C.S, ∑ k∈C.S, B.w i*(v i j*v i k) := by
    simp only [r,sq,sum_mul,mul_sum]
    rw [sum_comm]
  have hu : e^2 ≤ 1-τ^2 := calc
    _ ≤ ∑ i∈B.S, B.w i*r i^2 := hvar
    _ = ∑ j∈C.S, ∑ k∈C.S, ∑ i∈B.S,B.w i*(v i j*v i k) := by
      simp only [hrw]; rw [sum_comm (s := B.S)]; apply sum_congr rfl; intro j _; rw [sum_comm]
    _ ≤ ∑ j∈C.S, ∑ k∈C.S,C.w j*C.w k*cap j k := sum_le_sum fun j hj ↦ sum_le_sum fun k hk ↦ hpair j k hj hk
    _ = (1-τ) + τ*∑ j∈C.S, (C.w j)^2 := by rw [sum_congr rfl hsq,sum_add_distrib,← mul_sum,← sum_mul,C.total,one_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hCsum ht.le]
  nlinarith [sq_nonneg (1-e),sq_pos_of_pos ht]
end Law

/-- Geometric weight W=(ABC)^(2/3) of a profile or of three fractions. -/
def geom (a b c : ℝ) := (a*b*c)^(2/3:ℝ)

lemma geom_nn {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) : 0≤geom a b c :=
  Real.rpow_nonneg (by positivity) _

lemma geom_scaled {a b c t : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (ht : 0<t) :
    3*geom a b c ≤ t*(a*b) + t*(a*c) + b*c/t^2 := by
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := (1/3:ℝ)) (w₂ := 1/3) (w₃ := 1/3)
      (p₁ := t*(a*b)) (p₂ := t*(a*c)) (p₃ := b*c/t^2) (by norm_num) (by norm_num) (by norm_num)
      (by positivity) (by positivity) (by positivity) (by norm_num)
  rw [← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity),
      show t*(a*b)*(t*(a*c))*(b*c/t^2)=(a*b*c)^2 by field_simp,
      ← Real.rpow_natCast_mul (by positivity) 2] at h
  unfold geom; norm_num at h ⊢; linarith

lemma geom_row {a b c η : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (ha' : a≤1) (hb' : b≤1) (hc' : c≤1) (hη : a≤1-η ∨ b≤1-η ∨ c≤1-η) :
    geom a b c ≤ ((a+c)/2)*(1-η/6) := by
  let q := (a+c)/2
  have hq : 0≤q := by dsimp [q]; positivity
  have hac : a*c≤q^2 := by dsimp [q]; nlinarith [sq_nonneg (a-c)]
  have hm : 1/3*q + 2/3*b ≤ 1-η/6 := by dsimp [q]; rcases hη with H|H|H <;> linarith
  have g := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1/3:ℝ)) (w₂ := 2/3) (by norm_num) (by norm_num) hq hb (by norm_num)
  calc
    geom a b c ≤ (q^2*b)^(2/3:ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hac hb]) (by norm_num)
    _ = q*(q^(1/3:ℝ)*b^(2/3:ℝ)) := by
      rw [Real.mul_rpow (sq_nonneg _) hb, ← Real.rpow_natCast_mul hq 2,
        show ((2:ℕ):ℝ) * (2/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add_of_nonneg hq (by norm_num) (by norm_num),Real.rpow_one,mul_assoc]
    _ ≤ q*(1-η/6) := mul_le_mul_of_nonneg_left (g.trans hm) hq
end Erdos104.ParabolicCells
