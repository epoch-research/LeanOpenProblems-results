import Submission.Sample
import Submission.Fine

/-! # Borel finite clouds around all points of the plane -/

namespace Erdos508.Average
open Filter Topology MeasureTheory Finset TopologicalSpace Observation
open scoped BigOperators
noncomputable section

abbrev Batch (n : ℕ) := Fin (4^n)

structure Cloud (ρ : ℕ → ℝ) where
  b : Index → ℂ
  q : (n : ℕ) → ℂ → Batch n → Index
  meas : ∀ n i, Measurable fun x => q n x i
  close : ∀ n x i, dist x (b (q n x i)) < ρ n
  inj : ∀ n x, Function.Injective (fun i => b (q n x i))

theorem has_cloud (ρ : ℕ → ℝ) (h : ∀ n, 0 < ρ n) : Nonempty (Cloud ρ) := by
  classical
  let t := denseSeq ℂ
  have ex (n : ℕ) (x) : ∃ k, dist x (t k) < ρ n / 2 :=
    (denseRange_denseSeq ℂ).exists_dist_lt _ (half_pos (h _))
  let k (n x) := Nat.find (ex n x)
  let u (n) := Set.Infinite.natEmbedding _ (Set.Ioo_infinite (half_pos (h n)))
  let b (i : Index) := t i.2.1 + ((u i.1 i.2.2).val : ℂ)
  refine ⟨b,fun n x i => (n,k n x,i.val),?_,?_,?_⟩
  · intro n i
    have m : Measurable (k n) := measurable_find (ex n) (fun a =>
      measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
    exact measurable_const.prodMk (m.prodMk measurable_const)
  · intro n x i
    apply lt_of_le_of_lt (dist_triangle _ (t (k n x)) _)
    have a : dist x (t (k n x)) < ρ n / 2 := Nat.find_spec (ex n x)
    have e := (u n i.val).property
    change dist _ _ + dist (t _) (t _ + ((u n i.val).val : ℂ)) < _
    rw [dist_self_add_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e.1]
    linarith [e.2]
  · intro n x i j e
    change t _ + ((u n i.val).val : ℂ) = t _ + ((u n j.val).val : ℂ) at e
    exact Fin.ext ((u n).injective (Subtype.ext (Complex.ofReal_injective (add_left_cancel e))))

namespace Bounds
variable {c : ℂ → ℝ} (hc : Radial c) (B : Bounds c) (C : Cloud B.ρ)

include hc in
lemma self_le (n : ℕ) (x : ℂ) :
    moment c C.b (C.q n x) (C.q n x) ≤ B.L + 2 * err n ^ 2 := by
  apply expect_le univ_nonempty
  intro i _
  let f (j : Batch n) := B.L + err n ^ 2 + (if i = j then (1:ℝ) else 0)
  apply (expect_le_expect (g := f) (fun j _ => ?_)).trans
  · unfold f
    rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card]
    simp only [sum_ite_eq,mem_univ,if_true,Fintype.card_fin,Batch,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (1:ℝ)/4^n = err n^2 by unfold err; rw [← one_pow n (M := ℝ), ← div_pow,← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
    linarith
  · unfold f
    split_ifs with e
    · subst j
      rw [sub_self,hc.one]
      linarith [B.hL,sq_nonneg (err n)]
    · rw [add_zero]
      exact B.upper n x _ _ (C.close n x i) (C.close n x j) ((C.inj n x).ne e)

lemma step_ge (n : ℕ) (x : ℂ) :
    B.L - err n ^ 2 ≤ moment c C.b (C.q n x) (C.q (n+1) x) :=
  le_expect univ_nonempty fun i _ => le_expect univ_nonempty fun j _ =>
    B.lower n x _ _ (C.close n x i) (C.close (n+1) x j)

lemma unit_le (n : ℕ) {x y : ℂ} (e : dist x y = 1) :
    moment c C.b (C.q n x) (C.q n y) ≤ err n :=
  expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun j _ =>
    B.unit n x y _ _ e (C.close n x i) (C.close n y j)

end Bounds
end
end Erdos508.Average
