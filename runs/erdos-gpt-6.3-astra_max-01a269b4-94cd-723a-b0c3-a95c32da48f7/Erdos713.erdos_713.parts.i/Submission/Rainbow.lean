import Mathlib
import Submission.RainbowWords

/-!
# Weighted rainbow cycle lemma

Use the symmetric normalized adjacency matrix. For walks with a conflict at
position zero, sum first over the two segments of lengths `m` and `m-1` after
the initial arc, keeping the meeting vertex. Cauchy–Schwarz splits off the
shorter segment; the local tag bound is applied on the longer one.
-/

open Finset Function
namespace EP713
noncomputable section
open scoped Classical

namespace Rainbow

variable {V A W : Type} (s : A → V) (r : A → A) (tags : A → Finset W)

lemma footprint_card {b : ℕ} (hb : ∀ a, (tags a).card ≤ b) (P : List A) :
    #(footprint tags P) ≤ P.length * b := by
  calc
    _ ≤ ∑ a ∈ P.toFinset, #(tags a) := card_biUnion_le
    _ ≤ ∑ _a ∈ P.toFinset, b := sum_le_sum fun a _ => hb a
    _ ≤ P.length * b := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b P.toFinset_card_le

variable [Fintype A]

/-- The local bound extends to a set of possible conflicting tags. -/
lemma conflict_prob {ε : ℝ} (hε : 0 < ε)
    (hconf : ∀ v w, (#{a | s a = v ∧ w ∈ tags (r a)} : ℝ) ≤ ε * (#{a | s a = v} : ℝ))
    (v : V) (S : Finset W) :
    ∑ a ∈ out s v with ¬Disjoint (tags (r a)) S, prob s a ≤ (#S : ℝ) * ε := by
  let C := (out s v).filter fun a => ¬Disjoint (tags (r a)) S
  let I : W → Finset A := fun w => {a | s a = v ∧ w ∈ tags (r a)}
  have hsub : C ⊆ S.biUnion I := by
    intro a ha
    obtain ⟨ha, hc⟩ := mem_filter.mp ha
    obtain ⟨w, hw, hw'⟩ := not_disjoint_iff.mp hc
    exact mem_biUnion.mpr ⟨w, hw', mem_filter.mpr ⟨mem_univ _, (mem_out s).mp ha, hw⟩⟩
  have hc : (#C : ℝ) ≤ (#S : ℝ) * ε * #(out s v) := by
    calc
      _ ≤ (↑(∑ w ∈ S, #(I w)) : ℝ) :=
        Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ ∑ _w ∈ S, ε * (#(out s v) : ℝ) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun w _ => hconf v w
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]
  calc
    _ = ∑ _a ∈ C, (#(out s v) : ℝ)⁻¹ := by
      apply sum_congr rfl; intro a ha
      rw [prob, (mem_out s).mp (mem_filter.mp ha).1]
    _ = (#C : ℝ) * (#(out s v) : ℝ)⁻¹ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (#S : ℝ) * ε * #(out s v) * (#(out s v) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) mul_inv_le_one

variable [Fintype V]

/-- Weight of length-`m` paths from `v` to `z` that conflict with arc `a`. -/
def hit (m : ℕ) (a : A) (v z : V) : ℝ :=
  ∑ P ∈ words A m with ¬Disjoint (tags a) (footprint tags P), wordMat s r P v z

lemma hit_nn (m : ℕ) (a : A) (v z : V) : 0 ≤ hit s r tags m a v z :=
  sum_nonneg fun _ _ => wordMat_nn s r _ _ _

lemma hit_le (m : ℕ) (a : A) (v z : V) :
    hit s r tags m a v z ≤ (adj s r ^ m) v z := by
  rw [← sum_wordMat, Matrix.sum_apply]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => wordMat_nn s r _ _ _

lemma pow_nn (m : ℕ) (v z : V) : 0 ≤ (adj s r ^ m) v z := by
  rw [← sum_wordMat, Matrix.sum_apply]
  exact sum_nonneg fun _ _ => wordMat_nn s r _ _ _

/-- Fixing the middle path exposes at most `m*b` tags to the incoming arc. -/
lemma hit_sum {b : ℕ} (hb : ∀ a, (tags a).card ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hconf : ∀ v w, (#{a | s a = v ∧ w ∈ tags (r a)} : ℝ) ≤ ε * (#{a | s a = v} : ℝ))
    (m : ℕ) (v z : V) :
    ∑ a ∈ out s v, prob s a * hit s r tags m (r a) v z ≤
      (m * (b : ℝ) * ε) * (adj s r ^ m) v z := by
  rw [← sum_wordMat, Matrix.sum_apply]
  simp only [hit, sum_filter, mul_sum, mul_ite_zero, ← ite_zero_mul]
  rw [sum_comm]
  apply sum_le_sum; intro P hP
  rw [← sum_mul, ← sum_filter]
  apply mul_le_mul_of_nonneg_right _ (wordMat_nn s r _ _ _)
  apply (conflict_prob s r tags hε hconf v (footprint tags P)).trans
  apply mul_le_mul_of_nonneg_right _ hε.le
  have hc := footprint_card tags hb P
  rw [mem_words.mp hP] at hc
  exact_mod_cast hc

/-- Split a closed word as `a :: (P ++ Q)` and sum over the two paths. -/
lemma badTotal_split {m : ℕ} (hm : 2 ≤ m) :
    badTotal s r tags m = ∑ a, ∑ z, weight s r a * hit s r tags m a (s (r a)) z *
      (adj s r ^ (m-1)) z (s a) := by
  rw [badTotal, show 2*m = (m+(m-1))+1 by omega, sum_words_cons]
  apply sum_congr rfl; intro a _
  rw [sum_words_add]
  calc
    _ = ∑ P ∈ words A m, if ¬Disjoint (tags a) (footprint tags P) then
        (step s r a * (wordMat s r P * adj s r ^ (m-1))).trace else 0 := by
      apply sum_congr rfl; intro P hP
      have ht (Q : List A) : (P ++ Q).take m = P := by
        rw [← mem_words.mp hP, List.take_left]
      simp only [badWeight, Bad, ht, wordMat_cons, wordMat_append, sum_ite_irrel,
        ← Matrix.trace_sum, ← Matrix.mul_sum, sum_wordMat, sum_const_zero]
    _ = ∑ P ∈ words A m with ¬Disjoint (tags a) (footprint tags P),
        ∑ z, weight s r a * wordMat s r P (s (r a)) z * (adj s r ^ (m-1)) z (s a) := by
      simp only [sum_filter, step, Matrix.trace_single_mul, smul_eq_mul,
        Matrix.mul_apply, mul_sum, mul_assoc]
    _ = _ := by
      rw [sum_comm]
      simp only [hit, mul_sum, sum_mul]

lemma grouped_sum (F : A → V → V → ℝ) :
    ∑ a, ∑ z, F a (s a) z = ∑ v, ∑ z, ∑ a ∈ out s v, F a v z := by
  rw [← sum_fiberwise univ s]
  apply sum_congr rfl; intro v _
  rw [sum_comm]
  apply sum_congr rfl; intro z _
  apply sum_congr rfl; intro a ha
  rw [(mem_out s).mp ha]

lemma reverse_sum (hr : Involutive r) (F : A → ℝ) :
    ∑ a, F a = ∑ a, F (r a) := (Equiv.sum_comp (hr.toPerm r) F).symm

lemma first_factor (hr : Involutive r) {m : ℕ} {K : ℝ}
    (hK : ∀ v z, ∑ a ∈ out s v, prob s a * hit s r tags m (r a) v z ≤
      K * (adj s r ^ m) v z) :
    ∑ a, ∑ z, prob s (r a) * hit s r tags m a (s (r a)) z * (adj s r ^ m) (s (r a)) z ≤
      K * mom s r m := by
  rw [reverse_sum r hr]
  simp only [hr _]
  rw [grouped_sum s (fun a v z => prob s a * hit s r tags m (r a) v z * (adj s r ^ m) v z),
    mom_sqsum s r hr, mul_sum]
  apply sum_le_sum; intro v _
  rw [mul_sum]
  apply sum_le_sum; intro z _
  rw [← sum_mul, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK v z) (pow_nn s r _ _ _)

lemma second_factor (hr : Involutive r) (l : ℕ) :
    ∑ a, ∑ z, prob s a * (adj s r ^ l) z (s a) ^ 2 ≤ mom s r l := by
  rw [grouped_sum s (fun a v z => prob s a * (adj s r ^ l) z v ^ 2), mom_sqsum s r hr]
  apply sum_le_sum; intro v _
  apply sum_le_sum; intro z _
  rw [← sum_mul, pow_symm s r hr l z v]
  exact mul_le_of_le_one_left (sq_nonneg _) (sum_prob s v)

lemma double_sum_cs {R F G : A → V → ℝ}
    (hf : ∀ a z, 0 ≤ F a z) (hg : ∀ a z, 0 ≤ G a z)
    (hsq : ∀ a z, (R a z)^2 ≤ F a z * G a z) :
    (∑ a, ∑ z, R a z)^2 ≤ (∑ a, ∑ z, F a z) * (∑ a, ∑ z, G a z) := by
  simpa only [Fintype.sum_prod_type] using
    sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (A × V))
      (r := fun x => R x.1 x.2) (f := fun x => F x.1 x.2) (g := fun x => G x.1 x.2)
      (fun _ _ => hf _ _) (fun _ _ => hg _ _) (fun _ _ => hsq _ _)

/-- The middle path is already summed in `hit`. We can use `hit² ≤ hit * adj^m`
    instead of dividing by a possibly zero matrix entry. -/
lemma badTotal_upper (hr : Involutive r) {m b : ℕ} (hm : 2 ≤ m)
    (hb : ∀ a, (tags a).card ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hconf : ∀ v w, (#{a | s a = v ∧ w ∈ tags (r a)} : ℝ) ≤ ε * (#{a | s a = v} : ℝ)) :
    badTotal s r tags m ^ 2 ≤
      (m * (b : ℝ) * ε * mom s r m) * mom s r (m-1) := by
  let U := fun a z => hit s r tags m a (s (r a)) z
  let M := fun a z => (adj s r ^ m) (s (r a)) z
  let N := fun a z => (adj s r ^ (m-1)) z (s a)
  let F := fun a z => prob s (r a) * U a z * M a z
  let G := fun a z => prob s a * N a z ^ 2
  have hf : ∀ a z, 0 ≤ F a z := fun a z =>
    mul_nonneg (mul_nonneg (prob_nn s _) (hit_nn s r tags _ _ _ _)) (pow_nn s r _ _ _)
  have hg : ∀ a z, 0 ≤ G a z := fun a z => mul_nonneg (prob_nn s _) (sq_nonneg _)
  have hs (a : A) (z : V) : (weight s r a * U a z * N a z)^2 ≤ F a z * G a z := by
    have hu : U a z ^ 2 ≤ U a z * M a z := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hit_le s r tags _ _ _ _) (hit_nn s r tags _ _ _ _)
    rw [mul_pow, mul_pow, weight_sq]
    calc
      _ ≤ prob s a * prob s (r a) * (U a z * M a z) * N a z ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
          (mul_nonneg (prob_nn s _) (prob_nn s _))) (sq_nonneg _)
      _ = _ := by unfold F G; ring
  have hF : ∑ a, ∑ z, F a z ≤ m * (b : ℝ) * ε * mom s r m :=
    first_factor s r tags hr (hit_sum s r tags hb hε hconf m)
  have hG : ∑ a, ∑ z, G a z ≤ mom s r (m-1) := second_factor s r hr _
  rw [badTotal_split s r tags hm]
  exact (double_sum_cs hf hg hs).trans (mul_le_mul hF hG
    (sum_nonneg fun a _ => sum_nonneg fun z _ => hg a z)
    ((sum_nonneg fun a _ => sum_nonneg fun z _ => hf a z).trans hF))

end Rainbow

/-- This interface does not need simple graph, bipartition, etc. It uses a set of directed arcs A with an involution `rev`. Tags from finite type W. `tags a` should contain the tags of the *source* vertex of a, as well as internal labels of the edge (and NOT the target). `rev` compatibility with tags is NOT required. -/
theorem rainbow_cycle {V A W : Type} [Fintype V] [Fintype A] [Nonempty A]
    (src : A → V) (rev : A → A) (hrev : Involutive rev)
    (tags : A → Finset W) (m b : ℕ) (hm : 2 ≤ m) (hb : ∀ a, (tags a).card ≤ b)
    (ε : ℝ) (hε : 0 < ε)
    (hconf : ∀ v w, (#{a | src a = v ∧ w ∈ tags (rev a)} : ℝ) ≤
       ε * (#{a | src a = v} : ℝ))
    (hsmall : (100 * (m : ℝ)^4 * (b+1 : ℝ)^2 * ε)^m * Fintype.card V < 1) :
    letI : NeZero (2*m) := ⟨by omega⟩
    ∃ f : Fin (2*m) → A,
       (∀ i, src (rev (f i)) = src (f (i+1))) ∧
       (∀ i j, i ≠ j → Disjoint (tags (f i)) (tags (f j))) := by
  let : NeZero (2*m) := ⟨by omega⟩
  change Rainbow.HasRainbow src rev tags m
  by_contra hno
  exact Rainbow.moment_contradiction src rev hrev hm hε hsmall
    (Rainbow.badTotal_lower src rev tags hm hno)
    (Rainbow.badTotal_upper src rev tags hrev hm hb hε hconf)

end
end EP713
