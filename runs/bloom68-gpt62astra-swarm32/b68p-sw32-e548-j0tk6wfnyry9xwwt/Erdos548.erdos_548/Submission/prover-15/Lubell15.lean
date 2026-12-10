import FormalConjecturesUtil

/-! Uniformly choose a prefix length between zero and the size of a random ordering.
Computation of the loss probability for a family of allowed prefixes. -/
namespace Erdos548.Main15
open Finset
open scoped Classical
variable {α : Type*}

noncomputable def wt (n j : ℕ) : ℚ := (j.factorial : ℚ) * (n-j).factorial
noncomputable def raw (X : Finset α) (f : Finset α → ℚ) : ℚ :=
  ∑ S ∈ X.powerset, wt X.card S.card * f S

lemma raw_add (X : Finset α) (f g : Finset α → ℚ) : raw X (fun S => f S + g S) = raw X f + raw X g := by
  simp only [raw, mul_add, sum_add_distrib]

lemma raw_le (X : Finset α) {f g : Finset α → ℚ} (h : ∀ S ⊆ X, f S ≤ g S) :
    raw X f ≤ raw X g := by
  apply sum_le_sum; intro S hS; unfold wt; gcongr; exact h S (mem_powerset.mp hS)

lemma raw_nonneg (X : Finset α) {f : Finset α → ℚ} (h : ∀ S ⊆ X, 0 ≤ f S) : 0 ≤ raw X f :=
  sum_nonneg fun S hS => mul_nonneg (by unfold wt; positivity) (h S (mem_powerset.mp hS))

lemma raw_compl (X : Finset α) (f : Finset α → ℚ) : raw X (fun S => f (X \ S)) = raw X f := by
  classical
  unfold raw
  refine sum_bij' (fun S _ => X \ S) (fun S _ => X \ S) (fun S h => ?_) (fun S h => ?_)
    (fun S h => ?_) (fun S h => ?_) (fun S h => ?_)
  · simp
  · simp
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · have hS := card_le_card (mem_powerset.mp h)
    rw [card_sdiff_of_subset (mem_powerset.mp h)]
    simp only [wt, Nat.sub_sub_self hS, mul_comm (S.card.factorial : ℚ)]

lemma raw_del (X : Finset α) (f : Finset α → ℚ) :
    raw X f = (X.card.factorial : ℚ) * f X + ∑ v ∈ X, raw (X.erase v) f := by
  classical
  have he (v) : (X.erase v).powerset = X.powerset.filter (v ∉ ·) := by
    ext S
    simp only [mem_powerset, mem_filter]; exact subset_erase
  have hre : (∑ v ∈ X, raw (X.erase v) f) =
      ∑ S ∈ X.powerset, ∑ v ∈ X, if v ∉ S then wt (X.card-1) S.card * f S else 0 := by
    rw [sum_comm]; apply sum_congr rfl
    intro v hv; rw [raw, he, card_erase_of_mem hv, sum_filter]
  rw [hre]
  have heX := X.mem_powerset_self
  conv_lhs => rw [raw, ← sum_erase_add _ _ heX]
  have hzero : (∑ v ∈ X, if v ∉ X then wt (X.card-1) X.card * f X else 0) = 0 := sum_eq_zero fun v hv => by simp [hv]
  rw [← sum_erase_add X.powerset (fun S => ∑ v ∈ X, if v ∉ S then wt (X.card-1) S.card * f S else 0) heX, hzero, add_zero]
  rw [add_comm (_* f X)]
  congr 1
  · apply sum_congr rfl; intro S hS
    obtain ⟨hne, hsub⟩ := mem_erase.mp hS
    have hSX := mem_powerset.mp hsub
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSX, hne⟩)
    rw [← sum_filter]; have hset : X.filter (· ∉ S) = X \ S := by ext; simp
    rw [hset, sum_const, card_sdiff_of_subset hSX, nsmul_eq_mul]
    have hdiff : X.card - S.card = (X.card - 1 - S.card) + 1 := by omega
    simp only [wt]; nth_rw 1 [hdiff]; rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hdiff]; push_cast; ring
  · simp [wt]

lemma raw_congr (X : Finset α) {f g : Finset α → ℚ} (h : ∀ S ⊆ X, f S = g S) : raw X f = raw X g :=
  sum_congr rfl fun S hS => congrArg _ (h S (mem_powerset.mp hS))

lemma raw_ins (X : Finset α) (f : Finset α → ℚ) :
    raw X f = (X.card.factorial : ℚ) * f ∅ + ∑ v ∈ X, raw (X.erase v) (fun S => f (insert v S)) := by
  classical
  calc raw X f = raw X (fun S => f (X \ S)) := (raw_compl ..).symm
    _ = _ := by
      rw [raw_del X]; simp only [Finset.sdiff_self]
      congr 1
      apply sum_congr rfl; intro v hv
      rw [← raw_compl _ (fun S => f (X \ S))]
      apply raw_congr; intro S hS; congr 1; ext x
      have hsub := hS.trans (erase_subset ..)
      simp only [mem_sdiff, mem_erase, mem_insert]; by_cases e : x = v
      · subst x; simp [hv]
      · have hx : x ∈ S → x ∈ X := @hsub x
        simp [e]; tauto

lemma raw_one (X : Finset α) : raw X (fun _ => 1) = (X.card+1).factorial := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [raw_del]; simp only [mul_one]
    calc _ = (X.card.factorial : ℚ) + ∑ _v ∈ X, (X.card.factorial : ℚ) := by
           congr 1; apply sum_congr rfl; intro v hv
           rw [ih _ (erase_ssubset hv), card_erase_add_one hv]
         _ = _ := by simp [Nat.factorial_succ, add_mul, add_comm]

noncomputable def bad (P : Finset α → Prop) (S : Finset α) : ℚ := if P S then 0 else 1

noncomputable def loss (X : Finset α) (P : Finset α → Prop) : ℚ :=
  raw X (bad P) / ((X.card + 1).factorial : ℚ)

lemma loss_nonneg (X : Finset α) (P : Finset α → Prop) : 0 ≤ loss X P := by
  exact div_nonneg (raw_nonneg _ (fun S _ => by simp only [bad]; split <;> norm_num)) (by positivity)

lemma loss_mono (X : Finset α) {P Q : Finset α → Prop} (h : ∀ S ⊆ X, P S → Q S) : loss X Q ≤ loss X P := by
  unfold loss
  gcongr
  apply raw_le; intro S hs; specialize h S hs
  simp only [bad]; split <;> split <;> simp_all

lemma loss_false (X : Finset α) (P : Finset α → Prop) (h : ∀ S ⊆ X, ¬P S) : loss X P = 1 := by
  unfold loss
  have hraw : raw X (bad P) = raw X (fun _ => 1) := raw_congr _ (fun S hs => by simp [bad, h S hs])
  rw [hraw, raw_one]; exact div_self (by positivity)

lemma loss_true (X : Finset α) (P : Finset α → Prop) (h : ∀ S ⊆ X, P S) : loss X P = 0 := by
  unfold loss
  have hz : raw X (bad P) = raw X (fun _ => 0) := raw_congr _ (fun S hs => by simp [bad, h S hs])
  rw [hz]; simp [raw]

lemma raw_glue (X : Finset α) {P Q R : Finset α → Prop}
    (h : ∀ U ⊆ X, ∀ A ⊆ U, P A → Q (U \ A) → R U) :
    raw X (bad R) ≤ raw X (bad P) + raw X (bad Q) := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases he : R X
    · rw [raw_del X (bad R), raw_del X (bad P), raw_del X (bad Q)]
      simp only [bad, if_pos he, mul_zero, zero_add]
      have hi : (∑ v ∈ X, raw (X.erase v) (bad R)) ≤
          (∑ v ∈ X, raw (X.erase v) (bad P)) + ∑ v ∈ X, raw (X.erase v) (bad Q) := by
        rw [← sum_add_distrib]; apply sum_le_sum; intro v hv
        exact ih _ (erase_ssubset hv) (fun U hU => h U (hU.trans (erase_subset ..)))
      by_cases hp : P X <;> by_cases hq : Q X <;> simp_all <;> linarith [show (0:ℚ) ≤ X.card.factorial by positivity]
    · rw [← raw_compl X (bad Q), ← raw_add]
      apply raw_le; intro S hS
      have hnot := h X Subset.rfl S hS
      simp only [bad]; split <;> split <;> split <;> simp_all

lemma loss_glue (X : Finset α) {P Q R : Finset α → Prop}
    (h : ∀ U ⊆ X, ∀ A ⊆ U, P A → Q (U \ A) → R U) : loss X R ≤ loss X P + loss X Q := by
  unfold loss; rw [← add_div]; gcongr; exact raw_glue X h

lemma pivot_exact (X : Finset α) (P : Finset α → Prop) :
    ∑ v ∈ X, (loss (X.erase v) P - loss (X.erase v) (fun S => P (insert v S))) =
    bad P ∅ - bad P X := by
  classical
  have e1 := raw_del X (bad P)
  have e2 := raw_ins X (bad P)
  have e3 : (∑ v ∈ X, (loss (X.erase v) P - loss (X.erase v) (fun S => P (insert v S)))) =
    ((∑ v ∈ X, raw (X.erase v) (bad P)) - ∑ v ∈ X, raw (X.erase v) (fun S => bad P (insert v S))) /
        (X.card.factorial : ℚ) := by
    rw [← sum_sub_distrib, Finset.sum_div]
    apply sum_congr rfl; intro v hv
    rw [loss, loss, card_erase_add_one hv, ← sub_div]; rfl
  rw [e3]; apply (div_eq_iff (by positivity : (X.card.factorial : ℚ) ≠ 0)).mpr; linarith

end Erdos548.Main15
