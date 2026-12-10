import FormalConjecturesUtil

/-! A prefix average on the Boolean lattice. -/

open Finset
namespace Erdos548.Kernel13

variable {V : Type*} [DecidableEq V]

/-- The value of `f` on the prefix of a random permutation, cut at one of its
`X.card+1` possible lengths chosen uniformly. -/
noncomputable def avg (X : Finset V) (f : Finset V → ℚ) : ℚ :=
  (f ∅ + ∑ v : X, avg (X.erase (v : V)) (fun S => f (insert (v : V) S))) /
    (X.card + 1)
termination_by X.card
decreasing_by exact Finset.card_erase_lt_of_mem v.property

theorem first (X : Finset V) (f : Finset V → ℚ) :
    (X.card + 1 : ℚ) * avg X f =
      f ∅ + ∑ v ∈ X, avg (X.erase v) (fun S => f (insert v S)) := by
  classical
  rw [avg, Finset.sum_coe_sort X (fun v => avg (X.erase v) (fun S => f (insert v S)))]
  have h : (X.card + 1 : ℚ) ≠ 0 := by positivity
  field_simp


private theorem swap_erase (X : Finset V) (F : V → V → ℚ) :
    ∑ v ∈ X, ∑ w ∈ X.erase v, F v w = ∑ w ∈ X, ∑ v ∈ X.erase w, F v w := by
  classical
  calc
    _ = ∑ v ∈ X, ((∑ w ∈ X, F v w) - F v v) :=
      sum_congr rfl fun _ hv => sum_erase_eq_sub hv
    _ = (∑ w ∈ X, ∑ v ∈ X, F v w) - ∑ v ∈ X, F v v := by rw [sum_sub_distrib, sum_comm]
    _ = _ := by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ hw => (sum_erase_eq_sub hw).symm

theorem last (X : Finset V) (f : Finset V → ℚ) :
    (X.card + 1 : ℚ) * avg X f = f X + ∑ v ∈ X, avg (X.erase v) f := by
  classical
  induction X using Finset.strongInductionOn generalizing f with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simpa using first (∅ : Finset V) f
    have hc : 0 < X.card := card_pos.mpr hne
    have hcast (v : V) (hv : v ∈ X) : (((X.erase v).card : ℚ) + 1) = X.card := by
      rw [card_erase_of_mem hv, Nat.cast_sub (by omega)]
      norm_num
    let F (v w : V) := avg ((X.erase v).erase w) (fun S => f (insert v S))
    have h1 : (X.card : ℚ) * ∑ v ∈ X, avg (X.erase v) (fun S => f (insert v S)) =
        (X.card : ℚ)*f X + ∑ v ∈ X, ∑ w ∈ X.erase v, F v w := by
      rw [mul_sum]; simp_rw [← nsmul_eq_mul (a := f X)]
      rw [← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      simpa only [hcast v hv, insert_erase hv, F] using
        ih (X.erase v) (erase_ssubset hv) (fun S => f (insert v S))
    have h2 : (X.card : ℚ) * ∑ w ∈ X, avg (X.erase w) f =
        (X.card : ℚ)*f ∅ + ∑ w ∈ X, ∑ v ∈ X.erase w, F v w := by
      rw [mul_sum]; simp_rw [← nsmul_eq_mul (a := f ∅)]
      rw [← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun w hw => ?_
      rw [← hcast w hw, first]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      simp only [F, erase_right_comm (a := v) (b := w)]
    rw [swap_erase] at h1
    rw [first]
    have hn : 0 < (X.card : ℚ) := by exact_mod_cast hc
    apply (mul_left_cancel₀ (ne_of_gt hn))
    linarith


theorem avg_mono (X : Finset V) {f g : Finset V → ℚ} (h : ∀ S ⊆ X, f S ≤ g S) :
    avg X f ≤ avg X g := by
  induction X using Finset.strongInductionOn generalizing f g with
  | _ X ih =>
    apply (mul_le_mul_iff_right₀ (show (0:ℚ) < X.card+1 by positivity)).mp
    rw [first, first]; refine add_le_add (h ∅ (empty_subset _)) (sum_le_sum fun v hv => ?_)
    apply ih (X.erase v) (erase_ssubset hv)
    exact fun S hS => h _ (insert_subset hv (hS.trans (erase_subset ..)))

@[simp] theorem avg_const (X : Finset V) (a : ℚ) : avg X (fun _ => a) = a := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    apply mul_left_cancel₀ (show ((X.card : ℚ)+1) ≠ 0 by positivity)
    rw [first, sum_congr rfl (fun v hv => ih (X.erase v) (erase_ssubset hv))]
    simp; ring

theorem avg_add (X : Finset V) (f g : Finset V → ℚ) :
    avg X (fun S => f S + g S) = avg X f + avg X g := by
  induction X using Finset.strongInductionOn generalizing f g with
  | _ X ih =>
    apply mul_left_cancel₀ (show ((X.card : ℚ)+1) ≠ 0 by positivity)
    rw [mul_add, first, first, first]
    rw [sum_congr rfl (fun v hv => ih (X.erase v) (erase_ssubset hv)
          (fun S => f (insert v S)) (fun S => g (insert v S))), sum_add_distrib]; ring

noncomputable def miss (P : Finset V → Prop) (S : Finset V) : ℚ :=
  open Classical in if P S then 0 else 1

noncomputable def tau (X : Finset V) (P : Finset V → Prop) : ℚ := avg X (miss P)

theorem firstTau (X : Finset V) (P : Finset V → Prop) :
    (X.card + 1 : ℚ) * tau X P =
    miss P ∅ + ∑ v ∈ X, tau (X.erase v) (fun S => P (insert v S)) := first X _

theorem lastTau (X : Finset V) (P : Finset V → Prop) :
    (X.card + 1 : ℚ) * tau X P = miss P X + ∑ v ∈ X, tau (X.erase v) P := last X _

theorem tau_mono (X : Finset V) {P Q : Finset V → Prop} (h : ∀ S ⊆ X, P S → Q S) :
    tau X Q ≤ tau X P := by
  apply avg_mono; intro S hs; simp only [miss]; split_ifs with hq hp hp <;> simp_all

theorem tau_nonneg (X : Finset V) (P : Finset V → Prop) : 0 ≤ tau X P := by
  rw [← avg_const X 0]; apply avg_mono; intro S _; simp [miss]; split <;> norm_num

theorem tau_le_one (X : Finset V) (P : Finset V → Prop) : tau X P ≤ 1 := by
  rw [← avg_const X 1]; apply avg_mono; intro S _; simp [miss]; split <;> norm_num

theorem tau_false (X : Finset V) {P : Finset V → Prop} (h : ∀ S ⊆ X, ¬P S) :
    tau X P = 1 := by
  apply le_antisymm (tau_le_one X _); rw [← avg_const X 1]
  exact avg_mono X fun S hs => by simp [miss, h _ hs]

theorem tau_true (X : Finset V) {P : Finset V → Prop} (h : ∀ S ⊆ X, P S) :
    tau X P = 0 := by
  apply le_antisymm _ (tau_nonneg _ _); rw [← avg_const X 0]
  exact avg_mono X fun S hs => by simp [miss, h _ hs]

theorem pivot (X : Finset V) (P : Finset V → Prop) :
    (∑ v ∈ X, (tau (X.erase v) P - tau (X.erase v) (fun S => P (insert v S)))) ≤ 1 := by
  rw [sum_sub_distrib]
  have he := (firstTau X P).symm.trans (lastTau X P)
  dsimp [miss] at he; split_ifs at he <;> linarith

/-- Subadditivity for disjoint witnessing sets. -/
theorem tau_glue (X : Finset V) {P Q R : Finset V → Prop}
    (h : ∀ A ⊆ X, ∀ B ⊆ X, Disjoint A B → P A → Q B → R (A∪B)) :
    tau X R ≤ tau X P + tau X Q := by
  classical
  induction X using Finset.strongInductionOn generalizing P Q R with
  | _ X ih =>
    by_cases h0 : P ∅
    · have hs : tau X R ≤ tau X Q := tau_mono X fun S hS hQ => by
        simpa using h ∅ (empty_subset _) S hS (by simp) h0 hQ
      linarith [tau_nonneg X P]
    have h1 : ∀ v ∈ X, tau (X.erase v) (fun S => R (insert v S)) ≤
        tau (X.erase v) (fun S => P (insert v S)) + tau (X.erase v) Q := by
      intro v hv
      apply ih _ (erase_ssubset hv)
      intro A hA B hB hd hp hq
      have hvB : v ∉ B := fun hm => notMem_erase v X (hB hm)
      simpa only [insert_union] using h (insert v A) (insert_subset hv (hA.trans (erase_subset ..)))
        B (hB.trans (erase_subset ..)) (disjoint_insert_left.mpr ⟨hvB,hd⟩) hp hq
    apply (mul_le_mul_iff_right₀ (show (0:ℚ) < X.card+1 by positivity)).mp
    rw [mul_add, firstTau X R, firstTau X P, lastTau X Q]
    have hsum := sum_le_sum h1
    rw [sum_add_distrib] at hsum
    simp only [miss, if_neg h0]; split_ifs <;> linarith

end Erdos548.Kernel13
