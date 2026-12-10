import Submission.Local
import Submission.Near12

/-! # Sparse sub-correlations on neighboring epochs

A small filtered full-period average yields a correspondingly small weighted
mean on all parts of the interval.  The filter can be any predicate on the
ordered slope labels (e.g. all colliding label pairs for a fixed target).
The Bernoulli parameter may be truncated from above; no unclipping is needed.
-/
namespace Erdos66.PeriodicTransfer
open Finset

/-- A nonnegative sparse periodic contribution, tested against coarse-cell
weights. The mean bound multiplies *both* the main term and end correction. -/
lemma block_coarse_arch_upper {f A : ℕ → ℝ} {P U P₁ P₂ : ℕ} {κ : ℝ}
    (hP : 0 < P) (hper : Function.Periodic f P) (hf : ∀ j, 0 ≤ f j)
    (hmean : block f 0 P / (P:ℝ) ≤ κ)
    (hA : Antitone A) (hAn : ∀ j, 0 ≤ A j) (hAb : ∀ j, A j ≤ 1/Real.sqrt (j+1:ℝ))
    (hlocal : ∀ {i j : ℕ} {C : ℝ}, 0 < i → i ≤ j → 1 ≤ C → (j:ℝ) ≤ C*i →
       profile A j ≤ C*profile A i ∧ profile A i ≤ C*profile A j)
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hU₁ : P₁ ≤ U) (hU₂ : P₂ ≤ U)
    {a ℓ n cut : ℕ} (hend : a+ℓ ≤ n+1) (hleft : cut ≤ a) (hright : cut+(a+ℓ) ≤ n+1)
    (hslack : 2*U ≤ cut) :
    let v := fun i ↦ profile A i * profile A (n-i)
    let z := fun i ↦ profile A (cellStart P₁ i) * profile A (cellStart P₂ (n-i))
    block (fun i ↦ z i*f i) a ℓ ≤ (1+2*(U:ℝ)/cut)^2 * κ *
       (block v a ℓ + 3*(P:ℝ)/(cut+1:ℝ)*Real.log (n+1:ℝ)) := by
  intro v z
  let C : ℝ := 1+2*(U:ℝ)/cut
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hp (i : ℕ) : 0 ≤ profile A i := mul_nonneg (hAn _) (Real.sqrt_nonneg _)
  have hv (i : ℕ) : 0 ≤ v i := mul_nonneg (hp i) (hp _)
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hP
  have hk := (div_nonneg (block_nonneg hf ..) hP'.le).trans hmean
  have hlog : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
  cases ℓ with
  | zero => simp; positivity
  | succ m =>
    have hB : block (fun i ↦ z i*f i) a (m+1) ≤ C^2 * block (fun i ↦ v i*f i) a (m+1) := by
      simp only [block,mul_sum]; apply sum_le_sum; intro j hj
      have hj' := mem_range.mp hj
      let i := a+j
      have hi : cut ≤ i := by dsimp [i]; omega
      have hi' : cut ≤ n-i := by dsimp [i]; omega
      have ha := (coarseWeight_ratio hlocal hP₁ hU₁ hslack hi).2
      have hb := (coarseWeight_ratio hlocal hP₂ hU₂ hslack hi').2
      have hprod := mul_le_mul ha hb (hp _) (mul_nonneg hc (hp _))
      change z i * f i ≤ C^2 * (v i * f i)
      calc _ ≤ ((C*profile A i)*(C*profile A (n-i)))*f i := mul_le_mul_of_nonneg_right hprod (hf _)
           _ = _ := by dsimp [v]; ring
    have hcut : (cut+1:ℝ) ≤ Real.sqrt (a+1:ℝ)*Real.sqrt ((n-(a+m):ℕ)+1:ℝ) := by
      calc _ = Real.sqrt (cut+1:ℝ)*Real.sqrt (cut+1:ℝ) := (Real.mul_self_sqrt (by positivity)).symm
           _ ≤ _ := by
             apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
             · apply Real.sqrt_le_sqrt; exact_mod_cast (Nat.add_le_add_right hleft 1)
             · apply Real.sqrt_le_sqrt; exact_mod_cast (show cut+1 ≤ n-(a+m)+1 by omega)
    have hbd := mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ hP').mp hmean) (by norm_num : (0:ℝ) ≤ 3))
      (div_le_div_of_nonneg_left hlog (by positivity) hcut) (by positivity) (by positivity)
    have h := (abs_le.mp (block_arch_error hP hper hf hA hAn hAb a m n (by omega))).2
    have hm := mul_le_mul_of_nonneg_right hmean (block_nonneg hv a (m+1))
    have hsum : block (fun i ↦ v i * f i) a (m+1) ≤ κ*(block v a (m+1)+3*(P:ℝ)/(cut+1:ℝ)*Real.log (n+1:ℝ)) := by
      change block (fun i ↦ v i * f i) a (m+1) - _ ≤ _ at h
      calc _ ≤ _ := (sub_le_iff_le_add.mp h)
           _ ≤ _ := add_le_add hbd hm
           _ = _ := by ring
    exact hB.trans ((mul_le_mul_of_nonneg_left hsum (sq_nonneg C)).trans_eq (mul_assoc ..).symm)

end Erdos66.PeriodicTransfer

namespace Erdos66.Roll.Near12
open Finset Erdos66.PeriodicTransfer
variable (M : Model)

/-- Raw convolution with an additional filter on the slope labels. Notably,
the carry variants entering `bad` depend on the original target, not on the
auxiliary shifted targets used in intermediate (unbuffered) count arguments. -/
def mask (t s : ℕ) (B : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  M.raw t a ∧ M.raw s b ∧ B (M.label t a) (M.label s b)

open scoped Classical in
noncomputable def cycle (P n t s : ℕ) (B : ℕ → ℕ → Prop) : ℕ :=
  ((range P).filter (fun x ↦ mask M t s B x (comp P n x))).card

open scoped Classical in
noncomputable def maskTable (P n t s : ℕ) (B : ℕ → ℕ → Prop) (x : ℕ) : ℝ :=
  if mask M t s B (x%P) (comp P n x) then (M.den t:ℝ)*M.den s else 0

lemma maskTable_periodic (P n t s : ℕ) (B : ℕ → ℕ → Prop) :
    Function.Periodic (maskTable M P n t s B) P := by
  intro x; unfold maskTable comp; rw [Nat.add_mod_right x P]

lemma maskTable_nonneg (P n t s : ℕ) (B : ℕ → ℕ → Prop) (x : ℕ) :
    0 ≤ maskTable M P n t s B x := by unfold maskTable; split_ifs <;> positivity

open scoped Classical in
lemma maskTable_eq {P n t s : ℕ} (hP : 0 < P) (ht : M.U t ∣ P) (hs : M.U s ∣ P)
    (hkt : M.k t ∣ P) (hks : M.k s ∣ P) (B : ℕ → ℕ → Prop) {x : ℕ} (hx : x ≤ n) :
    maskTable M P n t s B x = if mask M t s B x (n-x) then (M.den t:ℝ)*M.den s else 0 := by
  have h : mask M t s B (x%P) (comp P n x) ↔ mask M t s B x (n-x) := by
    simp only [mask,Model.label,comp_of_le hP hx,raw_mod_iff M ht hkt,raw_mod_iff M hs hks,
      Nat.mod_mod_of_dvd _ hkt,Nat.mod_mod_of_dvd _ hks]
  by_cases hx' : mask M t s B x (n-x)
  · simp only [maskTable,if_pos (h.mpr hx'),if_pos hx']
  · simp only [maskTable,if_neg (mt h.mp hx'),if_neg hx']

lemma maskTable_sum (P n t s : ℕ) (B : ℕ → ℕ → Prop) :
    Erdos66.PeriodicTransfer.block (maskTable M P n t s B) 0 P =
      (cycle M P n t s B:ℝ)*M.den t*M.den s := by
  classical
  simp only [Erdos66.PeriodicTransfer.block, maskTable, Nat.zero_add]
  rw [show ∑ x∈range P, (if mask M t s B (x%P) (comp P n x) then (M.den t:ℝ)*M.den s else 0) =
           ∑ x∈range P, (if mask M t s B x (comp P n x) then (M.den t:ℝ)*M.den s else 0) by
              apply sum_congr rfl; intro i hi; rw [Nat.mod_eq_of_lt (mem_range.mp hi)]]
  rw [← sum_filter]; simp [cycle,mul_assoc]

@[simp] lemma cycle_true (P n t s : ℕ) : cycle M P n t s (fun _ _ ↦ True) = rawCycle M P n t s := by
  classical
  unfold cycle rawCycle mask
  simp only [and_true]

lemma zval_sub_eq {P : ℕ} [NeZero P] (n : ℕ) (x : ZMod P) : ((n:ZMod P)-x).val = comp P n x.val := by
  have h : x.val ≤ n%P+P := by have := x.val_lt; omega
  simp only [comp,Nat.mod_eq_of_lt x.val_lt,← ZMod.val_natCast P (n%P+P-x.val)]
  rw [Nat.cast_sub h, Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod, ZMod.natCast_zmod_val, add_zero]

open scoped Classical in
lemma zmod_sum_eq_cycle {R : Type*} [AddCommMonoidWithOne R] {P : ℕ} [NeZero P] (n t s : ℕ) (B : ℕ → ℕ → Prop) :
    ∑ x : ZMod P, (if mask M t s B x.val (((n:ZMod P)-x).val) then (1:R) else 0) = (cycle M P n t s B:R) := by
  classical
  rw [← sum_range_zmod (fun x : ZMod P ↦ if mask M t s B x.val (((n:ZMod P)-x).val) then (1:R) else 0)]
  change (∑ i ∈ range P, if mask M t s B (i:ZMod P).val (((n:ZMod P)-(i:ZMod P)).val) then (1:R) else 0) = _
  rw [← show (∑ x∈range P, (if mask M t s B x (comp P n x) then (1:R) else 0)) = (cycle M P n t s B:R) by simp [cycle]]
  apply sum_congr rfl; intro x hx
  simp only [zval_sub_eq, ZMod.val_natCast_of_lt (mem_range.mp hx)]

/-- Label-only collision filter on an original target. -/
def badLabel (n t s i j : ℕ) : Prop := ∃ c ∈ M.wall t ∩ M.wall s, ∃ d e : Fin 2,
  M.collision c i j (complement (M.p c) (M.x c n) d) (complement (M.p c) (M.y c n) e)

@[simp] lemma badLabel_labels (n t s a b : ℕ) : badLabel M n t s (M.label t a) (M.label s b) ↔ M.bad n t s a b := Iff.rfl

/-- The input `E` may exclude loops or use an orientation; all that matters for
the upper bound is that its members are raw pairs with the permitted labels. -/
lemma sum_rate_le_mask (rate : Key → ℝ) (hRate : ∀ i, 0 ≤ rate i) {A : ℕ → ℝ} {P n t s : ℕ}
    (hP : 0 < P) (ht : M.U t ∣ P) (hs : M.U s ∣ P) (hkt : M.k t ∣ P) (hks : M.k s ∣ P)
    (hAn : ∀ j, 0 ≤ A j)
    (hqt : ∀ x, rate (M.key t x) ≤ M.den t * profile A (cellStart (M.U t) x))
    (hqs : ∀ x, rate (M.key s x) ≤ M.den s * profile A (cellStart (M.U s) x))
    (B : ℕ → ℕ → Prop) (E : Finset (ℕ × ℕ)) (hE : E ⊆ M.pairs n t s (fun _ _ ↦ True))
    (hEB : ∀ e ∈ E, B (M.label t e.1) (M.label s e.2)) :
    ∑ e ∈ E, rate (M.key t e.1) * rate (M.key s e.2) ≤
       ∑ x ∈ bin M n t s, (profile A (cellStart (M.U t) x) * profile A (cellStart (M.U s) (n-x))) * maskTable M P n t s B x := by
  classical
  let z (t x : ℕ) := (M.den t:ℝ)*profile A (cellStart (M.U t) x)
  have hz t x : 0 ≤ z t x := mul_nonneg (by positivity) (mul_nonneg (hAn _) (Real.sqrt_nonneg _))
  let F x y := if B (M.label t x) (M.label s y) then z t x * z s y else 0
  have hF x y : 0 ≤ F x y := by
    dsimp [F]; split_ifs
    · exact mul_nonneg (hz _ _) (hz _ _)
    · exact le_rfl
  calc _ ≤ ∑ e ∈ E, F e.1 e.2 := by
            apply sum_le_sum; intro e he; dsimp [F]; rw [if_pos (hEB e he)]
            exact mul_le_mul (hqt _) (hqs _) (hRate _) (hz _ _)
       _ ≤ ∑ e ∈ M.pairs n t s (fun _ _ ↦ True), F e.1 e.2 := sum_le_sum_of_subset_of_nonneg hE (fun e _ _ ↦ hF e.1 e.2)
       _ = _ := by
            rw [pairs_sum_eq_bin M n t s F]; apply sum_congr rfl; intro x hx
            rw [maskTable_eq M hP ht hs hkt hks B ((mem_bin M).mp hx).1]
            by_cases h₁ : M.raw t x <;> by_cases h₂ : M.raw s (n-x) <;>
              by_cases h₃ : B (M.label t x) (M.label s (n-x)) <;>
              simp [F, mask, h₁,h₂,h₃,z] <;> ring

/-- Transfer a small normalized full-period filtered raw mass to the concrete
weighted mass of any subset of the matching archimedean chart-pair set. -/
theorem filteredMean_le (rate : Key → ℝ) (hRate : ∀ i, 0 ≤ rate i) {A : ℕ → ℝ} {n t s cut : ℕ} {κ : ℝ}
    (hkt : M.k t ∣ M.U t) (hks : M.k s ∣ M.U s)
    (hA : Antitone A) (hAn : ∀ j, 0 ≤ A j) (hAb : ∀ j, A j ≤ 1/Real.sqrt (j+1:ℝ))
    (hlocal : ∀ {i j : ℕ} {C : ℝ}, 0 < i → i ≤ j → 1 ≤ C → (j:ℝ) ≤ C*i →
       profile A j ≤ C*profile A i ∧ profile A i ≤ C*profile A j)
    (hcut_t : cut ≤ M.N t) (hcut_s : cut ≤ M.N s) (hslack : 2 * M.U (max t s) ≤ cut)
    (hqt : ∀ x, rate (M.key t x) ≤ M.den t * profile A (cellStart (M.U t) x))
    (hqs : ∀ x, rate (M.key s x) ≤ M.den s * profile A (cellStart (M.U s) x))
    (B : ℕ → ℕ → Prop) (E : Finset (ℕ × ℕ)) (hE : E ⊆ M.pairs n t s (fun _ _ ↦ True))
    (hEB : ∀ e ∈ E, B (M.label t e.1) (M.label s e.2))
    (hbound : (cycle M (M.U (max t s)) n t s B:ℝ)*M.den t*M.den s / M.U (max t s) ≤ κ) :
    let P : ℝ := M.U (max t s)
    let W := ∑ x ∈ bin M n t s, profile A x*profile A (n-x)
    ∑ e ∈ E, rate (M.key t e.1)*rate (M.key s e.2) ≤ (1+2*P/cut)^2 * κ * (W+3*P/(cut+1:ℝ)*Real.log (n+1:ℝ)) := by
  intro P W
  let Q := M.U (max t s)
  have hP := prefix_pos M (max t s)
  have ht : M.U t ∣ Q := U_step_dvd M (le_max_left t s)
  have hs : M.U s ∣ Q := U_step_dvd M (le_max_right t s)
  have hF : Erdos66.PeriodicTransfer.block (maskTable M Q n t s B) 0 Q / (Q:ℝ) ≤ κ := by
    rw [maskTable_sum]; exact hbound
  apply (sum_rate_le_mask M rate hRate hP ht hs (dvd_trans hkt ht) (dvd_trans hks hs) hAn hqt hqs B E hE hEB).trans
  let a := lo M n t s
  let b := hi M n t s
  by_cases h : b ≤ a
  · have he : bin M n t s = ∅ := Ico_eq_empty_of_le h
    have hk := (show 0 ≤ (cycle M (M.U (max t s)) n t s B:ℝ) * M.den t * M.den s / M.U (max t s) by positivity).trans hbound
    have hlog : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
    simp only [W,he,sum_empty,zero_add]; positivity
  · have hab : a < b := Nat.lt_of_not_ge h
    have hinit : a ∈ bin M n t s := mem_Ico.mpr ⟨le_rfl,hab⟩
    have hlast : b-1 ∈ bin M n t s := mem_Ico.mpr ⟨by change a ≤ b-1; omega, by change b-1 < b; omega⟩
    have hleft := hcut_t.trans ((mem_bin M).mp hinit).2.1
    have hright := hcut_s.trans ((mem_bin M).mp hlast).2.2.2.1
    have hbn : b-1 ≤ n := ((mem_bin M).mp hlast).1
    have hlen : a + (b-a) = b := by omega
    have z := block_coarse_arch_upper hP (maskTable_periodic M Q n t s B) (maskTable_nonneg M Q n t s B) hF hA hAn hAb hlocal
      (prefix_pos M t) (prefix_pos M s) (Nat.le_of_dvd hP ht) (Nat.le_of_dvd hP hs)
      (by omega : a+(b-a) ≤ n+1) (by omega : cut ≤ a) (by omega : cut+(a+(b-a)) ≤ n+1) hslack
    simpa only [block_eq_Ico, hlen, W, bin, a, b, Q, P] using z

end Erdos66.Roll.Near12
