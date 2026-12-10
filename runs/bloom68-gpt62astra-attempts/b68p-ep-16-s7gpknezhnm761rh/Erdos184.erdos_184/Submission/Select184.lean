import FormalConjecturesUtil

/-!
# Finite independent transversals of small resource load

`EG184.independentTransversal` chooses a positive-weight option at each request,
without reusing resources. The proof uses only finite sums and products.
`EG184.Select184.asymmetricLLL` is the asymmetric local lemma formulated in
terms of the masses of intersections of complements of bad events.
-/

namespace EG184
namespace Select184

open Finset

section LocalLemma

variable {E : Type*} [DecidableEq E]

/-- Multiply the one-event lower bounds along a chain from `a` to `a ∪ b`. -/
private lemma chainBound (P : Finset E → ℝ) (y : E → ℝ) (hy : ∀ e, 0 ≤ y e)
    (s : Finset E) (step : ∀ t ⊂ s, ∀ e ∉ t, y e * P t ≤ P (insert e t))
    (a b : Finset E) (hd : Disjoint a b) (hs : a ∪ b ⊆ s) :
    (∏ e ∈ b, y e) * P a ≤ P (a ∪ b) := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert e b he ih =>
    obtain ⟨hea, hd'⟩ := disjoint_insert_right.mp hd
    rw [union_insert] at hs ⊢
    have hn : e ∉ a ∪ b := by simp [hea, he]
    have hsub := (insert_subset_iff.mp hs).2
    have hlt : a ∪ b ⊂ s := (ssubset_insert hn).trans_le hs
    rw [prod_insert he, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hd' hsub) (hy e)).trans (step _ hlt e hn)

/-- **Finite asymmetric Lovász local lemma**, in avoidance-mass form.
`P s` denotes the probability of avoiding the events in `s`. To lose mass on
inserting `e`, event `e` must occur while all events in `s \ N e` are avoided.
Thus independence from the non-neighbors gives the `loss` hypothesis. -/
theorem asymmetricLLL [Fintype E] (N : E → Finset E) (P : Finset E → ℝ) (p x : E → ℝ)
    (empty_pos : 0 < P ∅) (nonneg : ∀ s, 0 ≤ P s)
    (loss : ∀ s e, e ∉ s → P s - P (insert e s) ≤ p e * P (s \ N e))
    (hx₀ : ∀ e, 0 ≤ x e) (hx₁ : ∀ e, x e < 1)
    (criterion : ∀ e, p e ≤ x e * ∏ f ∈ N e, (1 - x f)) : 0 < P univ := by
  have step (s : Finset E) : ∀ e ∉ s, (1 - x e) * P s ≤ P (insert e s) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro e he
      have h₁ : (∏ f ∈ s ∩ N e, (1 - x f)) * P (s \ N e) ≤ P s := by
        have hdis : Disjoint (s \ N e) (s ∩ N e) :=
          Finset.disjoint_left.mpr fun f h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
        simpa only [sdiff_union_inter] using chainBound P (fun f => 1 - x f)
          (fun f => sub_nonneg.mpr (hx₁ f).le) s ih (s \ N e) (s ∩ N e) hdis
          (by rw [sdiff_union_inter])
      have h₂ : (∏ f ∈ N e, (1 - x f)) ≤ ∏ f ∈ s ∩ N e, (1 - x f) :=
        prod_le_prod_of_subset_of_le_one (inter_subset_right ..)
          (fun f _ => sub_nonneg.mpr (hx₁ f).le) (fun f _ _ => sub_le_self 1 (hx₀ f))
      have h₃ : p e * P (s \ N e) ≤ x e * P s := calc
        _ ≤ (x e * ∏ f ∈ s ∩ N e, (1 - x f)) * P (s \ N e) :=
          mul_le_mul_of_nonneg_right ((criterion e).trans
            (mul_le_mul_of_nonneg_left h₂ (hx₀ e))) (nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (hx₀ e)
      linarith [loss s e he]
  suffices h : ∀ s, 0 < P s from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact empty_pos
  | insert e s he ih => exact (mul_pos (sub_pos.mpr (hx₁ e)) ih).trans_le (step s e he)

end LocalLemma

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → Type*} [∀ i, Fintype (C i)]

/-- Expectation under the finite product of the request weights. -/
private noncomputable def avg (w : ∀ i, C i → ℝ) (F : (∀ i, C i) → ℝ) : ℝ :=
  ∑ f, (∏ i, w i (f i)) * F f

private lemma avg_mono (w : ∀ i, C i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    {F G : (∀ i, C i) → ℝ} (h : ∀ f, F f ≤ G f) : avg w F ≤ avg w G :=
  sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (h f) (prod_nonneg fun i _ => hw i _)

private lemma avg_const_mul (w : ∀ i, C i → ℝ) (c : ℝ) (F : (∀ i, C i) → ℝ) :
    avg w (fun f => c * F f) = c * avg w F := by
  simp only [avg, mul_sum]; apply sum_congr rfl; intros; ring

/-- Split the expectation by summing in coordinate `i` first. -/
private lemma avg_split (w : ∀ i, C i → ℝ) (i : ι) (F : (∀ j, C j) → ℝ) :
    avg w F = ∑ t : (j : {j // j ≠ i}) → C j,
      (∏ j, w _ (t j)) * ∑ a, w i a * F ((Equiv.piSplitAt i C).symm (a, t)) := by
  let e := Equiv.piSplitAt i C
  calc
    _ = ∑ z : C i × ((j : {j // j ≠ i}) → C j),
        w i z.1 * (∏ j, w _ (z.2 j)) * F (e.symm z) := by
      apply Fintype.sum_equiv e
      intro f
      rw [Equiv.symm_apply_apply, Fintype.prod_eq_mul_prod_subtype_ne (fun j => w j (f j)) i]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type_right]; apply sum_congr rfl
      intro t _; rw [mul_sum]; apply sum_congr rfl; intro a _; dsimp [e]; ring

/-- Resampling one coordinate from its own distribution preserves expectation. -/
private lemma avg_resample (w : ∀ i, C i → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i : ι) (F : (∀ j, C j) → ℝ) :
    avg w F = avg w (fun f => ∑ a, w i a * F (Function.update f i a)) := by
  rw [avg_split w i F, avg_split w i (fun f => ∑ a, w i a * F (Function.update f i a))]
  apply sum_congr rfl; intro t _
  have hup (a b : C i) : Function.update ((Equiv.piSplitAt i C).symm (a, t)) i b =
      (Equiv.piSplitAt i C).symm (b, t) := by
    funext j; by_cases h : j = i
    · subst j; simp [Equiv.piSplitAt_symm_apply]
    · simp [Equiv.piSplitAt_symm_apply, h]
  simp_rw [hup]; rw [← sum_mul, hw, one_mul]

end Product

section PairEvents

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {C : ι → Type*} [∀ i, Fintype (C i)]

/-- Two independently drawn options collide with this indicator. -/
private noncomputable def hit (A B : Finset α) : ℝ := if Disjoint A B then 0 else 1

private lemma hit_nonneg (A B : Finset α) : 0 ≤ hit A B := by unfold hit; split <;> norm_num

private noncomputable def pairProb (w : ∀ i, C i → ℝ) (U : ∀ i, C i → Finset α) (i j : ι) : ℝ :=
  ∑ a, w i a * ∑ b, w j b * hit (U i a) (U j b)

omit [Fintype ι] [DecidableEq ι] in
private lemma pairProb_nonneg (w : ∀ i, C i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (U : ∀ i, C i → Finset α) (i j : ι) : 0 ≤ pairProb w U i j :=
  sum_nonneg fun a _ => mul_nonneg (hw i a) <| sum_nonneg fun b _ =>
    mul_nonneg (hw j b) (hit_nonneg _ _)

private noncomputable def neighbors (e : ι × ι) : Finset (ι × ι) :=
  univ.filter fun q => q.1 = e.1 ∨ q.1 = e.2 ∨ q.2 = e.1 ∨ q.2 = e.2

/-- Both orientations of a pair are allowed; diagonal bad events are empty. -/
private def Safe (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) (f : ∀ i, C i) : Prop :=
  ∀ q ∈ s, q.1 ≠ q.2 → Disjoint (U q.1 (f q.1)) (U q.2 (f q.2))

omit [Fintype ι] [∀ i, Fintype (C i)] [DecidableEq α] in
private lemma safe_insert (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) (i j : ι) (f : ∀ i, C i) :
    Safe U (insert (i,j) s) f ↔ (i ≠ j → Disjoint (U i (f i)) (U j (f j))) ∧ Safe U s f := by
  simp [Safe]

open Classical in
private noncomputable def good (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) (f : ∀ i, C i) : ℝ :=
  if Safe U s f then 1 else 0

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] [∀ i, Fintype (C i)] in
private lemma good_nonneg (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) (f : ∀ i, C i) :
    0 ≤ good U s f := by unfold good; split <;> norm_num

omit [DecidableEq α] in
private lemma mass_nonneg (w : ∀ i, C i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) : 0 ≤ avg w (good U s) :=
  sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => hw i (f i)) (good_nonneg ..)

omit [∀ i, Fintype (C i)] [DecidableEq α] in
/-- Avoidance of all non-neighbors is invariant under changing the two endpoints. -/
private lemma good_update (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) (i j : ι)
    (f : ∀ i, C i) (a : C i) (b : C j) :
    good U (s \ neighbors (i,j)) (Function.update (Function.update f i a) j b) =
      good U (s \ neighbors (i,j)) f := by
  classical
  suffices h : Safe U (s \ neighbors (i,j)) (Function.update (Function.update f i a) j b) ↔
      Safe U (s \ neighbors (i,j)) f by simp only [good, h]
  unfold Safe; apply forall_congr'; intro q; apply forall_congr'; intro hq
  have hn := (mem_sdiff.mp hq).2
  simp only [neighbors, mem_filter, mem_univ, true_and, not_or] at hn
  simp only [Function.update_of_ne hn.1, Function.update_of_ne hn.2.1,
    Function.update_of_ne hn.2.2.1, Function.update_of_ne hn.2.2.2]

/-- The probability lost on inserting `(i,j)` is at most its independent
collision probability times the probability of avoiding its non-neighbors. -/
private lemma pair_loss (w : ∀ i, C i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (h1 : ∀ i, ∑ a, w i a = 1) (U : ∀ i, C i → Finset α) (s : Finset (ι × ι)) (i j : ι) :
    avg w (good U s) - avg w (good U (insert (i,j) s)) ≤
      pairProb w U i j * avg w (good U (s \ neighbors (i,j))) := by
  classical
  by_cases hij : i = j
  · subst j
    have heq : good U (insert (i,i) s) = good U s := by funext f; simp [good, safe_insert]
    rw [heq, sub_self]; exact mul_nonneg (pairProb_nonneg w hw U i i) (mass_nonneg w hw U _)
  let t := s \ neighbors (i,j)
  let G := fun f : (∀ k, C k) => hit (U i (f i)) (U j (f j)) * good U t f
  calc
    _ = avg w (fun f => good U s f - good U (insert (i,j) s) f) := by
      simp only [avg, mul_sub, sum_sub_distrib]
    _ ≤ avg w G := by
      apply avg_mono w hw; intro f
      by_cases hs : Safe U s f
      · have ht : Safe U t f := fun q hq => hs q (mem_sdiff.mp hq).1
        by_cases hd : Disjoint (U i (f i)) (U j (f j)) <;>
          simp [G, good, hit, safe_insert, hs, ht, hd, hij]
      · simp only [good, safe_insert, hs, and_false, if_false, sub_self]
        exact mul_nonneg (hit_nonneg ..) (good_nonneg ..)
    _ = avg w (fun f => ∑ a, w i a * ∑ b, w j b * G (Function.update (Function.update f i a) j b)) :=
      (avg_resample w h1 j G).trans (avg_resample w h1 i _)
    _ = avg w (fun f => pairProb w U i j * good U t f) := by
      congr 1; funext f
      simp only [G, t, Function.update_of_ne hij, Function.update_self, good_update, pairProb,
        sum_mul, mul_assoc]
    _ = _ := avg_const_mul ..

end PairEvents
section Load

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {C : ι → Type*} [∀ i, Fintype (C i)]

/-- Charge a conflicting option to at least one shared resource. -/
private lemma charge_hit (A B : Finset α) (v : ℝ) (hv : 0 ≤ v) :
    v * hit A B ≤ ∑ r ∈ A, if r ∈ B then v else 0 := by
  by_cases hd : Disjoint A B
  · rw [hit, if_pos hd, mul_zero]; exact sum_nonneg fun _ _ => ite_nonneg hv le_rfl
  · obtain ⟨r, hr, hr'⟩ := Finset.not_disjoint_iff.mp hd
    simpa only [hit, if_neg hd, mul_one, if_pos hr'] using
      (single_le_sum (f := fun r => if r ∈ B then v else 0) (fun _ _ => ite_nonneg hv le_rfl) hr)

omit [DecidableEq ι] in
private lemma row_bound (w : ∀ i, C i → ℝ) (U : ∀ i, C i → Finset α)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (hcard : ∀ i a, (U i a).card ≤ 4)
    (hload : ∀ r, (∑ j, ∑ b : C j with r ∈ U j b, w j b) ≤ 1 / 100) (i : ι) :
    (∑ j, pairProb w U i j) ≤ 4 / 100 := by
  have charge (a : C i) : (∑ j, ∑ b, w j b * hit (U i a) (U j b)) ≤ 4 / 100 := calc
    _ ≤ ∑ j, ∑ b : C j, ∑ r ∈ U i a, if r ∈ U j b then w j b else 0 :=
      sum_le_sum fun j _ => sum_le_sum fun b _ => charge_hit _ _ _ (hw j b)
    _ = ∑ j, ∑ r ∈ U i a, ∑ b : C j, if r ∈ U j b then w j b else 0 :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ U i a, ∑ j, ∑ b : C j with r ∈ U j b, w j b := by
      rw [sum_comm]; simp only [sum_filter]
    _ ≤ ∑ _r ∈ U i a, (1 / 100 : ℝ) := sum_le_sum fun r _ => hload r
    _ ≤ _ := by
      have h : ((U i a).card : ℝ) ≤ 4 := by exact_mod_cast hcard i a
      simp only [sum_const, nsmul_eq_mul]; linarith
  calc
    _ = ∑ a, w i a * ∑ j, ∑ b, w j b * hit (U i a) (U j b) := by
      unfold pairProb; rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ a, w i a * (4 / 100) := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (charge a) (hw i a)
    _ = _ := by rw [← sum_mul, h1, one_mul]

omit [Fintype ι] [DecidableEq ι] in
private lemma pairProb_comm (w : ∀ i, C i → ℝ) (U : ∀ i, C i → Finset α) (i j : ι) :
    pairProb w U i j = pairProb w U j i := by
  simp only [pairProb, mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro b _; apply sum_congr rfl; intro a _
  rw [show hit (U i a) (U j b) = hit (U j b) (U i a) by simp only [hit, disjoint_comm (a := U i a) (b := U j b)]]
  ring

/-- A neighborhood lies in two rows and two columns of the matrix of ordered pairs. -/
private lemma neighbor_bound (p : ι → ι → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, (∑ j, p i j) ≤ 4 / 100) (hcol : ∀ i, (∑ j, p j i) ≤ 4 / 100) (e : ι × ι) :
    (∑ q ∈ neighbors e, p q.1 q.2) ≤ 16 / 100 := by
  let R := fun i (q : ι × ι) => if q.1 = i then p q.1 q.2 else 0
  let K := fun i (q : ι × ι) => if q.2 = i then p q.1 q.2 else 0
  have row (i : ι) : ∑ q, R i q = ∑ j, p i j := by
    rw [Fintype.sum_prod_type]; simp [R, sum_ite_irrel]
  have col (i : ι) : ∑ q, K i q = ∑ j, p j i := by
    rw [Fintype.sum_prod_type_right]; simp [K, sum_ite_irrel]
  have unionBound (A B C D : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D] (v : ℝ) (hv : 0 ≤ v) :
      (if A ∨ B ∨ C ∨ D then v else 0) ≤ (if A then v else 0) + (if B then v else 0) +
        (if C then v else 0) + (if D then v else 0) := by
    by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;>
      simp [a,b,c,d] <;> linarith
  calc
    _ ≤ ∑ q, (R e.1 q + R e.2 q + K e.1 q + K e.2 q) := by
      rw [neighbors, sum_filter]; exact sum_le_sum fun q _ => unionBound _ _ _ _ _ (hp q.1 q.2)
    _ ≤ _ := by
      simp only [sum_add_distrib, row, col]; linarith [hrow e.1, hrow e.2, hcol e.1, hcol e.2]

private lemma one_sub_sum_le_product {E : Type*} (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hx' : ∀ e, x e ≤ 1) (s : Finset E) : 1 - ∑ e ∈ s, x e ≤ ∏ e ∈ s, (1 - x e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert e s he ih =>
    rw [sum_insert he, prod_insert he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hx' e)))
    nlinarith [mul_nonneg (hx e) (sum_nonneg (s := s) fun j _ => hx j)]

end Load
end Select184

open Finset Select184

/-- **Finite independent transversal.** Each request `i` has options `C i` with
normalized nonnegative weights `w i`. An option occupies at most four resources.
If the total marginal load of each resource is at most `1 / 100`, one can choose
positive-weight options whose resource sets are pairwise disjoint. No finiteness
assumption on the ambient resource type is needed. -/
theorem independentTransversal {ι α : Type*} [Fintype ι] [DecidableEq α] {C : ι → Type*} [∀ i, Fintype (C i)]
    (w : ∀ i, C i → ℝ) (U : ∀ i, C i → Finset α)
    (hw : ∀ i a, 0 ≤ w i a) (h1 : ∀ i, ∑ a, w i a = 1)
    (hcard : ∀ i a, (U i a).card ≤ 4)
    (hload : ∀ r, (∑ i, ∑ a : C i with r ∈ U i a, w i a) ≤ 1 / 100) :
    ∃ f : ∀ i, C i, (∀ i, 0 < w i (f i)) ∧ Pairwise (fun i j => Disjoint (U i (f i)) (U j (f j))) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let p := fun e : ι × ι => pairProb w U e.1 e.2
  let x := fun e => 2 * p e
  have hp (e) : 0 ≤ p e := pairProb_nonneg w hw U e.1 e.2
  have hr := row_bound w U hw h1 hcard hload
  have hc (i : ι) : (∑ j, pairProb w U j i) ≤ 4 / 100 := calc
    _ = ∑ j, pairProb w U i j := sum_congr rfl fun j _ => pairProb_comm w U j i
    _ ≤ _ := hr i
  have hp' (e : ι × ι) : p e ≤ 4 / 100 :=
    (single_le_sum (f := pairProb w U e.1) (fun j _ => hp (e.1,j)) (mem_univ e.2)).trans (hr e.1)
  have hx₀ (e) : 0 ≤ x e := mul_nonneg (by norm_num) (hp e)
  have hx₁ (e) : x e < 1 := by dsimp only [x]; linarith [hp' e]
  have crit (e) : p e ≤ x e * ∏ q ∈ neighbors e, (1 - x q) := by
    have hn : (∑ q ∈ neighbors e, p q) ≤ 16 / 100 :=
      neighbor_bound (pairProb w U) (pairProb_nonneg w hw U) hr hc e
    have hs : (∑ q ∈ neighbors e, x q) ≤ 32 / 100 := by
      dsimp only [x]; rw [← mul_sum]; linarith
    have hprod := one_sub_sum_le_product x hx₀ (fun q => (hx₁ q).le) (neighbors e)
    have hhalf : (1 / 2 : ℝ) ≤ ∏ q ∈ neighbors e, (1 - x q) := by linarith
    calc
      p e = x e * (1 / 2) := by dsimp only [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (hx₀ e)
  have hempty : avg w (good U ∅) = 1 := by simp [avg, good, Safe, ← Fintype.prod_sum, h1]
  have loss (s : Finset (ι × ι)) (e : ι × ι) (_ : e ∉ s) :
      avg w (good U s) - avg w (good U (insert e s)) ≤ p e * avg w (good U (s \ neighbors e)) := by
    obtain ⟨i,j⟩ := e; exact pair_loss w hw h1 U s i j
  have hpos : 0 < avg w (good U univ) := asymmetricLLL neighbors (fun s => avg w (good U s)) p x
    (by rw [hempty]; norm_num) (mass_nonneg w hw U) loss hx₀ hx₁ crit
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hprod : (∏ i, w i (f i)) ≠ 0 := left_ne_zero_of_mul hf
  have hsafe : Safe U univ f := by by_contra hn; simp [good, hn] at hf
  exact ⟨f, fun i => lt_of_le_of_ne' (hw i _) (prod_ne_zero_iff.mp hprod i (mem_univ i)),
    fun {i j} hij => hsafe (i,j) (mem_univ _) hij⟩

/-- Finset interface to `independentTransversal`. Neither the ambient request
type nor the ambient option types need to be finite. The result includes the
membership of each selected option in its request's support `A i`. -/
theorem independentTransversal_finset {ι α : Type*} [DecidableEq α] {C : ι → Type*}
    (I : Finset ι) (A : ∀ i, Finset (C i)) (w : ∀ i, C i → ℝ) (U : ∀ i, C i → Finset α)
    (hw : ∀ i ∈ I, ∀ a ∈ A i, 0 ≤ w i a) (h1 : ∀ i ∈ I, ∑ a ∈ A i, w i a = 1)
    (hcard : ∀ i ∈ I, ∀ a ∈ A i, (U i a).card ≤ 4)
    (hload : ∀ r, (∑ i ∈ I, ∑ a ∈ A i with r ∈ U i a, w i a) ≤ 1 / 100) :
    ∃ f : (i : I) → C i.val, (∀ i, f i ∈ A i.val) ∧ (∀ i, 0 < w i.val (f i)) ∧
      Pairwise (fun i j => Disjoint (U i.val (f i)) (U j.val (f j))) := by
  have hsum (i : I) : (∑ a : A i.val, w i.val a.val) = 1 := by
    simpa only [univ_eq_attach, sum_attach] using h1 i.val i.property
  have hload' (r : α) : (∑ i : I, ∑ a : A i.val with r ∈ U i.val a.val, w i.val a.val) ≤ 1 / 100 := by
    calc
      _ = ∑ i : I, ∑ a ∈ A i.val with r ∈ U i.val a, w i.val a := by
        apply sum_congr rfl; intro i _; simp only [sum_filter, univ_eq_attach]
        exact sum_attach (A i.val) (fun a => if r ∈ U i.val a then w i.val a else 0)
      _ = ∑ i ∈ I, ∑ a ∈ A i with r ∈ U i a, w i a := by
        rw [univ_eq_attach]; exact sum_attach I (fun i => ∑ a ∈ A i with r ∈ U i a, w i a)
      _ ≤ _ := hload r
  obtain ⟨f, hpos, hdis⟩ := independentTransversal (C := fun i : I => ↥(A i.val))
    (fun i a => w i.val a.val) (fun i a => U i.val a.val)
    (fun i a => hw _ i.property _ a.property) hsum (fun i a => hcard _ i.property _ a.property) hload'
  exact ⟨fun i => (f i).val, fun i => (f i).property, hpos, hdis⟩

end EG184
