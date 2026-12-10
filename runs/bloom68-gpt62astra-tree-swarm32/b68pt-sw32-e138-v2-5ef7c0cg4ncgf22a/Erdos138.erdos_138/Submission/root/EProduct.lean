import Submission.EProb0

/-! Finite equiprobability and a product estimate for locally conditioned colorings. -/

noncomputable section
open Finset
open scoped Classical BigOperators

set_option maxHeartbeats 1500000
namespace Erdos138.Sparse

/-- Uniform probability of a predicate on a finite sample space. -/
private def mProb {Ω : Type*} (P : Ω → Prop) : ℝ :=
  (Nat.card {x : Ω // P x} : ℝ) / Nat.card Ω

private lemma mProb_def {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    mProb P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  rw [mProb, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma mProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : 0 ≤ mProb P := by
  dsimp [mProb]; positivity

private lemma mProb_le_one {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : mProb P ≤ 1 := by
  by_cases h : Fintype.card Ω = 0
  · simp [mProb_def, h]
  · rw [mProb_def]
    apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h : (0:ℝ) < Fintype.card Ω)).2
    exact_mod_cast (univ.card_filter_le P).trans_eq card_univ

private lemma mProb_congr {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x ↔ Q x) :
    mProb P = mProb Q := congrArg mProb (funext fun x => propext (h x))

private lemma mProb_pi_forall {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (P : (i : ι) → Ω i → Prop) :
    mProb (fun x : (i : ι) → Ω i => ∀ i, P i (x i)) = ∏ i, mProb (P i) := by
  have heq : univ.filter (fun x : (i : ι) → Ω i => ∀ i, P i (x i)) =
      Fintype.piFinset (fun i => univ.filter (P i)) := by
    ext f; simp [Fintype.mem_piFinset]
  simp only [mProb_def]
  rw [heq, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, prod_div_distrib]

private lemma mProb_cond_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (S : Finset Ω)
    (hS : Fintype.card Ω ≤ 2 * S.card) (P : Ω → Prop) :
    mProb (fun x : ↥S => P x.val) ≤ 2 * mProb P := by
  have hn : 0 < Fintype.card Ω := Fintype.card_pos
  have hs : 0 < S.card := by omega
  have hS' : (Fintype.card Ω : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hS
  have hc : (univ.filter (fun x : ↥S => P x.val)).card ≤ (univ.filter P).card := by
    refine card_le_card_of_injOn (fun x : ↥S => x.val) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    · simpa using hx
    · exact Subtype.ext hxy
  simp only [mProb_def]
  rw [Fintype.card_coe, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hn)).2
  calc
    _ ≤ ((univ.filter P).card : ℝ) * Fintype.card Ω := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hS' (Nat.cast_nonneg (α := ℝ) (univ.filter P).card)]

private lemma mProb_fin_zero {q : ℕ} (hq : 0 < q) :
    mProb (fun j : Fin q => j.val = 0) = 1 / (q : ℝ) := by
  have H : (univ.filter fun j : Fin q => j.val = 0) = {⟨0, hq⟩} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hj => Fin.ext hj,fun hj => congrArg Fin.val hj⟩
  rw [mProb_def,H]; simp

/-- For a target set of pairs `(label,site)`, requiring zero at every target site costs
`q⁻¹` per site; independent conditioning on a half-measure local set of seeds can
inflate this probability by a factor of two for each distinct label. -/
private theorem mProb_prod_zero_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : ℕ) (hq : 2 ≤ q) (A : α → Finset (β → Fin q))
    (hA : ∀ i, Fintype.card (β → Fin q) ≤ 2 * (A i).card) (T : Finset (α × β)) :
    mProb (fun x : (i : α) → ↥(A i) => ∀ ij ∈ T, ((x ij.1).val ij.2).val = 0) ≤
      (2 : ℝ) ^ (T.image Prod.fst).card * (1 / (q : ℝ)) ^ T.card := by
  let : NeZero q := ⟨by omega⟩
  let U : α → Finset β := fun i => univ.filter fun j => (i,j) ∈ T
  let P : (i : α) → (β → Fin q) → Prop := fun i z => ∀ j ∈ U i, (z j).val = 0
  have base (i : α) : mProb (P i) = (1 / (q : ℝ)) ^ (U i).card := by
    rw [show P i = (fun z : β → Fin q => ∀ j, j ∈ U i → (z j).val = 0) by rfl,
        mProb_pi_forall (fun j (z : Fin q) => j ∈ U i → z.val = 0)]
    trans ∏ j : β, if j ∈ U i then 1/(q:ℝ) else 1
    · apply prod_congr rfl; intro j hj
      split_ifs with h
      · simpa only [h, true_implies] using mProb_fin_zero (by omega : 0 < q)
      · simp [h, mProb_def, div_self, (show q ≠ 0 by omega)]
    · rw [← prod_filter]; simp
  have cond (i : α) : mProb (fun z : ↥(A i) => P i z.val) ≤
      (if i ∈ T.image Prod.fst then (2:ℝ) else 1) * (1/(q:ℝ)) ^ (U i).card := by
    by_cases hi : i ∈ T.image Prod.fst
    · rw [if_pos hi, ← base]
      exact mProb_cond_le (A i) (hA i) (P i)
    · have hempty : U i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have ht : (i,j) ∈ T := (mem_filter.mp hj).2
        exact hi (mem_image_of_mem Prod.fst ht)
      simpa [hi, hempty] using mProb_le_one (fun z : ↥(A i) => P i z.val)
  have hsum : ∑ i : α, (U i).card = T.card := by
    conv_rhs => rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl; intro i hi
    apply card_bij (fun j _ => (i,j))
    · intro j hj; simp [show (i,j) ∈ T from (mem_filter.mp hj).2]
    · intro j _ j' _ h; exact congrArg Prod.snd h
    · rintro ⟨i',j⟩ h
      obtain ⟨hj,hij⟩ := mem_filter.mp h
      change i' = i at hij
      subst i'; exact ⟨j, by simp [U,hj], rfl⟩
  calc
    _ = ∏ i, mProb (fun z : ↥(A i) => P i z.val) := by
      rw [← mProb_pi_forall (fun (i:α) (z:↥(A i)) => P i z.val)]
      apply mProb_congr
      intro x; change (∀ ij ∈ T, _) ↔ ∀ i j, j ∈ U i → _
      constructor
      · intro h i j hj; exact h (i,j) (mem_filter.mp hj).2
      · rintro h ⟨i,j⟩ hj; exact h i j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    _ ≤ ∏ i : α, ((if i ∈ T.image Prod.fst then (2:ℝ) else 1) * (1/(q:ℝ)) ^ (U i).card) :=
      prod_le_prod (fun _ _ => mProb_nonneg _) (fun i _ => cond i)
    _ = _ := by
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, hsum, ← prod_filter,
        show (univ.filter fun i => i ∈ T.image Prod.fst) = T.image Prod.fst by ext; simp, prod_const]

private lemma ep_prob_eq_mProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : prob P = mProb P := by
  unfold prob; exact (mProb_def P).symm

/-- Product of locally conditioned seeds: an all-zero witness costs one rare-bit factor
per distinct site and at most a factor two per participating label. -/
theorem prob_prod_zero_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : ℕ) (hq : 2 ≤ q) (A : α → Finset (β → Fin q))
    (hA : ∀ i, Fintype.card (β → Fin q) ≤ 2 * (A i).card) (T : Finset (α × β)) :
    prob (fun x : (i : α) → ↥(A i) => ∀ ij ∈ T, ((x ij.1).val ij.2).val = 0) ≤
      (2 : ℝ) ^ (T.image Prod.fst).card * (1 / (q : ℝ)) ^ T.card := by
  rw [ep_prob_eq_mProb]; exact mProb_prod_zero_le q hq A hA T

end Erdos138.Sparse
