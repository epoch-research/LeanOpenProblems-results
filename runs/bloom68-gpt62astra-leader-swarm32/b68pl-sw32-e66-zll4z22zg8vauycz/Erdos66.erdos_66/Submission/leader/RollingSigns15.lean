import Submission.SignFamily15

/-! Compatible infinite stream of field sign rows and its product discrepancy. -/
namespace Erdos66.SignFamily
open Finset Real
noncomputable section

/-- Allowed slope pairs for two (possibly different) layer sizes. -/
def natLayer (A B s : ℕ) : Finset (ℕ × ℕ) :=
  ((range A) ×ˢ (range B)).filter (fun e ↦ e.1 + e.2 = s)

private lemma natLayer_map {A B K s : ℕ} (hA : A ≤ K) (hB : B ≤ K) :
    natLayer A B s = (layer (k:=K) s ((s+1)-B) A).map (Fin.valEmbedding.prodMap Fin.valEmbedding) := by
  ext ⟨i,j⟩
  simp only [natLayer, layer, mem_filter, mem_product, mem_range, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨⟨hi,hj⟩,hs⟩
    exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),⟨hs,show s+1-B ≤ i by omega,hi⟩,rfl⟩
  · rintro ⟨⟨a,b⟩,⟨hs,hlo,hhi⟩,hh⟩
    change (a.val,b.val) = (i,j) at hh
    cases hh
    dsimp only at *
    exact ⟨⟨hhi,by omega⟩,hs⟩

/-- One-step discrepancy budget at capacity `k` with `d` possible previous rows. -/
def rowError (k d : ℕ) (t : ℝ) : ℝ :=
  2 * (log (4 * 2^d * (2*(k:ℝ)+1) * (k+1)^2) / t + k*t/2) + 1

lemma rowError_nonneg (k d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rowError k d t := by
  have hh : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hp : (1:ℝ) ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hq : (1:ℝ) ≤ 2*(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have HL : 0 ≤ log (4 * 2^d * (2*(k:ℝ)+1) * (k+1)^2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hh) hq) hp)
  unfold rowError; positivity

/-- Pair-product of signs in a single table row. -/
def edgeSign (tab : ℕ → ℕ → Bool) (r : ℕ) (e : ℕ × ℕ) : ℤ :=
  rsign (tab r e.1) * rsign (tab r e.2)

private lemma chooseStep (k : ℕ) (C : Finset ℕ) (old : ℕ → ℕ → Bool) (t : ℝ) (ht : 0 < t) :
    ∃ v : ℕ → Bool, ∀ S ⊆ C, ∀ A ≤ k, ∀ B ≤ k, ∀ s,
      |((∑ e ∈ natLayer A B s,
        (∏ r ∈ S, edgeSign old r e) * rsign (v e.1) * rsign (v e.2) : ℤ) : ℝ)| ≤ rowError k C.card t := by
  classical
  let old' (r : C) (i : Fin k) := old r i
  obtain ⟨v,H⟩ := exists_row_layers k old' t ht
  let vv (i : ℕ) := if hi : i < k then v ⟨i,hi⟩ else false
  refine ⟨vv,?_⟩; intro S hS A hA B hB s
  by_cases he : (natLayer A B s).Nonempty
  · have hRel : s < 2*k+1 ∧ s+1-B ≤ k := by
      obtain ⟨⟨i,j⟩, h⟩ := he
      simp only [natLayer,mem_filter,mem_product,mem_range] at h
      omega
    let T : Finset C := S.subtype (· ∈ C)
    have h := H T s (s+1-B) A hRel.1 hRel.2 hA
    have hprod (i : Fin k) : rowprod old' T i = ∏ r ∈ S, rsign (old r i) := by
      exact prod_subtype_of_mem (fun r ↦ rsign (old r i)) (fun _ hx ↦ hS hx)
    dsimp only [disc] at h
    rw [natLayer_map hA hB, sum_map]
    have M (x : Fin k × Fin k) : Fin.valEmbedding.prodMap Fin.valEmbedding x = (x.1.val,x.2.val) := rfl
    simpa only [M, rowError,
      Fintype.card_coe, edgeSign, prod_mul_distrib, hprod, vv, dif_pos (Fin.prop _)] using h
  · rw [not_nonempty_iff_eq_empty.mp he]; simpa using rowError_nonneg k C.card ht.le

/-- One infinite sign table works for freely varying windows and capacities. For a
nonempty set of factors with latest index `n`, the other factors may be any subset
of `past n`, independent of how the window was extended beyond that latest index. -/
theorem exists_rolling (K : ℕ → ℕ) (past : ℕ → Finset ℕ) (t : ℕ → ℝ)
    (hpast : ∀ n r, r ∈ past n → r < n) (ht : ∀ n, 0 < t n) :
    ∃ tab : ℕ → ℕ → Bool, ∀ n S, n ∈ S → S.erase n ⊆ past n →
      ∀ A ≤ K n, ∀ B ≤ K n, ∀ s,
      |((∑ e ∈ natLayer A B s, ∏ r ∈ S, edgeSign tab r e : ℤ) : ℝ)| ≤ rowError (K n) (past n).card (t n) := by
  classical
  choose step H using fun n old ↦ chooseStep (K n) (past n) old (t n) (ht n)
  let build (n : ℕ) (rec : ∀ r, r < n → ℕ → Bool) : ℕ → Bool :=
    step n (fun r ↦ if h : r<n then rec r h else fun _ ↦ false)
  let tab (n : ℕ) : ℕ → Bool := Nat.strongRecOn n build
  have Htab (n : ℕ) : tab n = step n (fun r ↦ if h : r<n then tab r else fun _ ↦ false) :=
    Nat.strongRecOn_eq build n
  refine ⟨tab,?_⟩; intro n S hS hprev A hA B hB s
  let old (r : ℕ) := if _h : r<n then tab r else fun _ ↦ false
  have Hn := H n old (S.erase n) hprev A hA B hB s
  have hrewrite (e : ℕ × ℕ) : ((∏ r ∈ S.erase n, edgeSign old r e) * rsign (step n old e.1) *
      rsign (step n old e.2)) = ∏ r ∈ S, edgeSign tab r e := by
    have hp e' (h : e' ∈ S.erase n) : edgeSign old e' e = edgeSign tab e' e := by
      have hlt := hpast n e' (hprev h)
      simp [edgeSign,old,hlt]
    have htold : step n old = tab n := (Htab n).symm
    rw [prod_congr rfl hp, htold, mul_assoc]; exact S.prod_erase_mul (fun r ↦ edgeSign tab r e) hS
  simpa only [hrewrite] using Hn

/-- Multilinear expansion of the product of local counts `1+phase*bit`.
No hypotheses on the phase signs beyond `|phase| ≤ 1` are needed. -/
theorem product_discrepancy {D E : Type*} (C : Finset D) (M : Finset E)
    (phase : D → ℝ) (bit : D → E → ℝ) (err : ℝ)
    (hp : ∀ i ∈ C, |phase i| ≤ 1)
    (hs : ∀ S ⊆ C, S.Nonempty → |∑ e ∈ M, ∏ i ∈ S, bit i e| ≤ err) :
    |(∑ e ∈ M, ∏ i ∈ C, (1 + phase i * bit i e)) - M.card| ≤
      (2^(C.card) - 1 : ℝ) * err := by
  classical
  let term (S : Finset D) : ℝ := (∏ i ∈ S, phase i) * ∑ e ∈ M, ∏ i ∈ S, bit i e
  have expn : (∑ e ∈ M, ∏ i ∈ C, (1 + phase i * bit i e)) = ∑ S ∈ C.powerset, term S := by
    simp_rw [Finset.prod_one_add, prod_mul_distrib]
    rw [sum_comm]
    apply sum_congr rfl; intro S _
    exact (Finset.mul_sum ..).symm
  have cap (S : Finset D) (hin : S ∈ C.powerset.erase ∅) : |term S| ≤ err := by
    obtain ⟨hs0,hsC⟩ := mem_erase.mp hin
    have ss := mem_powerset.mp hsC
    dsimp only [term]; rw [abs_mul, abs_prod]
    have hcoeff : (∏ i ∈ S, |phase i|) ≤ 1 := by
      simpa using Finset.prod_le_prod (s:=S) (g:=fun _ ↦ (1:ℝ)) (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ hp i (ss hi))
    calc
      _ ≤ 1 * |∑ e ∈ M, ∏ i ∈ S, bit i e| := mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ ≤ err := by simpa using hs S ss (nonempty_iff_ne_empty.mpr hs0)
  have hmem : (∅ : Finset D) ∈ C.powerset := by simp
  rw [expn, ← sum_erase_add C.powerset term hmem]
  have hz : term ∅ = M.card := by simp [term]
  rw [hz, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs ..).trans <| (sum_le_sum cap).trans_eq ?_
  simp [Finset.card_erase_of_mem hmem, Nat.cast_sub (Nat.one_le_two_pow)]

/-- From the rolling sign table get the actual product count estimate needed for each
raw mixed chart layer. Slopes may use varying capacities, provided that all surviving
factors were prescribed far enough ahead to cover both endpoint label sets. -/
theorem exists_rolling_product (K : ℕ → ℕ) (past : ℕ → Finset ℕ) (t : ℕ → ℝ)
    (hpast : ∀ n r, r ∈ past n → r < n) (ht : ∀ n, 0 < t n) :
    ∃ tab : ℕ → ℕ → Bool, ∀ (C : Finset ℕ) (A B s : ℕ) (phase : ℕ → ℝ) (err : ℝ),
      (∀ i ∈ C, ∀ j ∈ C, j < i → j ∈ past i) →
      (∀ i ∈ C, A ≤ K i ∧ B ≤ K i ∧ rowError (K i) (past i).card (t i) ≤ err ∧ |phase i| ≤ 1) →
      |(∑ e ∈ natLayer A B s, ∏ i ∈ C, (1 + phase i * edgeSign tab i e)) - (natLayer A B s).card| ≤
        (2^(C.card) - 1 : ℝ) * err := by
  obtain ⟨tab,h⟩ := exists_rolling K past t hpast ht
  refine ⟨tab,?_⟩; intro C A B s phase err hC hsup
  apply product_discrepancy
  · exact fun i hi ↦ (hsup i hi).2.2.2
  · intro S ss hS
    let n := S.max' hS
    have hn : n ∈ S := S.max'_mem hS
    have hN := hsup n (ss hn)
    have hp : S.erase n ⊆ past n := by
      intro i hi
      obtain ⟨hne,his⟩ := mem_erase.mp hi
      exact hC n (ss hn) i (ss his) (lt_of_le_of_ne (S.le_max' i his) hne)
    exact_mod_cast (h n S hn hp A hN.1 B hN.2.1 s).trans hN.2.2.1

end
end Erdos66.SignFamily
