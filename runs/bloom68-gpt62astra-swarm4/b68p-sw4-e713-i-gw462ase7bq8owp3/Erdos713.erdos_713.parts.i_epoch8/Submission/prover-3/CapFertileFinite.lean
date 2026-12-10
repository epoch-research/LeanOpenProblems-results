import Submission.CapFertileTail

/-! Unnormalized finite high-barrier and closure interfaces. Contributions from
adjacent pairs, bounded dense pools, nonrobust tails and robust tails are explicit. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ}

def rootSum (f : Fin n → Fin n → ℝ) : ℝ := ∑ p, ∑ q, f p q
lemma rootSum_le {f g : Fin n → Fin n → ℝ} (h : ∀ p q, f p q ≤ g p q) : rootSum f ≤ rootSum g :=
  sum_le_sum fun p _ => sum_le_sum fun q _ => h p q
lemma rootSum_add (f g : Fin n → Fin n → ℝ) :
    rootSum (fun p q => f p q + g p q) = rootSum f + rootSum g := by simp [rootSum,sum_add_distrib]
lemma rootSum_mul (a : ℝ) (f : Fin n → Fin n → ℝ) :
    rootSum (fun p q => a*f p q) = a*rootSum f := by simp [rootSum,mul_sum]
lemma rootSum_const (a : ℝ) : @rootSum n (fun _ _ => a) = (n:ℝ)^2*a := by simp [rootSum,sq,mul_assoc]

def pairCount (R : Fin n → Fin n → Prop) := size (univ.filter fun xy : Fin n × Fin n => R xy.1 xy.2)
lemma rootSum_oneIf (R : Fin n → Fin n → Prop) : rootSum (fun p q => oneIf (R p q)) = pairCount R := by
  unfold rootSum; simp_rw [sum_oneIf]; exact sum_row_sizes R
lemma pairCount_adj (G : Graph n) : pairCount G.Adj = ∑ p, (G.degree p : ℝ) := by
  rw [← rootSum_oneIf]; unfold rootSum; simp_rw [sum_oneIf]
  apply sum_congr rfl; intro p _; unfold size; congr 1
  change (univ.filter (G.Adj p)).card = (G.neighborFinset p).card
  congr 1; ext; simp

lemma oneIf_nonneg (P : Prop) : 0 ≤ oneIf P := by unfold oneIf; split <;> norm_num
lemma oneIf_le_one (P : Prop) : oneIf P ≤ 1 := by unfold oneIf; split <;> norm_num

lemma pairCount_or_le (R S : Fin n → Fin n → Prop) :
    pairCount (fun p q => R p q ∨ S p q) ≤ pairCount R + pairCount S := by
  simp only [← rootSum_oneIf,← rootSum_add]
  apply rootSum_le; intro p q; unfold oneIf; split_ifs <;> simp_all

lemma active_of_middle {G : Graph n} {p q l : Fin n} (hl : l ∈ pool G p q) : 0<G.degree l :=
  (G.degree_pos_iff_exists_adj _).mpr ⟨p,(mem_pool_iff.mp hl).1.symm⟩

lemma code_partition {G : Graph n} {p q : Fin n} (hne : p≠q) :
    (code G p q : ℝ) = (∑ l ∈ pool G p q, oneIf (¬ Fertile G p q l)) + size (fertileMids G p q) := by
  rw [sum_oneIf,add_comm]; unfold size fertileMids; rw [code,if_neg hne]
  norm_cast
  convert (card_filter_add_card_filter_not (s:=pool G p q) (Fertile G p q)).symm using 3
  ext z; simp only [mem_filter]

set_option maxHeartbeats 1500000 in
/-- For high bounded roots, fertile middles imply exceptionality. Above the cutoff
the nonrobust middles are charged at rate L/K per unit of codegree. -/
theorem finite_high_barrier (G : Graph n) (K L : ℕ) (η : ℝ) (hK : 0<K)
    (hd : ∀ l, 0<G.degree l → 8 ≤ G.degree l)
    (hmargin : ∀ l, 0<G.degree l → η*Real.sqrt n + K ≤ (G.degree l : ℝ)/2)
    (hL : ∀ p q, K < code G p q → ¬ RobustPair G p q → (fertileMids G p q).card ≤ L) :
    rootWeight G (fun p q => t+2 ≤ code G p q) ≤
      16*rootWeight G (fun p q => code G p q ≤ 2) +
      K*(pairCount G.Adj + pairCount (manyAux G K η)) +
      ((L:ℝ)/K)*rootWeight G (fun _ _ => True) + rootWeight G (tailRel G K) := by
  classical
  let E (p q : Fin n) := G.Adj p q ∨ manyAux G K η p q
  let A (p q : Fin n) := ∑ l ∈ pool G p q, oneIf (¬ Fertile G p q l)
  let B (p q : Fin n) : ℝ := if tailRel G K p q then code G p q else 0
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hLK : 0 ≤ (L:ℝ)/K := div_nonneg (Nat.cast_nonneg _) hK'.le
  have hpoint (p q : Fin n) : (if t+2 ≤ code G p q then (code G p q : ℝ) else 0) ≤
      A p q + K*oneIf (E p q) + ((L:ℝ)/K)*code G p q + B p q := by
    have hA : 0 ≤ A p q := sum_nonneg fun _ _ => oneIf_nonneg _
    have hE : 0 ≤ (K:ℝ)*oneIf (E p q) := mul_nonneg hK'.le (oneIf_nonneg _)
    have htail : 0 ≤ ((L:ℝ)/K)*code G p q := mul_nonneg hLK (Nat.cast_nonneg _)
    have hB : 0 ≤ B p q := by dsimp only [B]; split <;> positivity
    split_ifs with high
    · have hne := code_pos_ne (by omega : 0 < code G p q)
      have hpart : (code G p q : ℝ) = A p q + size (fertileMids G p q) := code_partition hne
      by_cases hk : code G p q ≤ K
      · have cap : size (fertileMids G p q) ≤ K := by
          have h := card_filter_le (pool G p q) (Fertile G p q)
          rw [code,if_neg hne] at hk; unfold size; exact_mod_cast h.trans hk
        by_cases he : E p q
        · simp only [oneIf,he,if_true,mul_one]; linarith only [hpart,cap,htail,hB]
        have empty : fertileMids G p q = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr; intro l hl
          obtain ⟨hl,hf⟩ := mem_filter.mp hl
          have hno : ¬ G.Adj p q := fun ha => he (Or.inl ha)
          exact he (Or.inr (fertile_manyAux K η hl high hk hno hf (hmargin l (active_of_middle hl))))
        rw [empty] at hpart; simp only [size,card_empty,Nat.cast_zero,add_zero] at hpart
        linarith only [hpart,hE,htail,hB]
      · by_cases hr : RobustPair G p q
        · have he : tailRel G K p q := ⟨lt_of_not_ge hk,hr⟩
          simp only [B,he,if_true]; linarith only [hA,hE,htail]
        have hbound : size (fertileMids G p q) ≤ (L:ℝ) := by unfold size; exact_mod_cast hL p q (lt_of_not_ge hk) hr
        have hlarge : (K:ℝ) ≤ code G p q := by exact_mod_cast (lt_of_not_ge hk).le
        have hrate := mul_le_mul_of_nonneg_left hlarge hLK
        rw [div_mul_cancel₀ _ hK'.ne'] at hrate
        linarith only [hpart,hbound,hrate,hE,hB]
    · linarith only [hA,hE,htail,hB]
  have hh := rootSum_le hpoint
  simp only [rootSum_add,rootSum_mul,rootSum_oneIf] at hh
  have ha := nonfertile_charge G hd
  have he := mul_le_mul_of_nonneg_left (pairCount_or_le G.Adj (manyAux G K η)) hK'.le
  change (K:ℝ)*pairCount E ≤ _ at he
  have hall : rootSum (fun p q => (code G p q : ℝ)) = rootWeight G (fun _ _ => True) := by simp [rootSum,rootWeight]
  change rootSum A ≤ _ at ha
  have eh : rootWeight G (fun p q => t+2 ≤ code G p q) = rootSum (fun p q => if t+2 ≤ code G p q then (code G p q : ℝ) else 0) := by
    unfold rootWeight rootSum; refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_; by_cases h : t+2 ≤ code G p q <;> simp [h]
  have et : rootSum B = rootWeight G (tailRel G K) := by
    unfold rootSum rootWeight; refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_; by_cases h : tailRel G K p q <;> simp [B,h]
  rw [hall,← eh,et] at hh; linarith only [ha,he,hh]

def RegularCode (G : Graph n) (p q : Fin n) := code G p q = t ∨ code G p q = t+1

def openWeight (G : Graph n) := rootSum fun p q => if RegularCode G p q then
  ∑ l ∈ pool G p q, size (opens G p q l)/(G.degree l : ℝ) else 0

lemma openWeight_nonneg (G : Graph n) : 0 ≤ openWeight G := by
  unfold openWeight rootSum; apply sum_nonneg; intro p _; apply sum_nonneg; intro q _
  change 0 ≤ if RegularCode G p q then _ else 0
  split; exact sum_nonneg (fun _ _ => div_nonneg (size_nonneg _) (Nat.cast_nonneg _)); rfl

/-- Each nonexceptional regular pair pays at most `ξ` per wedge, and each exceptional
pair at most one. The concentration bound is on ordered pairs, so the extra factor
is the fixed pool cap and not a maximum degree. -/
theorem finite_open_bound (G : Graph n) (K : ℕ) (η ξ : ℝ) (hK : t+1 ≤ K) (hξ : 0 ≤ ξ)
    (hmargin : ∀ l, 0<G.degree l → η*Real.sqrt n + K ≤ ξ*(G.degree l : ℝ)) :
    openWeight G ≤ K*(pairCount G.Adj + pairCount (manyAux G K η) + (n:ℝ)^2*ξ) := by
  classical
  let E (p q : Fin n) := G.Adj p q ∨ manyAux G K η p q
  have hp (p q : Fin n) : (if RegularCode G p q then
      ∑ l ∈ pool G p q, size (opens G p q l)/(G.degree l : ℝ) else 0) ≤ K*(oneIf (E p q)+ξ) := by
    have hnon := add_nonneg (oneIf_nonneg (E p q)) hξ
    split_ifs with h
    · have hc : t ≤ code G p q ∧ code G p q ≤ K := by rcases h with h|h <;> omega
      have ht : 0<t := by decide
      have hne := code_pos_ne (ht.trans_le hc.1)
      have hk : size (pool G p q) ≤ K := by unfold size; simpa only [code,if_neg hne] using (show (code G p q : ℝ) ≤ K by exact_mod_cast hc.2)
      calc
        _ ≤ ∑ _l ∈ pool G p q, (oneIf (E p q)+ξ) := by
          apply sum_le_sum; intro l hl; have hd := active_of_middle hl
          have hd' : 0 < (G.degree l : ℝ) := by exact_mod_cast hd
          by_cases he : E p q
          · have h₁ : size (opens G p q l)/(G.degree l : ℝ) ≤ 1 := by
              rw [div_le_one hd']; exact size_mono (filter_subset _ _)
            simp only [oneIf,he,if_true]; linarith only [h₁,hξ]
          · have small : size (opens G p q l) < η*Real.sqrt n + K := lt_of_not_ge fun hh =>
              he (Or.inr (open_manyAux K η hl hc.1 hc.2 (fun ha => he (Or.inl ha)) hh))
            simp only [oneIf,he,if_false,zero_add]; exact (div_le_iff₀ hd').mpr (small.le.trans (hmargin l hd))
        _ = size (pool G p q)*(oneIf (E p q)+ξ) := by simp only [sum_const,nsmul_eq_mul,size]
        _ ≤ _ := mul_le_mul_of_nonneg_right hk hnon
    · exact mul_nonneg (Nat.cast_nonneg _) hnon
  have hh := rootSum_le hp
  change openWeight G ≤ _ at hh
  simp only [rootSum_mul,rootSum_add,rootSum_oneIf,rootSum_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left (pairCount_or_le G.Adj (manyAux G K η)) _) (Nat.cast_nonneg _))

end
end Cap713.Sample
