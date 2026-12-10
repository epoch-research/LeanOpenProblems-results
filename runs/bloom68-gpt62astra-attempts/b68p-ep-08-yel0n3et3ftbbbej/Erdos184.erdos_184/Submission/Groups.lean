import Submission.Packing
import Submission.GroupsEligible
import Submission.GroupsScale

/-!
# Grouping terminals by reservoir codegree

Discard vertices of high `F`-degree. Maximize a colored subset of the
remaining vertices subject to pairwise goodness within colors and a charge
of `⌈s^.976⌉` vertices per color in total. If too few vertices were covered,
the 55-root count would supply a disjoint group paying for one more color.
-/
namespace EG
open Finset
universe u

namespace Grouping
variable {V : Type*}

private def Budgeted (m : ℕ) (rel : V → V → Prop) (T : Finset V) : Prop :=
  ∃ (k : ℕ) (col : V → ℕ), k*m ≤ T.card ∧ (∀ x ∈ T, col x < k) ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x = col y → rel x y

/-- Give a disjoint good set the first unused color. -/
private theorem extend_budget [DecidableEq V] {m : ℕ} {rel : V → V → Prop} {T A : Finset V}
    (h : Budgeted m rel T) (hd : Disjoint T A) (hA : m ≤ A.card)
    (hg : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → rel x y) : Budgeted m rel (T ∪ A) := by
  classical
  obtain ⟨k,c,hpay,hlt,hco⟩ := h
  let c' (x : V) := if x ∈ A then k else c x
  have old {x : V} (hx : x ∈ T ∪ A) (hxa : x ∉ A) : x ∈ T := (mem_union.mp hx).resolve_right hxa
  have tag (x : V) (hx : x ∈ T ∪ A) : c' x = k ↔ x ∈ A := by
    by_cases ha : x ∈ A
    · simp [c', ha]
    · simp [c', ha, (hlt x (old hx ha)).ne]
  refine ⟨k+1, c', ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hpay hA
  · intro x hx
    by_cases ha : x ∈ A
    · simp [c', ha]
    · simpa [c', ha] using (hlt x (old hx ha)).trans (Nat.lt_succ_self k)
  intro x hx y hy hne hcol
  have same : x ∈ A ↔ y ∈ A := by rw [← tag x hx, ← tag y hy, hcol]
  by_cases ha : x ∈ A
  · exact hg x ha y (same.mp ha) hne
  · have hb : y ∉ A := fun hb => ha (same.mpr hb)
    exact hco x (old hx ha) y (old hy hb) hne (by simpa only [c', if_neg ha, if_neg hb] using hcol)

/-- If every large leftover supplies a group, a maximum-cardinality budgeted
set already covers at least a tenth of the original order. -/
private theorem pack_classes [DecidableEq V] (U : Finset V) (s m : ℕ) (rel : V → V → Prop)
    (hm : 0 < m) (hU : s ≤ 5*U.card)
    (hex : ∀ Y ⊆ U, s ≤ 10*Y.card → ∃ A ⊆ Y, m ≤ A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → rel x y) :
    ∃ T ⊆ U, s ≤ 10*T.card ∧ Budgeted m rel T := by
  classical
  let C := U.powerset.filter (Budgeted m rel)
  have h₀ : Budgeted m rel ∅ := ⟨0, fun _ => 0, by simp, by simp, by simp⟩
  obtain ⟨T,hT,hmax⟩ := C.exists_max_image card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h₀⟩⟩
  have hTU : T ⊆ U := mem_powerset.mp (mem_filter.mp hT).1
  have cert : Budgeted m rel T := (mem_filter.mp hT).2
  refine ⟨T,hTU,?_,cert⟩
  by_contra! h
  have hleft : s ≤ 10*(U \ T).card := by rw [card_sdiff_of_subset hTU]; omega
  obtain ⟨A,hA,hmA,hg⟩ := hex (U \ T) sdiff_subset hleft
  have hd : Disjoint T A := disjoint_left.mpr (fun {_} ht ha => (mem_sdiff.mp (hA ha)).2 ht)
  have hext : T ∪ A ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr (union_subset hTU (hA.trans sdiff_subset)),extend_budget cert hd hmA hg⟩
  have hle := hmax (T ∪ A) hext
  rw [card_union_of_disjoint hd] at hle
  omega

end Grouping

open Grouping in
/-- A positive-density set of low-`F`-degree terminals can be colored with
at most `s^(1/40)` colors so that same-color pairs have large `R`-codegree. -/
theorem grouped : ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (W X : Finset V) (F R : ES V), On W F → On W R → X ⊆ W → W.card ≤ 4*X.card →
    N ≤ W.card → (F.card : ℝ) ≤ (W.card : ℝ)^(19/10 : ℝ) →
    (∀ x ∈ X, (W.card : ℝ)^(9996/10000 : ℝ) ≤ (nb W R x).card) →
    ∃ T ⊆ X, W.card ≤ 10*T.card ∧ ∃ k : ℕ, (k : ℝ) ≤ (W.card : ℝ)^(1/40 : ℝ) ∧
      ∃ col : V → ℕ, (∀ x ∈ T, col x < k) ∧
        (∀ x ∈ T, ((nb W F x).card : ℝ) ≤ (W.card : ℝ)^(93/100 : ℝ)) ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x = col y →
          (W.card : ℝ)^(96/100 : ℝ) ≤ ((nb W R x ∩ nb W R y).card : ℝ)) := by
  obtain ⟨N,hn⟩ := scales
  refine ⟨N, ?_⟩
  intro V _ _ W X F R hon _ hXW hX hN hf hr
  obtain ⟨hs,hgap,hcount⟩ := hn W.card hN
  have hs₁ : (1 : ℝ) ≤ W.card := by exact_mod_cast (show 1 ≤ W.card by omega)
  have hp : (0 : ℝ) < W.card := zero_lt_one.trans_le hs₁
  obtain ⟨U,hUX,hU,hdeg⟩ := eligible W X F hon hX hp hgap hf
  let rel (x y : V) := (W.card : ℝ)^(96/100 : ℝ) ≤ ((nb W R x ∩ nb W R y).card : ℝ)
  have hm : 0 < groupSize W.card := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hp _)
  obtain ⟨T,hTU,hT,k,c,hpay,hlt,hco⟩ := pack_classes U W.card (groupSize W.card) rel hm hU
    (fun Y hY hy => one_group W Y R hs (fun x hx => hr x (hUX (hY hx)))
      (hcount Y.card (card_le_card (hY.trans (hUX.trans hXW))) hy))
  refine ⟨T,hTU.trans hUX,hT,k,?_,c,hlt,(fun x hx => hdeg x (hTU hx)),hco⟩
  have charge : (k : ℝ)*(W.card : ℝ)^(976/1000 : ℝ) ≤ W.card := calc
    _ ≤ (k : ℝ)*(groupSize W.card : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg k)
    _ ≤ _ := by exact_mod_cast hpay.trans (card_le_card (hTU.trans (hUX.trans hXW)))
  have hk : (k : ℝ) ≤ (W.card : ℝ)^(24/1000 : ℝ) := by
    apply le_of_mul_le_mul_right (a := (W.card : ℝ)^(976/1000 : ℝ)) _ (Real.rpow_pos_of_pos hp _)
    rw [← Real.rpow_add hp, show (24/1000 : ℝ) + 976/1000 = 1 by norm_num, Real.rpow_one]
    exact charge
  exact hk.trans (Real.rpow_le_rpow_of_exponent_le hs₁ (by norm_num))

end EG
