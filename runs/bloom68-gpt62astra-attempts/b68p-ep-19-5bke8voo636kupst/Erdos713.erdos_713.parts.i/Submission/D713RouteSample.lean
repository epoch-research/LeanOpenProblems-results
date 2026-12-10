import Submission.D713Interfaces

/-! Finite partial-assignment averaging. No finiteness assumption on the ambient name type. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset
open scoped Classical
noncomputable section

/-- Simultaneously include/exclude two disjoint sets of names per object. At least
`2^(-k)` of the objects survive one choice of the half-set. -/
theorem half_set {I Z : Type*} [DecidableEq Z] (s : Finset I) (yes no : I → Finset Z) {k : ℕ}
    (sep : ∀ i ∈ s, Disjoint (yes i) (no i)) (cost : ∀ i ∈ s, (yes i ∪ no i).card ≤ k) :
    ∃ u : Finset Z, s.card ≤ 2^k*(s.filter (fun i ↦ yes i ⊆ u ∧ Disjoint (no i) u)).card := by
  classical
  let all := s.biUnion (fun i ↦ yes i ∪ no i)
  let ok (i : I) (u : Finset Z) := yes i ⊆ u ∧ Disjoint (no i) u
  have row (i) (hi : i ∈ s) : all.powerset.card ≤ 2^k*(all.powerset.filter (ok i)).card := by
    let p := yes i ∪ no i
    have sub : p ⊆ all := subset_biUnion_of_mem (fun i ↦ yes i ∪ no i) hi
    have h : ((all \ p).powerset).card ≤ (all.powerset.filter (ok i)).card := by
      apply card_le_card_of_injOn (fun v ↦ v ∪ yes i)
      · intro v hv; have hv' := mem_powerset.mp hv
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hv'.trans sdiff_subset) (subset_union_left.trans sub)),subset_union_right,?_⟩
        exact disjoint_union_right.mpr ⟨disjoint_left.mpr fun a ha hav ↦ (mem_sdiff.mp (hv' hav)).2 (mem_union_right _ ha),(sep i hi).symm⟩
      · intro v hv w hw he
        have aux {v : Finset Z} (hv : v ∈ (all \ p).powerset) : Disjoint v (yes i) :=
          disjoint_left.mpr fun a ha hy ↦ (mem_sdiff.mp (mem_powerset.mp hv ha)).2 (mem_union_left _ hy)
        exact (union_sdiff_cancel_right (aux hv)).symm.trans ((congrArg (· \ yes i) he).trans (union_sdiff_cancel_right (aux hw)))
    calc all.powerset.card = 2^p.card * (all \ p).powerset.card := by rw [card_powerset,card_powerset,← pow_add]; congr 1; have := card_sdiff_add_card_eq_card sub; omega
         _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (cost i hi)) h
  obtain ⟨u,hu,hm⟩ := all.powerset.exists_max_image (fun u ↦ (s.filter (fun i ↦ ok i u)).card) ⟨∅,by simp⟩
  have h₁ := sum_le_sum row
  simp only [sum_const,smul_eq_mul,← mul_sum] at h₁
  have eqn := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ok (s := s) (t := all.powerset)
  unfold bipartiteAbove bipartiteBelow at eqn
  rw [eqn] at h₁
  have h₂ := sum_le_sum hm
  simp only [sum_const,smul_eq_mul] at h₂
  refine ⟨u,Nat.le_of_mul_le_mul_right ?_ (by simp : 0 < all.powerset.card)⟩
  calc _ ≤ _ := h₁
       _ ≤ _ := Nat.mul_le_mul_left _ h₂
       _ = _ := by ac_rfl

/-- Separate one path family into two pools with disjoint *names*, retaining a
fixed proportion in each. `loss` bounds the paths meeting any one path. -/
theorem split_pool {P Z : Type*} [DecidableEq Z] (s : Finset P) (names : P → Finset Z) (k : ℕ)
    (small : ∀ p ∈ s, (names p).card ≤ k)
    (loss : ∀ p ∈ s, 2*(s.filter (fun q ↦ ¬ Disjoint (names p) (names q))).card ≤ s.card) :
    ∃ a b : Finset P, a ⊆ s ∧ b ⊆ s ∧ s.card ≤ (2*2^(2*k))*a.card ∧
      s.card ≤ (2*2^(2*k))*b.card ∧ ∀ p ∈ a, ∀ q ∈ b, Disjoint (names p) (names q) := by
  classical
  let good := (s ×ˢ s).filter fun e ↦ Disjoint (names e.1) (names e.2)
  have hgood : s.card*s.card ≤ 2*good.card := by
    have h (p) (hp : p ∈ s) : s.card ≤ 2*(s.filter fun q ↦ Disjoint (names p) (names q)).card := by
      have := card_filter_add_card_filter_not (s := s) (fun q ↦ Disjoint (names p) (names q)); have := loss p hp; omega
    have hs := sum_le_sum h
    simp only [sum_const,smul_eq_mul,← mul_sum] at hs
    simpa only [good,card_filter,sum_product] using hs
  obtain ⟨u,hu⟩ := half_set good (fun e ↦ names e.1) (fun e ↦ names e.2)
    (fun e he ↦ (mem_filter.mp he).2) (k := 2*k) fun e he ↦ (card_union_le ..).trans
      (by obtain ⟨h,j⟩ := mem_product.mp (mem_filter.mp he).1; have := small _ h; have := small _ j; omega)
  let a := s.filter (fun p ↦ names p ⊆ u)
  let b := s.filter (fun p ↦ Disjoint (names p) u)
  have hsub : good.filter (fun e ↦ names e.1 ⊆ u ∧ Disjoint (names e.2) u) ⊆ a ×ˢ b := by
    intro e he; obtain ⟨he,hi,ho⟩ := mem_filter.mp he; obtain ⟨h,j⟩ := mem_product.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h,hi⟩,mem_filter.mpr ⟨j,ho⟩⟩
  have h := hgood.trans (Nat.mul_le_mul_left 2 (hu.trans (Nat.mul_le_mul_left _ (card_le_card hsub))))
  rw [card_product] at h
  have ca : a.card ≤ s.card := card_filter_le ..; have cb : b.card ≤ s.card := card_filter_le ..
  refine ⟨a,b,filter_subset ..,filter_subset ..,?_,?_,fun p hp q hq ↦ (mem_filter.mp hq).2.symm.mono_left (mem_filter.mp hp).2⟩
  all_goals rcases s.card.eq_zero_or_pos with hz|hz
  any_goals simp [hz]
  · apply Nat.le_of_mul_le_mul_right _ hz
    calc _ ≤ _ := h
         _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cb))
         _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ hz
    calc _ ≤ _ := h
         _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ca))
         _ = _ := by ac_rfl
end
end D713.Route
