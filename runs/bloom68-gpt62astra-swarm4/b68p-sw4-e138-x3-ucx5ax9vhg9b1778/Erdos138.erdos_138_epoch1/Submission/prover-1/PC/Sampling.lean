import Mathlib

/-! Finite private-key counting and local-conditioning lemmas. No asymptotics or
    independence is smuggled in through an assumption on physical AP sites. -/
namespace PrivateSampling138
open Finset

/-- A single private key per label, simultaneously bounding the number of bad DISTINCT labels
    for every trace/test. `bad e` may differ at every test, not at every visit. -/
theorem private_key_assignment {H Q E : Type*} [Fintype H] [Fintype Q] [Fintype E]
    [DecidableEq Q] (labels : E → Finset H) (bad : E → Finset Q) (r : ℕ)
    (budget : (∑ e, (labels e).card.choose r * (bad e).card^r *
      (Fintype.card Q)^(Fintype.card H-r)) < (Fintype.card Q)^(Fintype.card H)) :
    ∃ f : H → Q, ∀ e, ((labels e).filter (fun h => f h ∈ bad e)).card < r := by
  classical
  let box (e : E) (s : Finset H) := Fintype.piFinset (fun h => if h ∈ s then bad e else univ)
  let cover (e : E) := ((labels e).powersetCard r).biUnion (box e)
  have boxcard (e : E) (s : Finset H) : (box e s).card =
      (bad e).card^s.card * (Fintype.card Q)^(Fintype.card H-s.card) := by
    simp only [box,Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ,prod_ite,filter_mem_eq_inter,univ_inter,
      ← sdiff_eq_filter,prod_const,card_sdiff_of_subset (subset_univ _),card_univ]
  have covcard (e : E) : (cover e).card ≤ (labels e).card.choose r * (bad e).card^r *
      (Fintype.card Q)^(Fintype.card H-r) := calc
    _ ≤ ∑ s ∈ (labels e).powersetCard r, (box e s).card := card_biUnion_le
    _ = ∑ _s ∈ (labels e).powersetCard r, (bad e).card^r*(Fintype.card Q)^(Fintype.card H-r) :=
      sum_congr rfl fun s hs => by rw [boxcard,(mem_powersetCard.mp hs).2]
    _ = _ := by simp [mul_assoc]
  have notall : (univ.biUnion cover : Finset (H → Q)) ≠ univ := by
    intro hall
    have hd := (card_biUnion_le (s:=univ) (t:=cover)).trans (sum_le_sum fun e _ => covcard e)
    rw [hall,card_univ,Fintype.card_fun] at hd
    exact budget.not_ge hd
  have hex : ∃ f : H → Q, f ∉ univ.biUnion cover := by
    by_contra! hh
    exact notall (eq_univ_iff_forall.mpr hh)
  obtain ⟨f,hf⟩ := hex
  refine ⟨f,fun e => lt_of_not_ge fun hle => hf ?_⟩
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq hle
  refine mem_biUnion.mpr ⟨e,mem_univ _,mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨?_,hc⟩,?_⟩⟩
  · intro i hi;exact (mem_filter.mp (hs hi)).1
  · apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ s
    · simpa [hi] using (mem_filter.mp (hs hi)).2
    · simp [hi]

section Conditioning
variable {H : Type*} [Fintype H] [DecidableEq H] {S : H → Type*} [∀ i, Fintype (S i)]

/-- Sum of independent table weights on the event that each queried table passes
    its own imposed restriction. -/
noncomputable def boxMass (w : ∀ i, S i → ℝ) (s : ∀ i, Finset (S i)) : ℝ :=
  ∑ x ∈ Fintype.piFinset s, ∏ i, w i (x i)

theorem box_factor (w : ∀ i, S i → ℝ) (s : ∀ i, Finset (S i)) :
    boxMass w s = ∏ i, ∑ y ∈ s i, w i y := by
  classical
  let v (i : H) (y : S i) := if y ∈ s i then w i y else 0
  have localEq (i : H) : ∑ y ∈ s i, w i y = ∑ y, v i y := by
    simp [v]
  have eq (x : ∀ i, S i) : (∏ i, v i (x i)) =
      if x ∈ Fintype.piFinset s then ∏ i, w i (x i) else 0 := by
    simp only [v,Fintype.prod_ite_zero,Fintype.mem_piFinset]
  simp_rw [localEq]
  rw [Fintype.prod_sum v]
  simp only [eq, ← sum_filter, boxMass]
  apply sum_congr _ fun _ _ => rfl
  ext x;simp

/-- The local reweighting relevant to the proof: separately condition every table on `good i`.
    The inflation of a box probability only pays factors of two at tables it actually touches. -/
theorem touched_conditioning [∀ i, DecidableEq (S i)] (w : ∀ i, S i → ℝ) (hw : ∀ i y, 0 ≤ w i y)
    (norm : ∀ i, ∑ y, w i y = 1) (good : ∀ i, Finset (S i))
    (mass : ∀ i, 1/2 ≤ ∑ y ∈ good i, w i y)
    (s : ∀ i, Finset (S i)) (t : Finset H) (hs : ∀ i ∉ t, s i = univ) :
    let v (i : H) (y : S i) := (if y ∈ good i then w i y else 0) / ∑ z ∈ good i, w i z
    boxMass v s ≤ 2^t.card * boxMass w s := by
  classical
  let v (i : H) (y : S i) := (if y ∈ good i then w i y else 0) / ∑ z ∈ good i, w i z
  change boxMass v s ≤ _
  let D (i : H) := ∑ y ∈ good i, w i y
  have hpos (i : H) : 0 < D i := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (mass i)
  have hsum (i : H) : ∑ y, v i y = 1 := by
    dsimp only [v];rw [← sum_div];simp [(hpos i).ne',D] at *
  have localBd (i : H) : (∑ y ∈ s i, v i y) ≤ (if i ∈ t then 2 else 1) * (∑ y ∈ s i, w i y) := by
    by_cases hi : i ∈ t
    · simp only [hi,if_true];dsimp [v];rw [← sum_div, div_le_iff₀ (hpos i)]
      have h₁ : ∑ y ∈ s i, (if y ∈ good i then w i y else 0) ≤ ∑ y ∈ s i, w i y :=
        sum_le_sum fun y _ => by split <;> simp_all
      have h₂ : 0 ≤ ∑ y ∈ s i, w i y := sum_nonneg fun y _ => hw _ _
      have h₃ := mul_le_mul_of_nonneg_left (mass i) h₂
      nlinarith
    · simp [hi,hs i hi,hsum,norm]
  rw [box_factor,box_factor]
  calc
    _ ≤ ∏ i, ((if i ∈ t then (2:ℝ) else 1) * ∑ y ∈ s i, w i y) := by
      apply prod_le_prod _ fun i _ => localBd i
      intro i _;apply sum_nonneg;intro y _
      apply div_nonneg _ (hpos i).le
      split <;> simp [hw]
    _ = _ := by rw [prod_mul_distrib,Fintype.prod_ite_mem];simp

end Conditioning
end PrivateSampling138
#print axioms PrivateSampling138.private_key_assignment
#print axioms PrivateSampling138.touched_conditioning
