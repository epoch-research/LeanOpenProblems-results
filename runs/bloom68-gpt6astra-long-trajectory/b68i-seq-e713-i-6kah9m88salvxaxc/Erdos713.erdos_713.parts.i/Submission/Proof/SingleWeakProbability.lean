import Submission.Proof.SingleWeakList

/-! Unconditional coordinate laws and collision loss for redundant lists. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype Classical.propDecidable
variable {V : Type*} [Fintype V]

lemma prob_exists_le {Ω α : Type*} [Fintype Ω] [Fintype α] (μ : FiniteLaw Ω) (I : Finset α) (P : α → Ω → Prop) :
    μ.prob (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, μ.prob (P i) := by
  simp only [FiniteLaw.prob]
  rw [← FiniteLaw.expect_sum]
  apply μ.expect_mono
  intro ω
  by_cases h : ∃ i ∈ I, P i ω
  · obtain ⟨i,hi,hp⟩ := h
    rw [if_pos ⟨i,hi,hp⟩]
    exact (show (1 : ℝ) ≤ if P i ω then 1 else 0 by simp [hp]).trans
      (single_le_sum (f := fun j => if P j ω then (1 : ℝ) else 0) (fun j _ => by split_ifs <;> norm_num) hi)
  · simp only [if_neg h]
    exact sum_nonneg (fun j _ => by split_ifs <;> norm_num)

lemma fiber_card_sum {α β : Type*} [Fintype β] (S : Finset α) (g : α → β) :
    ∑ b : β, (S.filter fun z => g z = b).card = S.card := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp

lemma neighbor_sub_probability (K : SimpleGraph V) (p : V) (S : Finset V)
    (hS : S ⊆ K.neighborFinset p) (hp : 0 < K.degree p) :
    (neighborLaw K p).prob (fun z => z ∈ S) = (S.card : ℝ)/K.degree p := by
  have hN : (K.neighborFinset p).Nonempty := by simpa only [← card_pos,K.card_neighborFinset_eq_degree] using hp
  rw [neighborLaw,dif_pos hN,FiniteLaw.uniform_prob]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hS,K.card_neighborFinset_eq_degree]

lemma list_coordinate_prob (K : SimpleGraph V) (p z : V) (i : Fin middleCount)
    (hz : z ∈ K.neighborFinset p) :
    (listLaw K).prob (fun B => B (p,i) = z) = 1/(K.degree p : ℝ) := by
  have hp : 0 < K.degree p := by
    rw [← K.card_neighborFinset_eq_degree]
    exact card_pos.2 ⟨z,hz⟩
  have hS : ({z} : Finset V) ⊆ K.neighborFinset p := singleton_subset_iff.2 hz
  change (FiniteLaw.independent (fun j : V × Fin middleCount => neighborLaw K j.1)).prob _ = _
  apply (FiniteLaw.independent_one (fun j : V × Fin middleCount => neighborLaw K j.1) (p,i) (fun x => x=z)).trans
  simpa only [mem_singleton,card_singleton,Nat.cast_one] using neighbor_sub_probability K p {z} hS hp

/-- Distinct physical anchors give genuinely independent first coordinates. -/
lemma list_two_coordinates (K : SimpleGraph V) (p p' z z' : V) (hne : p ≠ p')
    (hz : z ∈ K.neighborFinset p) (hz' : z' ∈ K.neighborFinset p') :
    (listLaw K).prob (fun B => firstMiddle B p = z ∧ firstMiddle B p' = z') =
      (1/(K.degree p : ℝ))*(1/(K.degree p' : ℝ)) := by
  have hidx : (p,(0 : Fin middleCount)) ≠ (p',0) := fun h => hne (congrArg Prod.fst h)
  have he := FiniteLaw.independent_two (fun j : V × Fin middleCount => neighborLaw K j.1)
    (p,0) (p',0) hidx (fun x => x=z) (fun x => x=z')
  have h1 := list_coordinate_prob K p z 0 hz
  have h2 := list_coordinate_prob K p' z' 0 hz'
  have he1 := FiniteLaw.independent_one (fun j : V × Fin middleCount => neighborLaw K j.1) (p,0) (fun x => x=z)
  have he2 := FiniteLaw.independent_one (fun j : V × Fin middleCount => neighborLaw K j.1) (p',0) (fun x => x=z')
  have h1' := he1.symm.trans h1
  have h2' := he2.symm.trans h2
  simpa only [listLaw,firstMiddle,h1',h2'] using he

noncomputable def canonicalFiber (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A b : V) :=
  (possibleMiddles G K C H role p A).filter fun z => canonicalCenter G K C H role p A z = b

lemma canonicalFiber_cap (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (p A b : V) : (canonicalFiber G K C H role p A b).card ≤ H := by
  let S := canonicalFiber G K C H role p A b
  have info (z : V) (hz : z ∈ S) : Cell G K C H p A b z := by
    obtain ⟨hz,hb⟩ := mem_filter.1 hz
    have hi := (mem_centers G K C H role (fun _ => z) p A _).1 (canonical_mem G K C H role p A z hz)
    simpa only [hb] using hi.1
  by_cases he : S.Nonempty
  · obtain ⟨z,hz⟩ := he
    apply (card_le_card (show S ⊆ G.neighborFinset p ∩ G.neighborFinset b from ?_)).trans (info z hz).2.2.2.2.2.2.1
    intro z hz
    have h := info z hz
    exact mem_inter.2 ⟨by simpa using hKG h.2.2.2.1,by simpa using hKG h.2.2.2.2.2.1⟩
  · change S.card ≤ H
    rw [not_nonempty_iff_eq_empty.1 he]; simp

lemma repetition_probability (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (p A : V) (i j : Fin middleCount) (hij : i ≠ j)
    {m : ℝ} (hm : 0 < m) (hmin : m ≤ K.degree p) :
    (listLaw K).prob (fun B => B (p,i) ∈ possibleMiddles G K C H role p A ∧
      B (p,j) ∈ possibleMiddles G K C H role p A ∧
      canonicalCenter G K C H role p A (B (p,i)) = canonicalCenter G K C H role p A (B (p,j))) ≤ H/m := by
  let S := possibleMiddles G K C H role p A
  let F := canonicalFiber G K C H role p A
  let d : ℝ := K.degree p
  have hd : 0 < d := hm.trans_le hmin
  have hp : 0 < K.degree p := by
    change (0 : ℝ) < K.degree p at hd
    exact_mod_cast hd
  let μ := listLaw K
  have hsub : μ.prob (fun B => B (p,i) ∈ S ∧ B (p,j) ∈ S ∧
      canonicalCenter G K C H role p A (B (p,i)) = canonicalCenter G K C H role p A (B (p,j))) ≤
      ∑ b : V, μ.prob (fun B => B (p,i) ∈ F b ∧ B (p,j) ∈ F b) := by
    apply le_trans (μ.prob_mono (Q := fun B => ∃ b ∈ (univ : Finset V), B (p,i) ∈ F b ∧ B (p,j) ∈ F b) ?_)
      (prob_exists_le μ univ _)
    intro B h
    exact ⟨_,mem_univ _,mem_filter.2 ⟨h.1,rfl⟩,mem_filter.2 ⟨h.2.1,h.2.2.symm⟩⟩
  have hfprob (b : V) : (neighborLaw K p).prob (fun z => z ∈ F b) = ((F b).card : ℝ)/d :=
    neighbor_sub_probability K p (F b) ((filter_subset _ _).trans (possibleMiddles_subset G K C H role p A)) hp
  have hprob (b : V) : μ.prob (fun B => B (p,i) ∈ F b ∧ B (p,j) ∈ F b) = (((F b).card : ℝ)/d)^2 := by
    have hidx : (p,i) ≠ (p,j) := fun h => hij (congrArg Prod.snd h)
    have hh := FiniteLaw.independent_two (fun k : V × Fin middleCount => neighborLaw K k.1)
      (p,i) (p,j) hidx (fun z => z ∈ F b) (fun z => z ∈ F b)
    simpa only [μ,listLaw,hfprob,pow_two] using hh
  have hsum : ∑ b : V, ((F b).card : ℝ) = S.card := by
    exact_mod_cast fiber_card_sum S (canonicalCenter G K C H role p A)
  have hSc : (S.card : ℝ) ≤ d := by
    change ((possibleMiddles G K C H role p A).card : ℝ) ≤ K.degree p
    exact_mod_cast (card_le_card (possibleMiddles_subset G K C H role p A)).trans_eq (K.card_neighborFinset_eq_degree p)
  calc
    _ ≤ ∑ b : V, (((F b).card : ℝ)/d)^2 := by simpa only [hprob] using hsub
    _ ≤ ∑ b : V, (H/d)*((F b).card/d) := by
      apply sum_le_sum
      intro b _
      have hc : ((F b).card : ℝ) ≤ H := by exact_mod_cast canonicalFiber_cap G K hKG C H role p A b
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hd.le) (by positivity)
    _ = (H/d)*(S.card/d) := by rw [← mul_sum,← sum_div,hsum]
    _ ≤ H/d := by
      have hh : (S.card : ℝ)/d ≤ 1 := (div_le_one hd).2 hSc
      simpa using mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ H/d by positivity)
    _ ≤ H/m := div_le_div₀ (Nat.cast_nonneg _) le_rfl hm hmin

/-- Safe t² union bound; the constant is fixed before u and n. -/
lemma raw_probability_le_good_add (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (p A : V) {m : ℝ} (hm : 0 < m) (hmin : m ≤ K.degree p) :
    (listLaw K).prob (fun B => RawIncidence G K C H role B p A) ≤
      (listLaw K).prob (fun B => GoodIncidence G K C H role B p A) + (middleCount : ℝ)^2*H/m := by
  let μ := listLaw K
  let Bad (ij : Fin middleCount × Fin middleCount) (B : Lists V) := ij.1 ≠ ij.2 ∧
    B (p,ij.1) ∈ possibleMiddles G K C H role p A ∧ B (p,ij.2) ∈ possibleMiddles G K C H role p A ∧
    canonicalCenter G K C H role p A (B (p,ij.1)) = canonicalCenter G K C H role p A (B (p,ij.2))
  have hpair (ij : Fin middleCount × Fin middleCount) : μ.prob (Bad ij) ≤ H/m := by
    by_cases hij : ij.1 = ij.2
    · have he : μ.prob (Bad ij) = 0 := by simp [FiniteLaw.prob,Bad,hij]
      rw [he]; positivity
    · exact (μ.prob_mono (fun _ h => h.2)).trans (repetition_probability G K hKG C H role p A ij.1 ij.2 hij hm hmin)
  let Raw := fun B => RawIncidence G K C H role B p A
  let Inj := fun (B : Lists V) => Function.Injective (fun i => canonicalCenter G K C H role p A (B (p,i)))
  have hbad : μ.prob (fun B => Raw B ∧ ¬ Inj B) ≤ (middleCount : ℝ)^2*H/m := by
    have hsub : μ.prob (fun B => Raw B ∧ ¬ Inj B) ≤
        μ.prob (fun B => ∃ ij ∈ (univ : Finset (Fin middleCount × Fin middleCount)), Bad ij B) := by
      apply μ.prob_mono
      intro B h
      by_contra hn
      apply h.2
      intro i j he
      by_contra hne
      exact hn ⟨(i,j),mem_univ _,hne,h.1 i,h.1 j,he⟩
    have hh := hsub.trans (prob_exists_le μ univ Bad)
    have hc := sum_le_sum (s := (univ : Finset (Fin middleCount × Fin middleCount))) (fun ij _ => hpair ij)
    calc
      _ ≤ ∑ ij : Fin middleCount × Fin middleCount, μ.prob (Bad ij) := hh
      _ ≤ ∑ _ij : Fin middleCount × Fin middleCount, (H : ℝ)/m := hc
      _ = _ := by simp [pow_two]; ring
  have he := μ.prob_complement_inside Raw (fun B => ¬ Inj B)
  simp only [not_not] at he
  change μ.prob (fun B => GoodIncidence G K C H role B p A) = μ.prob Raw - _ at he
  linarith

end SingleWeak
