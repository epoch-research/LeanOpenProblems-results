import Submission.AgentF_Barrier

/-!
# Shared short-difference capacity for many fibers

Within disjoint fibers of a Sidon set, every positive difference occurs at
most once globally. If all those differences are confined to one set `D`,
then their combined number is at most `|D|`. Cauchy--Schwarz gives the
sharp-order bound `K² ≤ T (K + 2 |D|)` for `T` fibers containing `K`
points. In particular, a common protection modulus `g` reduces the budget
to `floor(M/g)` differences of size at most `M`.

This is a restricted-design obstruction, not an upper bound for arbitrary
Sidon sets or a disproof of Erdős 39.
-/

namespace AgentF

/-- The positive differences realized within a finite block. -/
def positiveDiff (B : Finset ℕ) : Finset ℕ :=
  ((B.product B).filter fun ab => ab.1 < ab.2).image fun ab => ab.2 - ab.1

lemma positiveDiff_card {B : Finset ℕ} (hSid : IsSidon (B : Set ℕ)) :
    (positiveDiff B).card = B.card.choose 2 := by
  unfold positiveDiff
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_product_filter_lt
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd hdiff
    obtain ⟨habB, halt⟩ := Finset.mem_filter.mp hab
    obtain ⟨hcdB, hclt⟩ := Finset.mem_filter.mp hcd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habB
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcdB
    change b - a = d - c at hdiff
    have heq : b + c = d + a := by omega
    have h := hSid b hb d hd c hc a ha heq
    rcases h with ⟨hbd, hca⟩ | ⟨hba, _⟩
    · exact Prod.ext hca.symm hbd
    · omega

lemma positiveDiff_disjoint {A B : Finset ℕ} (hdis : Disjoint A B)
    (hSid : IsSidon ((A ∪ B : Finset ℕ) : Set ℕ)) :
    Disjoint (positiveDiff A) (positiveDiff B) := by
  apply Finset.disjoint_left.mpr
  intro z hzA hzB
  obtain ⟨⟨a,b⟩, hab, hz⟩ := Finset.mem_image.mp hzA
  obtain ⟨⟨c,d⟩, hcd, hz'⟩ := Finset.mem_image.mp hzB
  obtain ⟨habA, halt⟩ := Finset.mem_filter.mp hab
  obtain ⟨hcdB, hclt⟩ := Finset.mem_filter.mp hcd
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp habA
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcdB
  have heq : b + c = d + a := by omega
  have hh := hSid b (Finset.mem_union_left _ hb) d (Finset.mem_union_right _ hd)
    c (Finset.mem_union_right _ hc) a (Finset.mem_union_left _ ha) heq
  rcases hh with ⟨hbd, hca⟩ | ⟨hba, _⟩
  · have haB : a ∈ B := hca ▸ hc
    exact (Finset.disjoint_left.mp hdis ha) haB
  · omega

/-- Shared difference budget for any finite family of disjoint blocks. -/
theorem common_difference_budget {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → Finset ℕ) (D : Finset ℕ)
    (hdis : (I : Set ι).PairwiseDisjoint B)
    (hSid : IsSidon ((I.biUnion B : Finset ℕ) : Set ℕ))
    (hD : ∀ i ∈ I, ∀ a ∈ B i, ∀ b ∈ B i, a < b → b - a ∈ D) :
    ∑ i ∈ I, (B i).card.choose 2 ≤ D.card := by
  have hsub (i : ι) (hi : i ∈ I) : B i ⊆ I.biUnion B := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  have hsid (i : ι) (hi : i ∈ I) : IsSidon (B i : Set ℕ) :=
    Set.IsSidon.subset hSid (hsub i hi)
  have hpair : (I : Set ι).PairwiseDisjoint (fun i => positiveDiff (B i)) := by
    intro i hi j hj hij
    have hs : IsSidon ((B i ∪ B j : Finset ℕ) : Set ℕ) := by
      apply Set.IsSidon.subset hSid
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hsub i hi hx
      · exact hsub j hj hx
    exact positiveDiff_disjoint (hdis hi hj hij) hs
  have hunion : I.biUnion (fun i => positiveDiff (B i)) ⊆ D := by
    apply Finset.biUnion_subset.mpr
    intro i hi z hz
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨habB, halt⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habB
    exact hD i hi a ha b hb halt
  have hc : (I.biUnion (fun i => positiveDiff (B i))).card ≤ D.card :=
    Finset.card_le_card hunion
  rw [Finset.card_biUnion hpair] at hc
  have hsum : (∑ i ∈ I, (positiveDiff (B i)).card) =
      ∑ i ∈ I, (B i).card.choose 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact positiveDiff_card (hsid i hi)
  rwa [hsum] at hc

#print axioms common_difference_budget


/-- Shared difference capacity plus Cauchy--Schwarz: `K² ≤ T(K+2|D|)`. -/
theorem common_difference_capacity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → Finset ℕ) (D : Finset ℕ)
    (hdis : (I : Set ι).PairwiseDisjoint B)
    (hSid : IsSidon ((I.biUnion B : Finset ℕ) : Set ℕ))
    (hD : ∀ i ∈ I, ∀ a ∈ B i, ∀ b ∈ B i, a < b → b - a ∈ D) :
    (∑ i ∈ I, (B i).card) ^ 2 ≤
      I.card * ((∑ i ∈ I, (B i).card) + 2 * D.card) := by
  let K := ∑ i ∈ I, (B i).card
  let P := ∑ i ∈ I, (B i).card.choose 2
  have hP : P ≤ D.card := common_difference_budget I B D hdis hSid hD
  have hpair : (P : ℝ) ≤ D.card := by exact_mod_cast hP
  have hidentity (i : ι) : ((B i).card : ℝ) ^ 2 =
      (B i).card + 2 * ((B i).card.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two]
    ring
  have hsum : (∑ i ∈ I, ((B i).card : ℝ) ^ 2) = (K : ℝ) + 2 * (P : ℝ) := by
    calc
      _ = ∑ i ∈ I, (((B i).card : ℝ) + 2 * ((B i).card.choose 2 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hidentity i
      _ = (K : ℝ) + 2 * (P : ℝ) := by
        simp [K, P, Finset.sum_add_distrib, Finset.mul_sum]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ))
    (fun i => ((B i).card : ℝ))
  have hc' : (K : ℝ) ^ 2 ≤ (I.card : ℝ) *
      ∑ i ∈ I, ((B i).card : ℝ) ^ 2 := by
    simpa [K] using hc
  have hresult : (K : ℝ) ^ 2 ≤ (I.card : ℝ) * ((K : ℝ) + 2 * D.card) := by
    rw [hsum] at hc'
    exact hc'.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  exact_mod_cast hresult


/-- The positive multiples of `g` that fit into a width `M`. -/
def shortMultiples (g M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun d => g ∣ d

lemma shortMultiples_card_le (g M : ℕ) (hg : 0 < g) :
    (shortMultiples g M).card ≤ M / g := by
  have hmap : Set.MapsTo (fun d : ℕ => d / g)
      (shortMultiples g M : Set ℕ) (Finset.Icc 1 (M / g)) := by
    intro d hd
    obtain ⟨hdI, hdiv⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdpos, hdM⟩ := Finset.mem_Icc.mp hdI
    have hgd : g ≤ d := Nat.le_of_dvd (by omega) hdiv
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hgd hg, Nat.div_le_div_right hdM⟩
  have hinj : Set.InjOn (fun d : ℕ => d / g) (shortMultiples g M : Set ℕ) := by
    intro x hx y hy heq
    have hxdvd := (Finset.mem_filter.mp hx).2
    have hydvd := (Finset.mem_filter.mp hy).2
    calc
      x = x / g * g := (Nat.div_mul_cancel hxdvd).symm
      _ = y / g * g := congrArg (fun q => q * g) heq
      _ = y := Nat.div_mul_cancel hydvd
  have hc := Finset.card_le_card_of_injOn (fun d : ℕ => d / g) hmap hinj
  simpa [Nat.card_Icc] using hc

/-- If all within-fiber differences are multiples of one modulus `g` and
at most `M`, their shared capacity is at most `floor(M/g)`. -/
theorem common_modulus_difference_capacity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → Finset ℕ) {M g : ℕ} (hg : 0 < g)
    (hdis : (I : Set ι).PairwiseDisjoint B)
    (hSid : IsSidon ((I.biUnion B : Finset ℕ) : Set ℕ))
    (hdiam : ∀ i ∈ I, ∀ a ∈ B i, ∀ b ∈ B i, a < b → b - a ≤ M)
    (hmod : ∀ i ∈ I, ∀ a ∈ B i, ∀ b ∈ B i, a < b → g ∣ b - a) :
    (∑ i ∈ I, (B i).card) ^ 2 ≤
      I.card * ((∑ i ∈ I, (B i).card) + 2 * (M / g)) := by
  let D := shortMultiples g M
  have hD : ∀ i ∈ I, ∀ a ∈ B i, ∀ b ∈ B i, a < b → b - a ∈ D := by
    intro i hi a ha b hb hab
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, hdiam i hi a ha b hb hab⟩,
      hmod i hi a ha b hb hab⟩
  have hcap := common_difference_capacity I B D hdis hSid hD
  have hc : D.card ≤ M / g := shortMultiples_card_le g M hg
  calc
    (∑ i ∈ I, (B i).card) ^ 2 ≤
        I.card * ((∑ i ∈ I, (B i).card) + 2 * D.card) := hcap
    _ ≤ I.card * ((∑ i ∈ I, (B i).card) + 2 * (M / g)) := by
      apply Nat.mul_le_mul_left
      omega

#print axioms shortMultiples_card_le
#print axioms common_modulus_difference_capacity

#print axioms common_difference_capacity

end AgentF
