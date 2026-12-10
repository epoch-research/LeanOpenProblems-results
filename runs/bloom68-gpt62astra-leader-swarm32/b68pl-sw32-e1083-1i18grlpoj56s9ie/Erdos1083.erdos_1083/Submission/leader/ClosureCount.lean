import FormalConjecturesUtil

/-! # A deterministic rich-object bound from finite closure sampling

`HasClosure E U M K D` specifies (i) bounded size-ratio `K` for the closures of arbitrary
subsamples of the label set `U` and (ii) degree bound `D` outside such a closure against
objects in `M` that meet the subsample more than `D` times. No geometric structure,
independence axioms or transitivity of the closure operation is required.
-/

namespace Erdos1083.ClosureCount

open Finset

variable {α β : Type*}

private noncomputable def bit (p : Prop) : ℕ := by
  classical exact if p then 1 else 0

noncomputable def deg (E : α → β → Prop) (U : Finset α) (g : β) : ℕ := by
  classical exact (U.filter fun z ↦ E z g).card

private lemma deg_eq_sum (E : α → β → Prop) (U : Finset α) (g : β) :
    deg E U g = ∑ z ∈ U, bit (E z g) := by
  classical exact card_filter _ _

lemma deg_le_card (E : α → β → Prop) (U : Finset α) (g : β) : deg E U g ≤ U.card := by
  classical exact card_filter_le _ _

noncomputable def excess (E : α → β → Prop) (U : Finset α) (M : Finset β) (cut : ℕ) : ℕ :=
  ∑ g ∈ M, (deg E U g - cut)

/-- A local cover/separation hypothesis, hereditary across restrictions of the set of labels. -/
def HasClosure (E : α → β → Prop) (U : Finset α) (M : Finset β) (K D : ℕ) : Prop := by
  classical exact ∀ A ⊆ U, ∀ S ⊆ A, ∃ B ⊆ A, B.card ≤ K*S.card ∧
    ∀ z ∈ A, z ∉ B → deg (fun (g : β) (w : α) ↦ D < deg E S g ∧ E w g) M z ≤ D

section Partition

variable [DecidableEq α]

private lemma good_inc (E : α → β → Prop) (M : Finset β) (A B S : Finset α) (D : ℕ)
    (hg : ∀ z ∈ A \ B, deg (fun g w ↦ D < deg E S g ∧ E w g) M z ≤ D) :
    (∑ g ∈ M, if D < deg E S g then deg E (A \ B) g else 0) ≤ A.card * D := by
  classical
  calc
    _ = ∑ g ∈ M, ∑ z ∈ A \ B, bit (D < deg E S g ∧ E z g) := by
      apply sum_congr rfl; intro g _
      by_cases h : D < deg E S g
      · simp only [h, if_true, true_and]; exact deg_eq_sum _ _ _
      · simp [h, bit]
    _ = ∑ z ∈ A \ B, ∑ g ∈ M, bit (D < deg E S g ∧ E z g) := sum_comm
    _ ≤ ∑ _z ∈ A \ B, D := sum_le_sum (fun z hz ↦ by rw [← deg_eq_sum (fun g w ↦ D < deg E S g ∧ E w g)]; exact hg z hz)
    _ ≤ A.card * D := by simpa using Nat.mul_le_mul_right D (card_le_card (sdiff_subset (s := A) (t := B)))

private lemma split_deg {E : α → β → Prop} {A B : Finset α} (hB : B ⊆ A) (g : β) :
    deg E A g = deg E (A \ B) g + deg E B g := by
  classical
  simp only [deg_eq_sum]
  rw [← sum_union sdiff_disjoint, sdiff_union_of_subset hB]

set_option linter.style.existsImplication false in
private lemma cover_step {E : α → β → Prop} {A : Finset α} {M : Finset β} {K D b : ℕ}
    (hb : 0 < b) (hle : b ≤ A.card)
    (hc : ∀ S ⊆ A, ∃ B ⊆ A, B.card ≤ K*S.card ∧
       ∀ z ∈ A \ B, deg (fun (g : β) (w : α) ↦ D < deg E S g ∧ E w g) M z ≤ D) :
    ∃ (P : Finpartition A) (B : Finset α → Finset α), P.parts.card = b ∧
       (∀ S ∈ P.parts, B S ⊆ A ∧ (B S).card ≤ K * (A.card / b + 1)) ∧
       excess E A M (b*D) ≤ b * A.card * D + ∑ S ∈ P.parts, excess E (B S) M (b*D) := by
  classical
  obtain ⟨P, hs, hp⟩ := Finpartition.exists_equipartition_card_eq A hb.ne' hle
  have hc' : ∀ S, ∃ B : Finset α, S ∈ P.parts → B ⊆ A ∧ B.card ≤ K*S.card ∧
      ∀ z ∈ A \ B, deg (fun (g : β) (w : α) ↦ D < deg E S g ∧ E w g) M z ≤ D := by
    intro S; by_cases hS : S ∈ P.parts
    · obtain ⟨B, h1,h2,h3⟩ := hc S (P.subset hS)
      exact ⟨B, fun _ ↦ ⟨h1,h2,h3⟩⟩
    · exact ⟨∅, fun h ↦ (hS h).elim⟩
  choose B hB using hc'
  refine ⟨P,B,hp,fun S hS ↦ ⟨(hB S hS).1,(hB S hS).2.1.trans (Nat.mul_le_mul_left K (by
    simpa [hp] using hs.card_part_le_average_add_one hS))⟩,?_⟩
  have obj (g : β) : deg E A g - b*D ≤ ∑ S ∈ P.parts,
      ((if D < deg E S g then deg E (A \ B S) g else 0) + (deg E (B S) g - b*D)) := by
    by_cases hdeg : b*D < deg E A g
    · have hex : ∃ S ∈ P.parts, D < deg E S g := by
        by_contra! h
        have v : ∑ S ∈ P.parts, deg E S g ≤ ∑ _S ∈ P.parts, D := sum_le_sum h
        have v' : deg E A g = ∑ S ∈ P.parts, deg E S g := by
          simp only [deg_eq_sum]; simpa only [P.biUnion_parts, id_eq] using
            (sum_biUnion (f := fun z ↦ bit (E z g)) P.supIndep.pairwiseDisjoint)
        rw [← v'] at v
        simp [hp] at v; omega
      obtain ⟨S,hS,hD⟩ := hex
      calc
        _ ≤ (if D < deg E S g then deg E (A \ B S) g else 0) + (deg E (B S) g - b*D) := by
          rw [if_pos hD]; have := split_deg (E := E) (hB S hS).1 g; omega
        _ ≤ _ := single_le_sum_of_canonicallyOrdered (f := fun S ↦
          (if D < deg E S g then deg E (A \ B S) g else 0) + (deg E (B S) g - b * D)) hS
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hdeg)]
  calc
    _ ≤ _ := sum_le_sum (fun g (_ : g ∈ M) ↦ obj g)
    _ = ∑ S ∈ P.parts, ((∑ g ∈ M, if D < deg E S g then deg E (A \ B S) g else 0) +
        excess E (B S) M (b*D)) := by rw [sum_comm]; simp [excess,sum_add_distrib]
    _ ≤ ∑ S ∈ P.parts, (A.card * D + excess E (B S) M (b*D)) := by
      apply sum_le_sum; intro S hS
      exact Nat.add_le_add_right (good_inc E M A (B S) S D (hB S hS).2.2) _
    _ = _ := by rw [sum_add_distrib]; simp [hp, Nat.mul_assoc]

end Partition

/-- Parameter-explicit excess bound. `b` is the (constant) number of blocks per split. -/
theorem bound_explicit {E : α → β → Prop} {U : Finset α} {M : Finset β} {K D b : ℕ}
    {ε : ℝ} (hε : 0 < ε) (hD : 0 < D) (hb : 2*K < b)
    (hs : (b : ℝ) * ((2 * (K:ℝ))/(b:ℝ))^(1+ε) ≤ 1/2)
    (hc : HasClosure E U M K D) :
    (excess E U M (b*D) : ℝ) ≤ 2*(b:ℝ)*D*(U.card : ℝ)^(1+ε) := by
  classical
  have hb0 : 0 < b := by omega
  have hb0' : (0:ℝ) < b := by exact_mod_cast hb0
  have hK := (show (0:ℝ) ≤ K by positivity)
  have aux (m : ℕ) : ∀ A : Finset α, A ⊆ U → A.card = m →
      (excess E A M (b*D) : ℝ) ≤ 2*(b:ℝ)*D*(m:ℝ)^(1+ε) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hA hm
      by_cases small : m ≤ b*D
      · have hz : excess E A M (b*D) = 0 := sum_eq_zero fun g _ ↦
          Nat.sub_eq_zero_of_le ((deg_le_card E A g).trans (hm ▸ small))
        rw [hz, Nat.cast_zero]; positivity
      have hm0 : 0 < m := by omega
      have hbm : b ≤ m := by have := Nat.mul_le_mul_left b (show 1 ≤ D by omega); omega
      obtain ⟨P,B,hP,hB,hrec⟩ := cover_step (E := E) (M := M) (K := K) (D := D) hb0 (hm ▸ hbm) (by
        intro S hS; obtain ⟨B,h1,h2,h3⟩ := hc A hA S hS
        exact ⟨B,h1,h2,fun z hz ↦ h3 z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2⟩)
      let ρ : ℝ := 2 * (K:ℝ) / b
      have hr0 : 0 ≤ ρ := by dsimp [ρ]; positivity
      have hr1 : ρ < 1 := (div_lt_one hb0').2 (by exact_mod_cast hb)
      have hmb : (m/b : ℕ)*b ≤ m := Nat.div_mul_le_self ..
      have hmb' : ((m/b : ℕ):ℝ) * (b:ℝ) ≤ (m:ℝ) := by exact_mod_cast hmb
      have hmb'' : ((m/b : ℕ):ℝ) ≤ (m:ℝ)/(b:ℝ) := (le_div_iff₀ hb0').2 hmb'
      have hbml : (1:ℝ) ≤ (m:ℝ)/b := (one_le_div hb0').2 (by exact_mod_cast hbm)
      have sc (S) (hS : S ∈ P.parts) : ((B S).card:ℝ) ≤ (m:ℝ)*ρ := by
        have t := (hB S hS).2
        rw [hm] at t
        have tr : ((B S).card:ℝ) ≤ (K:ℝ)*(((m/b:ℕ):ℝ)+1) := by exact_mod_cast t
        calc
          _ ≤ _ := tr
          _ ≤ (K:ℝ)*((m:ℝ)/b + (m:ℝ)/b) := by gcongr
          _ = _ := by dsimp [ρ]; ring
      have hpos : (0:ℝ) < m := by exact_mod_cast hm0
      have step S (hS : S ∈ P.parts) : (excess E (B S) M (b*D):ℝ) ≤
          2*(b:ℝ)*D*((m:ℝ)*ρ)^(1+ε) := by
        have v := sc S hS
        have v' : ((B S).card:ℝ) < (m:ℝ) := lt_of_le_of_lt v (by simpa using mul_lt_mul_of_pos_left hr1 hpos)
        have vs : (B S).card < m := by exact_mod_cast v'
        exact (ih _ vs _ ((hB S hS).1.trans hA) rfl).trans (by gcongr)
      have srec : (excess E A M (b*D):ℝ) ≤ (b:ℝ)*m*D +
          ∑ S ∈ P.parts, (excess E (B S) M (b*D) : ℝ) := by
        rw [hm] at hrec; exact_mod_cast hrec
      have hemi : (m:ℝ) ≤ (m:ℝ)^(1+ε) := by
        calc _ = (m:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
             _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm0) (by linarith)
      calc
        _ ≤ _ := srec
        _ ≤ (b:ℝ)*m*D + ∑ _S ∈ P.parts, 2*(b:ℝ)*D*((m:ℝ)*ρ)^(1+ε) := add_le_add_right (sum_le_sum step) _
        _ = (b:ℝ)*m*D + (2*(b:ℝ)*D*(m:ℝ)^(1+ε))*((b:ℝ)*ρ^(1+ε)) := by
          rw [sum_const, hP, nsmul_eq_mul, Real.mul_rpow hpos.le hr0]; ring
        _ ≤ (b:ℝ)*(m:ℝ)^(1+ε)*D + (2*(b:ℝ)*D*(m:ℝ)^(1+ε))*(1/2) := by gcongr
        _ = _ := by ring
  exact aux _ U Subset.rfl rfl

open Filter

/-- A constant block count depending only on the cardinal growth constant and the power loss. -/
theorem exists_blockCount (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 2*K < b ∧
      (b : ℝ) * ((2 * (K:ℝ))/(b:ℝ))^(1+ε) ≤ 1/2 := by
  let t : ℝ := 2 * (2 * (K:ℝ))^(1+ε)
  have h : ∀ᶠ b : ℕ in atTop, t ≤ (b:ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop t
  obtain ⟨b,hb,h'⟩ := ((eventually_gt_atTop (2*K)).and h).exists
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbε := Real.rpow_pos_of_pos hb0 ε
  refine ⟨b,hb,?_⟩
  rw [Real.div_rpow (by positivity) hb0.le, Real.rpow_add hb0 1 ε, Real.rpow_one]
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
  dsimp [t] at h'
  field_simp
  nlinarith

/-- Incidence mass above the specified strict richness threshold. -/
noncomputable def tail (E : α → β → Prop) (U : Finset α) (M : Finset β) (cut : ℕ) : ℕ := by
  classical exact ∑ g ∈ M.filter (fun g ↦ cut < deg E U g), deg E U g

lemma tail_le_twice_excess (E : α → β → Prop) (U : Finset α) (M : Finset β) (cut : ℕ) :
    tail E U M (2*cut) ≤ 2*excess E U M cut := by
  classical
  calc
    _ ≤ ∑ g ∈ M.filter (fun g ↦ 2*cut < deg E U g), 2*(deg E U g - cut) := by
      apply sum_le_sum; intro g hg; have := (mem_filter.mp hg).2; omega
    _ ≤ ∑ g ∈ M, 2*(deg E U g - cut) := sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := (mul_sum ..).symm

/-- Given bounded growth `K` and loss `ε`, if the closure-separation hypothesis holds with
geometric degree `D`, all incidences above a constant times this degree sum to at most
`C * D * |U|^(1+ε)`. The constants are uniform in the relation and both finite sets. -/
theorem bound_tail (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, 2*K < b ∧ ∀ (E : α → β → Prop) (U : Finset α) (M : Finset β) (D : ℕ),
      0 < D → HasClosure E U M K D →
      (tail E U M (2*b*D) : ℝ) ≤ 4*(b:ℝ)*D*(U.card : ℝ)^(1+ε) := by
  classical
  obtain ⟨b,hb,hs⟩ := exists_blockCount K hε
  refine ⟨b,hb,?_⟩
  intro E U M D hD hc
  have hr : (tail E U M (2*(b*D)) : ℝ) ≤ (2:ℝ)*excess E U M (b*D) := by
    exact_mod_cast tail_le_twice_excess E U M (b*D)
  rw [Nat.mul_assoc]
  exact hr.trans <| by nlinarith only [bound_explicit hε hD hb hs hc]

end Erdos1083.ClosureCount
