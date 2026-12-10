import Submission.Proof.SingleWeakProbability

/-! Physical collision moments. The two caps play different roles:
J ≤ C²n² and sum r² ≤ HJ, while sum M_b² ≤ C² n M⁴. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype
variable {V : Type*} [Fintype V]

lemma sum_reverse_three {α : Type*} [Fintype α] (f : α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ b, ∑ a, f a b c := by
  calc
    _ = ∑ b, ∑ a, ∑ c, f a b c := sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

lemma sum_reverse_four {α : Type*} [Fintype α] (f : α → α → α → α → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  calc
    _ = ∑ a, ∑ d, ∑ c, ∑ b, f a b c d := sum_congr rfl (fun _ _ => sum_reverse_three _)
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d := sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))

lemma card_as_sum (S : Finset V) : (S.card : ℝ) = ∑ x : V, if x ∈ S then 1 else 0 := by simp

noncomputable def cellPorts (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V) : Finset V :=
  univ.filter fun A => b ∈ centers G K C H role (fun _ => z) p A

lemma mem_cellPorts (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z A : V) :
    A ∈ cellPorts G K C H role p b z ↔ b ∈ centers G K C H role (fun _ => z) p A := by simp [cellPorts]

lemma cellPorts_cap (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4) (p b z : V) :
    (cellPorts G K C H role p b z).card ≤ H := center_port_cap G K hKG C H role (fun _ => z) p b

noncomputable def cellDegree (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V) : ℝ :=
  (cellPorts G K C H role p b z).card
noncomputable def centerLoad (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (b : V) : ℝ :=
  ∑ p : V, ∑ z : V, cellDegree G K C H role p b z
noncomputable def totalCells (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) : ℝ :=
  ∑ b : V, centerLoad G K C H role b

lemma cellDegree_sum (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V) :
    cellDegree G K C H role p b z = ∑ A : V, if b ∈ centers G K C H role (fun _ => z) p A then 1 else 0 := by
  simp [cellDegree,cellPorts]

lemma root_pair_cells_bound (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4) (A z : V) :
    (∑ p : V, ((centers G K C H role (fun _ => z) p A).card : ℝ)) ≤ (C : ℝ)^2 := by
  let F := univ.filter fun pb : V × V => pb.2 ∈ centers G K C H role (fun _ => z) pb.1 A
  have he : (∑ p : V, ((centers G K C H role (fun _ => z) p A).card : ℝ)) = F.card := by
    rw [card_as_sum F]
    simp only [F,mem_filter,mem_univ,true_and,Fintype.sum_prod_type]
    exact sum_congr rfl (fun p _ => card_as_sum (centers G K C H role (fun _ => z) p A))
  rw [he]
  by_cases hthin : codeg G A z ≤ C
  · have hsub : F ⊆ (G.neighborFinset A ∩ G.neighborFinset z) ×ˢ (G.neighborFinset A ∩ G.neighborFinset z) := by
      intro pb hpb
      have hi := ((mem_centers G K C H role (fun _ => z) _ _ _).1 (mem_filter.1 hpb).2).1
      exact mem_product.2 ⟨mem_inter.2 ⟨by simpa using (hKG hi.2.2.1).symm,
        by simpa using (hKG hi.2.2.2.1).symm⟩,
        mem_inter.2 ⟨by simpa using (hKG hi.2.2.2.2.1).symm,
          by simpa using (hKG hi.2.2.2.2.2.1).symm⟩⟩
    have hc : F.card ≤ C^2 := by
      have hh := card_le_card hsub
      rw [card_product] at hh
      exact hh.trans (by simpa only [pow_two,codeg] using Nat.mul_le_mul hthin hthin)
    exact_mod_cast hc
  · have hF : F = ∅ := by
      apply not_nonempty_iff_eq_empty.1
      rintro ⟨pb,hpb⟩
      exact hthin (((mem_centers G K C H role (fun _ => z) _ _ _).1 (mem_filter.1 hpb).2).1.2.2.2.2.2.2.2)
    rw [hF]; simp

/-- Actual root-pair counting: at most C² ordered choices of p,b. -/
theorem totalCells_le (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4) :
    totalCells G K C H role ≤ (C : ℝ)^2*(Fintype.card V : ℝ)^2 := by
  have he : totalCells G K C H role =
      ∑ A : V, ∑ z : V, ∑ p : V, ((centers G K C H role (fun _ => z) p A).card : ℝ) := by
    unfold totalCells centerLoad
    simp_rw [cellDegree_sum,card_as_sum]
    exact sum_reverse_four _
  rw [he]
  calc
    _ ≤ ∑ _A : V, ∑ _z : V, (C : ℝ)^2 := sum_le_sum (fun A _ => sum_le_sum (fun z _ => root_pair_cells_bound G K hKG C H role A z))
    _ = _ := by simp; ring

lemma center_pair_anchors_bound (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (b A z : V) :
    (univ.filter fun p => b ∈ centers G K C H role (fun _ => z) p A).card ≤ C := by
  let F := univ.filter fun p => b ∈ centers G K C H role (fun _ => z) p A
  by_cases hF : F.Nonempty
  · obtain ⟨p,hp⟩ := hF
    have hthin := ((mem_centers G K C H role (fun _ => z) _ _ _).1 (mem_filter.1 hp).2).1.2.2.2.2.2.2.2
    apply (card_le_card (show F ⊆ G.neighborFinset A ∩ G.neighborFinset z from ?_)).trans hthin
    intro q hq
    have hi := ((mem_centers G K C H role (fun _ => z) _ _ _).1 (mem_filter.1 hq).2).1
    exact mem_inter.2 ⟨by simpa using (hKG hi.2.2.1).symm,by simpa using (hKG hi.2.2.2.1).symm⟩
  · change F.card ≤ C
    rw [not_nonempty_iff_eq_empty.1 hF]; simp

/-- Fixed-center load counts its two physical root neighbors first. -/
theorem centerLoad_le (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4) (b : V) :
    centerLoad G K C H role b ≤ (C : ℝ)*(K.degree b : ℝ)^2 := by
  have he : centerLoad G K C H role b =
      ∑ A : V, ∑ z : V, ∑ p : V, if b ∈ centers G K C H role (fun _ => z) p A then (1 : ℝ) else 0 := by
    unfold centerLoad
    simp_rw [cellDegree_sum]
    exact sum_reverse_three _
  have hterm (A z : V) : (∑ p : V, if b ∈ centers G K C H role (fun _ => z) p A then (1 : ℝ) else 0) ≤
      if K.Adj b A ∧ K.Adj b z then (C : ℝ) else 0 := by
    by_cases ha : K.Adj b A ∧ K.Adj b z
    · rw [if_pos ha,Finset.sum_boole]
      exact_mod_cast center_pair_anchors_bound G K hKG C H role b A z
    · have hn (p : V) : b ∉ centers G K C H role (fun _ => z) p A := by
        intro hp
        have hi := ((mem_centers G K C H role (fun _ => z) _ _ _).1 hp).1
        exact ha ⟨hi.2.2.2.2.1,hi.2.2.2.2.2.1⟩
      simp only [if_neg ha,if_neg (hn _),sum_const_zero,le_refl]
  rw [he]
  calc
    _ ≤ ∑ A : V, ∑ z : V, if K.Adj b A ∧ K.Adj b z then (C : ℝ) else 0 :=
      sum_le_sum (fun A _ => sum_le_sum (fun z _ => hterm A z))
    _ = _ := by
      have he (x : V) : K.Adj b x ↔ x ∈ K.neighborFinset b := (K.mem_neighborFinset b x).symm
      simp_rw [he]
      have hN : univ.filter (K.Adj b) = K.neighborFinset b := by ext x; simp
      simp [ite_and,← sum_filter,hN,K.card_neighborFinset_eq_degree]
      ring

/-- The new same-anchor second moment is H·J, not C·J. -/
theorem cell_second_moment (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4) :
    (∑ b : V, ∑ p : V, ∑ z : V, cellDegree G K C H role p b z ^ 2) ≤
      (H : ℝ)*totalCells G K C H role := by
  unfold totalCells centerLoad
  simp only [mul_sum]
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro z _
  have hc : cellDegree G K C H role p b z ≤ H := by
    dsimp [cellDegree]
    exact_mod_cast cellPorts_cap G K hKG C H role p b z
  have hn : 0 ≤ cellDegree G K C H role p b z := Nat.cast_nonneg _
  nlinarith

theorem centerLoad_second_moment (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) {M : ℝ} (hM : 0 ≤ M) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M) :
    (∑ b : V, centerLoad G K C H role b ^ 2) ≤ (C : ℝ)^2 * (Fintype.card V : ℝ)*M^4 := by
  have hb (b : V) : centerLoad G K C H role b ≤ (C : ℝ)*M^2 :=
    (centerLoad_le G K hKG C H role b).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg b) 2) (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _b : V, ((C : ℝ)*M^2)^2 := sum_le_sum (fun b _ =>
      pow_le_pow_left₀ (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => Nat.cast_nonneg _))) (hb b) 2)
    _ = _ := by simp; ring

end SingleWeak
