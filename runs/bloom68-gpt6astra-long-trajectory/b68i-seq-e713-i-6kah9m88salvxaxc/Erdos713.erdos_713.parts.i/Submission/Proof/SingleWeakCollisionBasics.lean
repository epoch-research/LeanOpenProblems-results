import Submission.Proof.SingleWeakCellMoments

/-! Collision counts on unordered eight-sets. Each term includes actual
cell witnesses. Distinct-anchor middle events are factored before conditioning
on a clique. The four-index case is covered by discarding its fourth target. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype
variable {V : Type*} [Fintype V]

noncomputable def tripleSets (p q r : V) : Finset (Finset V) :=
  (univ.powersetCard 8).filter fun J => p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ {p,q,r} ⊆ J

lemma mem_tripleSets {p q r : V} {J : Finset V} : J ∈ tripleSets p q r ↔
    J.card = 8 ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ p ∈ J ∧ q ∈ J ∧ r ∈ J := by
  simp [tripleSets,and_assoc,insert_subset_iff,singleton_subset_iff]

lemma tripleSets_card (p q r : V) : (tripleSets p q r).card ≤ (Fintype.card V)^5 := by
  by_cases h : p ≠ q ∧ p ≠ r ∧ q ≠ r
  · have hc : ({p,q,r} : Finset V).card = 3 := by simp [h.1,h.2.1,h.2.2]
    have hh := Subdivision.card_supersets_le_pow ({p,q,r} : Finset V) (t := 8) (by omega)
    simpa [tripleSets,h.1,h.2.1,h.2.2,hc] using hh
  · have he : tripleSets p q r = ∅ := by
      ext J
      simp only [mem_tripleSets,notMem_empty,iff_false]
      intro hh; exact h ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
    simp [he]

noncomputable def sameFamily (p : V) (U : Finset V) : Finset (Finset V) :=
  (U ×ˢ U).biUnion fun qr => tripleSets p qr.1 qr.2
noncomputable def differentFamily (p p' : V) (U : Finset V) : Finset (Finset V) :=
  U.biUnion fun q => tripleSets p p' q

lemma sameFamily_card (p : V) (U : Finset V) :
    (sameFamily p U).card ≤ U.card^2 * (Fintype.card V)^5 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _qr ∈ U ×ˢ U, (Fintype.card V)^5 := sum_le_sum (fun _ _ => tripleSets_card _ _ _)
    _ = _ := by simp [pow_two]

lemma differentFamily_card (p p' : V) (U : Finset V) :
    (differentFamily p p' U).card ≤ U.card * (Fintype.card V)^5 := by
  exact card_biUnion_le.trans ((sum_le_sum (fun _ _ => tripleSets_card _ _ _)).trans_eq (by simp))

noncomputable def outerBad (K : SimpleGraph V) : Finset (Finset V) :=
  (univ.powersetCard 8).filter fun J => ∃ v, 3 ≤ (J ∩ K.neighborFinset v).card

lemma outerBad_card (K : SimpleGraph V) {M : ℝ} (hM : 0 ≤ M)
    (hdeg : ∀ v, (K.degree v : ℝ) ≤ M) :
    ((outerBad K).card : ℝ) ≤ (Fintype.card V : ℝ) * M^3 * (Fintype.card V : ℝ)^5 := by
  have hc := Subdivision.triple_cover_count (outerBad K) (fun v => K.neighborFinset v) (by decide : 3 ≤ 8)
    (fun J hJ => (mem_powersetCard.1 (mem_filter.1 hJ).1).2)
    (fun J hJ => (mem_filter.1 hJ).2)
  calc
    _ ≤ ∑ v : V, (K.degree v : ℝ)^3 * (Fintype.card V : ℝ)^5 := by
      simpa only [K.card_neighborFinset_eq_degree] using (show ((outerBad K).card : ℝ) ≤
        ∑ v : V, ((K.neighborFinset v).card : ℝ)^3 * (Fintype.card V : ℝ)^5 by exact_mod_cast hc)
    _ ≤ ∑ _v : V, M^3 * (Fintype.card V : ℝ)^5 := by
      apply sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg v) 3) (by positivity)
    _ = _ := by simp; ring

noncomputable def cellTargets (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V) : Finset V :=
  (cellPorts G K C H role p b z).biUnion (fun A => K.neighborFinset A)

lemma cellTargets_card (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V)
    {M : ℝ} (hdeg : ∀ v, (K.degree v : ℝ) ≤ M) :
    ((cellTargets G K C H role p b z).card : ℝ) ≤ cellDegree G K C H role p b z * M := by
  calc
    _ ≤ ∑ A ∈ cellPorts G K C H role p b z, ((K.neighborFinset A).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := cellPorts G K C H role p b z) (t := fun A => K.neighborFinset A))
    _ ≤ ∑ _A ∈ cellPorts G K C H role p b z, M :=
      sum_le_sum (fun A _ => by simpa only [K.card_neighborFinset_eq_degree] using hdeg A)
    _ = _ := by simp [cellDegree]

lemma cell_nonempty_info (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V)
    (he : (cellPorts G K C H role p b z).Nonempty) :
    role p = 0 ∧ 0 < K.degree p ∧ z ∈ K.neighborFinset p := by
  obtain ⟨A,hA⟩ := he
  have hi := (mem_centers G K C H role (fun _ => z) _ _ _).1 ((mem_cellPorts G K C H role p b z A).1 hA)
  exact ⟨hi.2.1,(K.degree_pos_iff_exists_adj p).2 ⟨A,hi.1.2.2.1⟩,by simpa using hi.1.2.2.2.1⟩

def SameEvent (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V) (B : Lists V) : Prop :=
  (cellPorts G K C H role p b z).Nonempty ∧ firstMiddle B p = z

def DifferentEvent (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p p' b z z' : V) (B : Lists V) : Prop :=
  (cellPorts G K C H role p b z).Nonempty ∧ (cellPorts G K C H role p' b z').Nonempty ∧
  p ≠ p' ∧ firstMiddle B p = z ∧ firstMiddle B p' = z'

noncomputable def sameTerm (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p b z : V) (B : Lists V) : Finset (Finset V) :=
  if SameEvent G K C H role p b z B then sameFamily p (cellTargets G K C H role p b z) else ∅
noncomputable def differentTerm (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p p' b z z' : V) (B : Lists V) : Finset (Finset V) :=
  if DifferentEvent G K C H role p p' b z z' B then differentFamily p p' (cellTargets G K C H role p b z) else ∅
noncomputable def sameBad (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) : Finset (Finset V) :=
  univ.biUnion fun b => univ.biUnion fun p => univ.biUnion fun z => sameTerm G K C H role p b z B
noncomputable def differentBad (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) : Finset (Finset V) :=
  univ.biUnion fun b => univ.biUnion fun p => univ.biUnion fun z => univ.biUnion fun p' =>
    univ.biUnion fun z' => differentTerm G K C H role p p' b z z' B
noncomputable def allBad (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) : Finset (Finset V) :=
  outerBad K ∪ sameBad G K C H role B ∪ differentBad G K C H role B

lemma expect_card_cond {Ω α : Type*} [Fintype Ω] (μ : FiniteLaw Ω) (P : Ω → Prop) (S : Finset α) :
    μ.expect (fun ω => ((if P ω then S else ∅).card : ℝ)) = (S.card : ℝ)*μ.prob P := by
  rw [FiniteLaw.prob,← FiniteLaw.expect_const_mul]
  apply sum_congr rfl
  intro ω _
  by_cases h : P ω <;> simp [h]

lemma expect_card_biUnion {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq β]
    (μ : FiniteLaw Ω) (I : Finset α) (F : α → Ω → Finset β) :
    μ.expect (fun ω => ((I.biUnion fun i => F i ω).card : ℝ)) ≤
      ∑ i ∈ I, μ.expect (fun ω => ((F i ω).card : ℝ)) := by
  rw [← FiniteLaw.expect_sum]
  apply μ.expect_mono
  intro ω
  exact_mod_cast (card_biUnion_le (s := I) (t := fun i => F i ω))


end SingleWeak
