import Submission.Proof.SingleWeakCollisions
import Submission.Proof.SingleWeakPorts

/-! Every actual light-clique collision belongs to the physical bad families.
No plain subdivision is presumed to carry marked middles or private centers. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset Subdivision WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype
variable {V : Type*} [Fintype V]

lemma sym2_eq_of_pair_set_eq {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (h : ({a,b} : Finset α) = {c,d}) : s(a,b) = s(c,d) := by
  have hamem : a ∈ ({c,d} : Finset α) := by rw [← h]; simp
  have hbmem : b ∈ ({c,d} : Finset α) := by rw [← h]; simp
  have ha : a = c ∨ a = d := by simpa only [mem_insert,mem_singleton] using hamem
  have hb : b = c ∨ b = d := by simpa only [mem_insert,mem_singleton] using hbmem
  apply Sym2.eq_iff.2
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exact (hab (ha.trans hb.symm)).elim

lemma sameBad_cover (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) (J : Finset V)
    (p b z q r : V) (hJ : J.card = 8) (hE : SameEvent G K C H role p b z B)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpJ : p ∈ J) (hqJ : q ∈ J) (hrJ : r ∈ J)
    (hq : q ∈ cellTargets G K C H role p b z) (hr : r ∈ cellTargets G K C H role p b z) :
    J ∈ sameBad G K C H role B := by
  refine mem_biUnion.2 ⟨b,mem_univ _,mem_biUnion.2 ⟨p,mem_univ _,mem_biUnion.2 ⟨z,mem_univ _,?_⟩⟩⟩
  simp only [sameTerm,if_pos hE]
  exact mem_biUnion.2 ⟨(q,r),mem_product.2 ⟨hq,hr⟩,
    mem_tripleSets.2 ⟨hJ,hpq,hpr,hqr,hpJ,hqJ,hrJ⟩⟩

lemma differentBad_cover (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) (J : Finset V)
    (p p' b z z' q : V) (hJ : J.card = 8) (hE : DifferentEvent G K C H role p p' b z z' B)
    (hpq : p ≠ q) (hp'q : p' ≠ q) (hpJ : p ∈ J) (hp'J : p' ∈ J) (hqJ : q ∈ J)
    (hq : q ∈ cellTargets G K C H role p b z) : J ∈ differentBad G K C H role B := by
  refine mem_biUnion.2 ⟨b,mem_univ _,mem_biUnion.2 ⟨p,mem_univ _,mem_biUnion.2 ⟨z,mem_univ _,
    mem_biUnion.2 ⟨p',mem_univ _,mem_biUnion.2 ⟨z',mem_univ _,?_⟩⟩⟩⟩⟩
  simp only [differentTerm,if_pos hE]
  exact mem_biUnion.2 ⟨q,hq,mem_tripleSets.2 ⟨hJ,hE.2.2.1,hpq,hp'q,hpJ,hp'J,hqJ⟩⟩

lemma center_collision_data (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V)
    {p A b : V} (h : b ∈ centers G K C H role (firstMiddle B) p A) :
    SameEvent G K C H role p b (firstMiddle B p) B ∧
      ∀ q, K.Adj A q → q ∈ cellTargets G K C H role p b (firstMiddle B p) := by
  have hA : A ∈ cellPorts G K C H role p b (firstMiddle B p) :=
    (mem_cellPorts G K C H role p b (firstMiddle B p) A).2 h
  refine ⟨⟨⟨A,hA⟩,rfl⟩,?_⟩
  intro q hq
  exact mem_biUnion.2 ⟨A,hA,by simpa using hq⟩

/-- The physical seed is globally compatible, including BOTH center cases. -/
theorem seed_of_clean_light_clique (G K : SimpleGraph V) (C H T : ℕ) (χ : V → Bool)
    (role : V → Fin 4) (halign : Aligned χ role) (B : Lists V) {J : Finset V}
    (hJ : (markedLight (listGamma G K C H role B) (univ.filter fun v => role v = 0) (firstMiddle B) T).IsNClique 8 J)
    (hclean : J ∉ allBad G K C H role B) : Nonempty (OrientedSeed K {v | χ v = false}) := by
  let Γ := listGamma G K C H role B
  let P := univ.filter fun v => role v = 0
  have hJP : J ⊆ P := clique_subset_shore (H := markedLight Γ P (firstMiddle B) T) (by decide : 2 ≤ 8) (fun h => h.2.1) hJ
  obtain ⟨p,hp,hpJ,hpair⟩ := enumerate_clique hJ
  have hpRole (i : Fin 8) : role (p i) = 0 := (mem_filter.1 (hJP (hpJ i))).2
  have hBp : Function.Injective (fun i => firstMiddle B (p i)) := by
    intro i j he
    by_contra hij
    exact (hpair hij).2.2.2.1 he
  have hroots (i : Fin 16) : (common Γ (p (SourcePlan.anchorSlot i)) (p (SourcePlan.otherSlot i))).Nonempty :=
    card_pos.1 (hpair (SourcePlan.slot_endpoints_distinct i)).2.2.2.2.1
  choose A hAroot using hroots
  have hAadj (i : Fin 16) := (mem_common Γ).1 (hAroot i)
  have hc (i : Fin 16) : (centers G K C H role (firstMiddle B) (p (SourcePlan.anchorSlot i)) (A i)).Nonempty := by
    have hi := (listGamma_at_P G K C H role B (hpRole _)).1 (hAadj i).1
    exact ⟨_,good_center_mem G K C H role B hi 0⟩
  choose b hbcenter using hc
  have hKadj (i : Fin 16) :
      K.Adj (p (SourcePlan.anchorSlot i)) (A i) ∧ K.Adj (p (SourcePlan.otherSlot i)) (A i) :=
    ⟨listGamma_le G K C H role B (hAadj i).1,listGamma_le G K C H role B (hAadj i).2⟩
  have houter (v : V) : (J ∩ K.neighborFinset v).card ≤ 2 := by
    by_contra! h
    apply hclean
    exact mem_union_left _ (mem_union_left _ (mem_filter.2
      ⟨mem_powersetCard.2 ⟨subset_univ _,hJ.card_eq⟩,v,by omega⟩))
  have hAinj : Function.Injective A := by
    have heq (i : Fin 16) :
        ({p (SourcePlan.anchorSlot i),p (SourcePlan.otherSlot i)} : Finset V) = J ∩ K.neighborFinset (A i) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.2 ⟨hpJ _,by simpa using (hKadj i).1.symm⟩
        · exact mem_inter.2 ⟨hpJ _,by simpa using (hKadj i).2.symm⟩
      · have hn : p (SourcePlan.anchorSlot i) ≠ p (SourcePlan.otherSlot i) := hp.ne (SourcePlan.slot_endpoints_distinct i)
        simpa [hn] using houter (A i)
    intro i j hij
    have hpairs : ({SourcePlan.anchorSlot i,SourcePlan.otherSlot i} : Finset (Fin 8)) =
        {SourcePlan.anchorSlot j,SourcePlan.otherSlot j} := by
      apply Finset.image_injective hp
      simpa only [image_insert,image_singleton] using (heq i).trans (by rw [hij,← heq j])
    exact SourcePlan.slot_pairs_distinct (sym2_eq_of_pair_set_eq (SourcePlan.slot_endpoints_distinct i) hpairs)
  have hbinj : Function.Injective b := by
    intro i j hbij
    by_contra hij
    have hdi := center_collision_data G K C H role B (hbcenter i)
    have hdj := center_collision_data G K C H role B (hbcenter j)
    have hdj' : SameEvent G K C H role (p (SourcePlan.anchorSlot j)) (b i)
        (firstMiddle B (p (SourcePlan.anchorSlot j))) B := by simpa only [hbij] using hdj.1
    by_cases ha : SourcePlan.anchorSlot i = SourcePlan.anchorSlot j
    · have hqne : SourcePlan.otherSlot i ≠ SourcePlan.otherSlot j := by
        intro h
        exact hij (SourcePlan.slot_pairs_distinct (by simp only [ha,h]))
      have hs : J ∈ sameBad G K C H role B := sameBad_cover G K C H role B J
        (p (SourcePlan.anchorSlot i)) (b i) (firstMiddle B (p (SourcePlan.anchorSlot i)))
        (p (SourcePlan.otherSlot i)) (p (SourcePlan.otherSlot j))
        hJ.card_eq hdi.1 (hp.ne (SourcePlan.slot_endpoints_distinct i))
        (hp.ne (by simpa only [ha] using SourcePlan.slot_endpoints_distinct j)) (hp.ne hqne)
        (hpJ _) (hpJ _) (hpJ _) (hdi.2 _ (hKadj i).2.symm)
        (by simpa only [ha,hbij] using hdj.2 _ (hKadj j).2.symm)
      exact hclean (mem_union_left _ (mem_union_right _ hs))
    · have hne : p (SourcePlan.anchorSlot i) ≠ p (SourcePlan.anchorSlot j) := hp.ne ha
      have hthird : SourcePlan.otherSlot i ≠ SourcePlan.anchorSlot j ∨
          SourcePlan.otherSlot j ≠ SourcePlan.anchorSlot i := by
        by_contra! hn
        exact hij (SourcePlan.slot_pairs_distinct (by dsimp only; rw [hn.1,hn.2]; exact Sym2.eq_swap))
      have hdiff : J ∈ differentBad G K C H role B := by
        rcases hthird with ht | ht
        · apply differentBad_cover G K C H role B J (p (SourcePlan.anchorSlot i))
            (p (SourcePlan.anchorSlot j)) (b i) (firstMiddle B (p (SourcePlan.anchorSlot i)))
            (firstMiddle B (p (SourcePlan.anchorSlot j))) (p (SourcePlan.otherSlot i)) hJ.card_eq
            ⟨hdi.1.1,hdj'.1,hne,hdi.1.2,hdj'.2⟩
            (hp.ne (SourcePlan.slot_endpoints_distinct i)) (hp.ne ht.symm) (hpJ _) (hpJ _) (hpJ _)
          exact hdi.2 _ (hKadj i).2.symm
        · apply differentBad_cover G K C H role B J (p (SourcePlan.anchorSlot j))
            (p (SourcePlan.anchorSlot i)) (b i) (firstMiddle B (p (SourcePlan.anchorSlot j)))
            (firstMiddle B (p (SourcePlan.anchorSlot i))) (p (SourcePlan.otherSlot j)) hJ.card_eq
            ⟨hdj'.1,hdi.1.1,hne.symm,hdj'.2,hdi.1.2⟩
            (hp.ne (SourcePlan.slot_endpoints_distinct j)) (hp.ne ht.symm) (hpJ _) (hpJ _) (hpJ _)
          simpa only [hbij] using hdj.2 _ (hKadj j).2.symm
      exact hclean (mem_union_right _ hdiff)
  exact MarkedPorts.seedCopy_of_marked_ports G K C H χ role halign p (firstMiddle B) A b hp hBp hAinj hbinj hbcenter
    (fun i => listGamma_le_gamma G K C H role B (hAadj i).2)

end SingleWeak
