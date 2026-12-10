import Submission.Proof.MixedCoverageBad
import Submission.Proof.MixedCoverageAssembly
import Submission.Proof.SingleWeakClean

/-! Sixteen DISTINCT unordered slots, all four physical roles, and one
ordinary globally injective scaffold. Every collision has an actual witness. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector WeakSector.SourcePlan Subdivision SingleWeak
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype
variable {V : Type*} [Fintype V]

lemma sameBad_cover (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V)
    (p z b A A' q q' : V) (J : Finset V) (hE : SameEvent T K B role p z b A A' w)
    (hJ : J.card=8) (hpq : p≠q) (hpq' : p≠q') (hqq' : q≠q')
    (hpJ : p∈J) (hqJ : q∈J) (hq'J : q'∈J) (hq : K.Adj A q) (hq' : K.Adj A' q') :
    J ∈ sameBad T K B role w := by
  refine mem_biUnion.mpr ⟨(p,z,b,A,A'),mem_univ _,?_⟩
  simp only [sameTerm,if_pos hE]
  exact mem_biUnion.mpr ⟨(q,q'),mem_product.mpr ⟨by simpa using hq,by simpa using hq'⟩,
    SingleWeak.mem_tripleSets.mpr ⟨hJ,hpq,hpq',hqq',hpJ,hqJ,hq'J⟩⟩

lemma differentBad_cover (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V)
    (b p z A p' z' A' q : V) (J : Finset V) (hE : DifferentEvent T K B role b p z A p' z' A' w)
    (hJ : J.card=8) (hpq : p≠q) (hp'q : p'≠q) (hpJ : p∈J) (hp'J : p'∈J) (hqJ : q∈J)
    (hq : K.Adj A q) : J ∈ differentBad T K B role w := by
  refine mem_biUnion.mpr ⟨(b,p,z,A,p',z',A'),mem_univ _,?_⟩
  simp only [differentTerm,if_pos hE]
  exact mem_biUnion.mpr ⟨q,by simpa using hq,SingleWeak.mem_tripleSets.mpr
    ⟨hJ,hE.1,hpq,hp'q,hpJ,hp'J,hqJ⟩⟩

lemma middleBad_cover (K : SimpleGraph V) (w : Sample V) (p q z : V) (J : Finset V)
    (hE : MiddleEvent K p q z w) (hJ : J.card=8) (hpJ : p∈J) (hqJ : q∈J) : J ∈ middleBad K w := by
  refine mem_biUnion.mpr ⟨(p,q,z),mem_univ _,?_⟩
  simp only [middleTerm,if_pos hE]
  exact mem_pairSets.mpr ⟨hJ,hE.1,hpJ,hqJ⟩

/-- All ports may be picked arbitrarily after this clean eight-set is fixed:
the bad families excluded EVERY collision witness, not just chosen ones. -/
theorem seed_of_clean_light (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4) (w : Sample V) {J : Finset V}
    (hJ : (Light T K B role w).IsNClique 8 J) (hclean : J ∉ allBad T K B role w) :
    Nonempty (ActiveSeed T K) := by
  let Γ := Gamma T K B role w
  let P := univ.filter fun v => role v=0
  have hJP : J ⊆ P := clique_subset_shore (H:=Light T K B role w) (by decide : 2 ≤ 8) (fun h => h.2.1) hJ
  obtain ⟨p,hp,hpJ,hpair⟩ := enumerate_clique hJ
  have hpRole (i : Fin 8) : role (p i)=0 := (mem_filter.mp (hJP (hpJ i))).2
  have hroots (i : Fin 16) : (common Γ (p (anchorSlot i)) (p (otherSlot i))).Nonempty :=
    card_pos.mp (hpair (slot_endpoints_distinct i)).2.2.2.2.1
  choose A hAroot using hroots
  have hAadj (i : Fin 16) := (mem_common Γ).mp (hAroot i)
  have hgood (i : Fin 16) : Good T K B role w (p (anchorSlot i)) (A i) :=
    (Gamma_at_P T K B role w (hpRole _)).mp (hAadj i).1
  let Z : V → V := fun p => middle w p 0
  let b : Fin 16 → V := fun i => centre w (p (anchorSlot i)) (A i) 0
  have hbfirst (i : Fin 16) : First T K B role w (p (anchorSlot i)) (A i) (Z (p (anchorSlot i))) (b i) :=
    ⟨(hgood i).1 0,rfl,rfl⟩
  have hpm (j : Fin 8) : K.Adj (p j) (Z (p j)) := by
    obtain ⟨i,rfl⟩ := anchorSlot_surjective j
    exact (hbfirst i).data.1.2.1
  have hZinj : Function.Injective (fun i => Z (p i)) := by
    intro i j he
    by_contra hij
    have hE : MiddleEvent K (p i) (p j) (Z (p i)) w :=
      ⟨hp.ne hij,hpm i,by simpa only [he] using hpm j,rfl,he.symm⟩
    exact hclean (mem_union_right _ (middleBad_cover K w _ _ _ J hE hJ.card_eq (hpJ i) (hpJ j)))
  have hKadj (i : Fin 16) : K.Adj (p (anchorSlot i)) (A i) ∧ K.Adj (p (otherSlot i)) (A i) :=
    ⟨Gamma_le T K B role w (hAadj i).1,Gamma_le T K B role w (hAadj i).2⟩
  have houter (v : V) : (J ∩ K.neighborFinset v).card ≤ 2 := by
    by_contra! h
    apply hclean
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,hJ.card_eq⟩,v,by omega⟩)))
  have hAinj : Function.Injective A := by
    have heq (i : Fin 16) : ({p (anchorSlot i),p (otherSlot i)} : Finset V) = J ∩ K.neighborFinset (A i) := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.mpr ⟨hpJ _,by simpa using (hKadj i).1.symm⟩
        · exact mem_inter.mpr ⟨hpJ _,by simpa using (hKadj i).2.symm⟩
      · have hn : p (anchorSlot i) ≠ p (otherSlot i) := hp.ne (slot_endpoints_distinct i)
        simpa [hn] using houter (A i)
    intro i j hij
    have hpairs : ({anchorSlot i,otherSlot i} : Finset (Fin 8)) = {anchorSlot j,otherSlot j} := by
      apply Finset.image_injective hp
      simpa only [image_insert,image_singleton] using (heq i).trans (by rw [hij,← heq j])
    exact slot_pairs_distinct (SingleWeak.sym2_eq_of_pair_set_eq (slot_endpoints_distinct i) hpairs)
  have hbinj : Function.Injective b := by
    intro i j hbij
    by_contra hij
    by_cases ha : anchorSlot i=anchorSlot j
    · have hqne : otherSlot i ≠ otherSlot j := by
        intro h; exact hij (slot_pairs_distinct (by simp only [ha,h]))
      have hE : SameEvent T K B role (p (anchorSlot i)) (Z (p (anchorSlot i))) (b i) (A i) (A j) w := by
        refine ⟨hAinj.ne hij,hbfirst i,?_⟩
        simpa only [ha,hbij] using hbfirst j
      have hs := sameBad_cover T K B role w _ _ _ _ _ (p (otherSlot i)) (p (otherSlot j)) J hE hJ.card_eq
        (hp.ne (slot_endpoints_distinct i)) (hp.ne (by simpa only [ha] using slot_endpoints_distinct j))
        (hp.ne hqne) (hpJ _) (hpJ _) (hpJ _) (hKadj i).2.symm (hKadj j).2.symm
      exact hclean (mem_union_left _ (mem_union_left _ (mem_union_right _ hs)))
    · have hne : p (anchorSlot i) ≠ p (anchorSlot j) := hp.ne ha
      have hthird : otherSlot i ≠ anchorSlot j ∨ otherSlot j ≠ anchorSlot i := by
        by_contra! hn
        exact hij (slot_pairs_distinct (by dsimp only; rw [hn.1,hn.2]; exact Sym2.eq_swap))
      have hdiff : J ∈ differentBad T K B role w := by
        rcases hthird with ht | ht
        · apply differentBad_cover T K B role w (b i) (p (anchorSlot i)) (Z (p (anchorSlot i))) (A i)
            (p (anchorSlot j)) (Z (p (anchorSlot j))) (A j) (p (otherSlot i)) J
            ⟨hne,hbfirst i,by simpa only [hbij] using hbfirst j⟩ hJ.card_eq
            (hp.ne (slot_endpoints_distinct i)) (hp.ne ht.symm) (hpJ _) (hpJ _) (hpJ _)
          exact (hKadj i).2.symm
        · apply differentBad_cover T K B role w (b i) (p (anchorSlot j)) (Z (p (anchorSlot j))) (A j)
            (p (anchorSlot i)) (Z (p (anchorSlot i))) (A i) (p (otherSlot j)) J
            ⟨hne.symm,by simpa only [hbij] using hbfirst j,hbfirst i⟩ hJ.card_eq
            (hp.ne (slot_endpoints_distinct j)) (hp.ne ht.symm) (hpJ _) (hpJ _) (hpJ _)
          exact (hKadj j).2.symm
      exact hclean (mem_union_left _ (mem_union_right _ hdiff))
  exact seed_of_ports T K B hTK role p Z A b hp hZinj hAinj hbinj (fun i => (hbfirst i).data) (fun i => (hKadj i).2)

end MixedCoverage
