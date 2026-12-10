import Submission.HeightFrame

/-! # Bounded chart catalog from heavy potentially overlapping charts -/
namespace Erdos104.HeightFrame
open Finset
variable {V I K : Type*} [Field K]

/-- Finite-degree-height ball containing the indicated sites, in an allowed split-unit frame. -/
def Charted (H : DegreeHeight K) (x : V → Pt K) (Γ : Set K) (R : ℝ) (F : Finset V) : Prop :=
  ∃ p g, g∈Γ ∧ g≠0 ∧ ∀ v∈F, gaugeDist H g p (x v) ≤ R

lemma Charted.mono {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K} {R R' : ℝ} {C D : Finset V}
    (hc : Charted H x Γ R C) (hd : D ⊆ C) (hr : R≤R') : Charted H x Γ R' D := by
  obtain ⟨o,g,hg,hg',h⟩ := hc
  exact ⟨o,g,hg,hg',fun v hv ↦ (h v (hd hv)).trans hr⟩

lemma Charted.fusion {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K} {R : ℝ} {C : Finset V}
    [DecidableEq V] (hx : Function.Injective (fun v ↦ (x v).1)) (hr : 0≤R) (hc : Charted H x Γ R C)
    (D : Finset (Finset V)) (hD : ∀ B∈D, Charted H x Γ R B ∧ 1<(C∩B).card) :
    Charted H x Γ (11*R) (C ∪ D.biUnion id) := by
  obtain ⟨p,g,hg,hgn,hc⟩ := hc
  refine ⟨p,g,hg,hgn,?_⟩
  intro v hv
  rcases mem_union.mp hv with hv|hv
  · linarith [hc v hv]
  · obtain ⟨B,hB,hv⟩ := mem_biUnion.mp hv
    obtain ⟨⟨q,g',_,hgn',hb⟩,hz⟩ := hD B hB
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.1 hz
    obtain ⟨iC,iB⟩ := mem_inter.mp hi
    obtain ⟨jC,jB⟩ := mem_inter.mp hj
    exact include_ball H hgn hgn' (hx.ne hij) (hc i iC) (hc j jC) (hb i iB) (hb j jB) (hb v hv)

private lemma sum_card_le [DecidableEq V] (J : Finset (Finset V))
    (hd : (J : Set (Finset V)).Pairwise fun A B ↦ (A∩B).card ≤ 1) :
    (∑ A∈J,A.card) ≤ (J.biUnion id).card + J.card^2 := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert A J ha ih =>
    have hj : (J : Set (Finset V)).Pairwise fun A B ↦ (A∩B).card ≤ 1 :=
      hd.mono (by simp)
    have hit (B : Finset V) (hb : B∈J) : (A∩B).card ≤ 1 :=
      hd (mem_insert_self ..) (mem_insert_of_mem hb) (fun e ↦ ha (e ▸ hb))
    have hh : (A ∩ J.biUnion id).card ≤ J.card := by
      rw [inter_biUnion]; simpa using card_biUnion_le_card_mul J (fun x ↦ A ∩ id x) 1 hit
    have h := ih hj
    simp only [sum_insert ha,card_insert_of_notMem ha,biUnion_insert,id_eq]
    nlinarith [card_union_add_card_inter A (J.biUnion id)]

lemma packing_sum [Fintype V] [DecidableEq V] (J : Finset (Finset V))
    (hd : (J : Set (Finset V)).Pairwise fun A B ↦ (A∩B).card ≤ 1) :
    (∑ A∈J,A.card) ≤ Fintype.card V + J.card^2 :=
  (sum_card_le J hd).trans (Nat.add_le_add_right (card_le_univ _) _)

private lemma packing_size [Fintype V] [DecidableEq V] (J : Finset (Finset V)) (A : ℕ)
    (hn : A*(A+1)^2 < Fintype.card V)
    (hd : (J : Set (Finset V)).Pairwise fun E F ↦ (E∩F).card ≤ 1)
    (hb : ∀ E ∈ J,Fintype.card V ≤ A*E.card) : J.card ≤ A := by
  by_contra! ha
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq ha
  have hh : S.card*(Fintype.card V) ≤ A*∑ E∈S,E.card := by
    simpa [sum_const,nsmul_eq_mul,Finset.mul_sum] using
      (sum_le_sum (s:=S) (fun E h ↦ hb E (hS h)))
  have h := Nat.mul_le_mul_left A (packing_sum S (hd.mono hS))
  rw [he] at h hh
  nlinarith

/-- Merge any overlapping pair, charging one factor of 11 per merge. -/
private lemma merge [DecidableEq V] {H : DegreeHeight K} {x : V → Pt K} {Γ : Set K}
    (hx : Function.Injective (fun v ↦ (x v).1)) (S : Finset (Finset V)) {R : ℝ} (hR : 0≤R)
    (hs : ∀ t∈S, Charted H x Γ R t) : ∃ J : Finset (Finset V), J.card ≤ S.card ∧
      ((J : Set (Finset V)).Pairwise fun a b ↦ (a∩b).card ≤ 1) ∧
      (∀ t∈S,∃ B∈J,t⊆B) ∧ ∀ u∈J,Charted H x Γ (11^S.card*R) u := by
  classical

  induction n : S.card using Nat.strong_induction_on generalizing S R with
  | h n ih =>
    by_cases hd : (S : Set (Finset V)).Pairwise fun a b ↦ (a∩b).card ≤ 1
    · refine ⟨S,n.le,hd,fun t ht ↦ ⟨t,ht,Subset.rfl⟩,fun t ht ↦ (hs t ht).mono Subset.rfl ?_⟩
      exact le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))
    · simp only [Set.Pairwise] at hd
      push Not at hd
      obtain ⟨a,ha,b,hb,hab,hi⟩ := hd
      let S' := insert (a∪b) ((S.erase a).erase b)
      have hc : S'.card < S.card := by
        dsimp [S']
        have xb := card_insert_le (a∪b) ((S.erase a).erase b)
        have he := card_erase_add_one (mem_erase.mpr ⟨hab.symm,hb⟩ : b∈S.erase a)
        have hf := card_erase_add_one ha
        omega
      have hh : ∀ t∈S', Charted H x Γ (11*R) t := by
        intro t ht
        obtain rfl|ht := mem_insert.mp ht
        · simpa using (hs a ha).fusion hx hR {b} (by simpa using And.intro (hs b hb) hi)
        · exact (hs t (mem_of_mem_erase (mem_of_mem_erase ht))).mono Subset.rfl (by linarith)
      -- The induction is on cardinality, not inclusion of vertex supports.
      have hlt := hc.trans_eq n
      obtain ⟨J,hJ,hJd,hJc,hJr⟩ := ih _ hlt S' (by linarith) hh rfl
      refine ⟨J,hJ.trans hlt.le,hJd,?_,?_⟩
      · intro t ht
        have hu : a∪b∈S' := mem_insert_self ..
        by_cases hta : t=a
        · obtain ⟨B,hB,hcover⟩ := hJc _ hu
          exact ⟨B,hB,hta ▸ Finset.subset_union_left.trans hcover⟩
        by_cases htb : t=b
        · obtain ⟨B,hB,hcover⟩ := hJc _ hu
          exact ⟨B,hB,htb ▸ Finset.subset_union_right.trans hcover⟩
        exact hJc t (mem_insert_of_mem (mem_erase.mpr ⟨htb,mem_erase.mpr ⟨hta,ht⟩⟩))
      · intro u hu
        refine (hJr u hu).mono Subset.rfl ?_
        rw [←mul_assoc,←pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt) hR

/-- All marks possessing a large bounded chart are covered by a bounded number of
larger bounded charts with pairwise overlaps at most one site. -/
theorem bounded_catalog [DecidableEq V] [Fintype V] {H : DegreeHeight K} {x : V → Pt K}
    {Γ : Set K} (hx : Function.Injective (fun v ↦ (x v).1)) (A : ℕ)
    (hn : A*(A+1)^2 < Fintype.card V) {R : ℝ} (hR : 0≤R) (L : Finset (Finset V))
    (hL : ∀ t∈L, ∃ B : Finset V, t ⊆ B ∧ Charted H x Γ R B ∧ Fintype.card V ≤ A*B.card) :
    ∃ J : Finset (Finset V), J.card ≤ A ∧ ((J : Set (Finset V)).Pairwise fun B C ↦ (B∩C).card ≤ 1) ∧
      (∀ t∈L,∃ B∈J,t⊆B) ∧ ∀ B∈J,Charted H x Γ (11^(A+1)*R) B := by
  classical
  let F := univ.filter fun B : Finset V ↦ Charted H x Γ R B ∧ Fintype.card V ≤ A*B.card
  let choices := F.powerset.filter fun J : Finset (Finset V) ↦
    (J : Set (Finset V)).Pairwise fun B C ↦ (B∩C).card ≤ 1
  have h0 : ∅ ∈ choices := by simp [choices]
  obtain ⟨J,hJ,hmax⟩ := choices.exists_max_image card ⟨∅,h0⟩
  obtain ⟨hf : J ⊆ F, hd⟩ := (show J ⊆ F ∧ _ from by simpa only [choices,mem_filter,mem_powerset] using hJ)
  have hc := packing_size J A hn hd (fun B h ↦ (mem_filter.mp (hf h)).2.2)
  let N (C : Finset V) := F.filter fun B ↦ 1 < (C∩B).card
  let P (C : Finset V) := C ∪ (N C).biUnion id
  have cov (B : Finset V) (hB : B∈F) : ∃ C ∈ J,B ⊆ P C := by
    by_cases hBj : B∈J
    · exact ⟨B,hBj,Finset.subset_union_left⟩
    by_contra! he
    have hl (C : Finset V) (hh : C∈J) : (C∩B).card ≤ 1 := by
      by_contra! hc'
      exact he C hh (fun v hv ↦ mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,hc'⟩,hv⟩))
    have hsd : ((insert B J : Finset (Finset V)) : Set (Finset V)).Pairwise fun U T ↦ (U∩T).card ≤ 1 := by
      intro U hU T hT hne
      rcases mem_insert.mp hU with rfl|hu <;> rcases mem_insert.mp hT with rfl|ht
      · exact (hne rfl).elim
      · rw [inter_comm]; exact hl _ ht
      · exact hl _ hu
      · exact hd hu ht hne
    have hi : insert B J ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hB hf),hsd⟩
    exact (card_lt_card (ssubset_insert hBj)).not_ge (hmax _ hi)
  have hP : ∀ t∈J.image P,Charted H x Γ (11*R) t := by
    intro t ht
    obtain ⟨C,hC,rfl⟩ := mem_image.mp ht
    apply ((mem_filter.mp (hf hC)).2.1).fusion hx hR
    intro B hh
    obtain ⟨hb,hh⟩ := mem_filter.mp hh
    exact ⟨(mem_filter.mp hb).2.1,hh⟩
  have hp : (J.image P).card ≤ A := card_image_le.trans hc
  obtain ⟨S,hS,hD,he,hc⟩ := merge hx (J.image P) (by linarith) hP
  refine ⟨S,hS.trans hp,hD,?_,?_⟩
  · intro t ht
    obtain ⟨B,htB,hb,hh⟩ := hL t ht
    obtain ⟨C,hC,hu⟩ := cov B (mem_filter.mpr ⟨mem_univ _,hb,hh⟩)
    obtain ⟨D,hD,hd⟩ := he (P C) (mem_image_of_mem P hC)
    exact ⟨D,hD,htB.trans (hu.trans hd)⟩
  · intro B hB; refine (hc B hB).mono Subset.rfl ?_
    rw [←mul_assoc,←pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hp)) hR

end Erdos104.HeightFrame
