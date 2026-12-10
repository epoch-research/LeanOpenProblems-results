import Submission.HNSix.FillDefs
import Submission.HNSix.FillKernel

/-! Local mod-two filling on the actual palette `A`. In the four-label case,
if all four vertices occur in the cycle support and none is a cone point, each
has exactly one missing neighbor. These nonedges form the forbidden matching. -/
namespace HNSix.Degree
open FillKernel

/-- Complement on distinct active labels only (not on the ambient `Fin 5`). -/
def activeComplement (A : Finset H) (P : H → H → Prop) (i j : H) :=
  i ∈ A ∧ j ∈ A ∧ i ≠ j ∧ ¬ P i j

/-- Named to agree with `HNSix.HasMatch` when `W` is the actual weak graph. -/
def TwoMatching (A : Finset H) (W : H → H → Prop) : Prop :=
  ∃ e : Equiv.Perm H, (∀ i, e i ∈ A ↔ i ≠ 4) ∧ ∀ i j, W (e i) (e j) ↔
    ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2))

private theorem matching_of_one {A : Finset H} {W : H → H → Prop} (hA : A.card = 4)
    (sym : ∀ {i j}, W i j → W j i) (irr : ∀ i, ¬ W i i) (onA : ∀ i j, W i j → i ∈ A)
    (one : ∀ i ∈ A, ∃! j, W i j) : TwoMatching A W := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hab,_⟩ := one a ha
  have uniq {i j k} (h : W i j) (h' : W i k) : j = k := (one i (onA _ _ h)).unique h h'
  have hba : b ≠ a := by rintro rfl; exact irr _ hab
  have hb := onA b a (sym hab)
  obtain ⟨c,hc,hca,hcb⟩ : ∃ c ∈ A, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have sub : A ⊆ {a,b} := by intro i hi; simp; tauto
    have hc := Finset.card_le_card sub
    simp [hba.symm,hA] at hc
  obtain ⟨d,hcd,_⟩ := one c hc
  have hd := onA d c (sym hcd)
  have hdc : d ≠ c := by rintro rfl; exact irr _ hcd
  have hda : d ≠ a := by rintro rfl; exact hcb (uniq (sym hcd) hab)
  have hdb : d ≠ b := by rintro rfl; exact hca (uniq (sym hcd) (sym hab))
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card by simp [Finset.card_compl,hA])
  have hz' := Finset.mem_compl.mp hz
  let f : H → H := ![a,b,c,d,z]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> grind
  let e := Equiv.ofBijective f hinj.bijective_of_finite
  refine ⟨e,?_,?_⟩
  · intro i; change f i ∈ A ↔ i ≠ 4
    fin_cases i <;> simp [f,ha,hb,hc,hd,hz']
  · have onlyEdge {u v} (h : W u v) (k : H) : W u k ↔ k = v :=
      ⟨fun h' => uniq h' h, fun e' => e' ▸ h⟩
    have rz (k : H) : ¬W z k := fun h => hz' (onA _ _ h)
    intro i j; change W (f i) (f j) ↔ _
    fin_cases i <;> fin_cases j <;>
      simp [f,onlyEdge hab,onlyEdge (sym hab),onlyEdge hcd,onlyEdge (sym hcd),rz] <;> grind

variable {P : H → H → Prop} {A : Finset H}

theorem fills_le_three (sym : ∀ {i j}, P i j → P j i) (onA : ∀ i j, P i j → i ∈ A)
    (hA : A.card ≤ 3) : Fills P := by
  intro d sy di ro ed
  let c : Cycle P := ⟨d,sy,di,ro,ed⟩
  exact c.small sym ((Finset.card_le_card (c.supp_sub onA)).trans hA)

theorem fills_of_apex (sym : ∀ {i j}, P i j → P j i) (onA : ∀ i j, P i j → i ∈ A)
    (a : H) (h : ∀ i ∈ A, i ≠ a → P a i) : Fills P := by
  intro d sy di ro ed
  let c : Cycle P := ⟨d,sy,di,ro,ed⟩
  exact c.cone sym a fun i hi => h i (c.supp_sub onA hi)

theorem fills_four (sym : ∀ {i j}, P i j → P j i) (onA : ∀ i j, P i j → i ∈ A)
    (hA : A.card = 4) (hm : ¬TwoMatching A (activeComplement A P)) : Fills P := by
  classical
  intro d sy di ro ed
  let c : Cycle P := ⟨d,sy,di,ro,ed⟩
  by_cases hs : c.supp.card ≤ 3
  · exact c.small sym hs
  have eq : c.supp = A := Finset.eq_of_subset_of_card_le (c.supp_sub onA) (by omega)
  by_cases apex : ∃ a, Cycle.star A P a = A
  · obtain ⟨a,ha⟩ := apex
    apply c.cone sym a
    intro i hi ne
    have hmem : i ∈ Cycle.star A P a := ha.symm ▸ c.supp_sub onA hi
    exact (Finset.mem_filter.mp hmem).2.resolve_left ne
  apply False.elim <| hm <| matching_of_one hA (fun {i j} h =>
    ⟨h.2.1,h.1,h.2.2.1.symm,fun hp => h.2.2.2 (sym hp)⟩) (fun i h => h.2.2.1 rfl) (fun _ _ h => h.1) ?_
  intro i hi
  have h3 : 3 ≤ (Cycle.star A P i).card := by rw [← eq] at hi ⊢; exact c.three_star hi
  have sub : Cycle.star A P i ⊆ A := Finset.filter_subset _ _
  have lt : (Cycle.star A P i).card < A.card := Finset.card_lt_card (sub.ssubset_of_ne (fun he => apex ⟨i,he⟩))
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show (A \ Cycle.star A P i).card = 1 by
    rw [Finset.card_sdiff_of_subset sub]; omega)
  have onlyMissing (k : H) : activeComplement A P i k ↔ k = j := calc
    _ ↔ k ∈ A \ Cycle.star A P i := by simp [activeComplement, Cycle.star,hi,ne_comm]; tauto
    _ ↔ k = j := by rw [hj,Finset.mem_singleton]
  exact ⟨j,(onlyMissing _).mpr rfl,fun k hk => (onlyMissing k).mp hk⟩

/-- A spanning `K₂,₃` of nonedges; no hypotheses on either induced graph. -/
theorem fills_of_split (sym : ∀ {i j}, P i j → P j i) (B : Finset H) (hB : B.card = 2)
    (cross : ∀ a ∈ B, ∀ b, b ∉ B → ¬P a b) : Fills P := by
  classical
  intro d sy di ro ed
  let c : Cycle P := ⟨d,sy,di,ro,ed⟩
  have sub : c.supp ⊆ Bᶜ := by
    intro a ha; apply Finset.mem_compl.mpr; intro hab
    have st : Cycle.star c.supp P a ⊆ B := by
      intro b hb; rcases (Finset.mem_filter.mp hb).2 with rfl|hp
      · exact hab
      · exact not_not.mp (fun hn => cross a hab b hn hp)
    have := Finset.card_le_card st; have := c.three_star ha; omega
  apply c.small sym <| (Finset.card_le_card sub).trans ?_
  simp [Finset.card_compl,hB]

/-- Full pair relation on the collar's actual labels, including an empty palette. -/
theorem fills_full_active (A : Finset (Fin 5)) : Fills (fun i j => i ∈ A ∧ j ∈ A ∧ i ≠ j) := by
  have sy {i j : H} (h : i ∈ A ∧ j ∈ A ∧ i ≠ j) : j ∈ A ∧ i ∈ A ∧ j ≠ i := ⟨h.2.1,h.1,h.2.2.symm⟩
  rcases A.eq_empty_or_nonempty with he|⟨a,ha⟩
  · exact fills_le_three sy (fun _ _ h => h.1) (by simp [he])
  · exact fills_of_apex sy (fun _ _ h => h.1) a fun i hi hn => ⟨ha,hi,hn.symm⟩

/-- Adapter for the actual weak-pair classifications: `ends` records precisely
that a weak edge is off-diagonal and both endpoints are incident. No geometric
properties of either relation are used. -/
theorem fills_strong_active (A : Finset H) (W : H → H → Prop)
    (sym : ∀ {i j}, W i j → W j i) (ends : ∀ i j, W i j → i ∈ A ∧ j ∈ A ∧ i ≠ j)
    (four : A.card = 4 → ¬TwoMatching A W)
    (five : A.card = 5 → (∃ e, ∀ b, ¬W e b) ∨
      ∃ B : Finset H, B.card = 2 ∧ ∀ a ∈ B, ∀ b, b ∉ B → W a b) :
    Fills (fun i j => i ∈ A ∧ j ∈ A ∧ i ≠ j ∧ ¬W i j) := by
  classical
  let P := activeComplement A W
  have sy {i j} (h : P i j) : P j i := ⟨h.2.1,h.1,h.2.2.1.symm,fun h' => h.2.2.2 (sym h')⟩
  have onA (i j) (h : P i j) : i ∈ A := h.1
  by_cases sm : A.card ≤ 3
  · exact fills_le_three sy onA sm
  by_cases eq : A.card = 4
  · apply fills_four sy onA eq
    have dbl : activeComplement A P = W := by
      funext i j; apply propext; simp only [P,activeComplement]; specialize ends i j; tauto
    rw [dbl]; exact four eq
  have le := Finset.card_le_univ A; simp only [Fintype.card_fin] at le
  have h5 : A.card = 5 := by omega
  have allA : A = Finset.univ := Finset.eq_of_subset_of_card_le A.subset_univ (by simp [h5])
  rcases five h5 with ⟨a,ha⟩ | ⟨B,hB,cross⟩
  · exact fills_of_apex sy onA a fun i hi hn => ⟨by simp [allA],hi,hn.symm,ha i⟩
  · exact fills_of_split sy B hB fun a ha b hb hp => hp.2.2.2 (cross a ha b hb)

/-- Predicate form: with `L i := x ∈ F i`, the last two arguments have exactly
 the shapes of `not_hasMatch hF x` and `fivefold_weak_graph hF`. -/
theorem fills_strong_of_classification (L : H → Prop) (W : H → H → Prop)
    (sym : ∀ {i j}, W i j → W j i) (ends : ∀ i j, W i j → L i ∧ L j ∧ i ≠ j)
    (four : ¬∃ e : Equiv.Perm H, (∀ i, L (e i) ↔ i ≠ 4) ∧ ∀ i j, W (e i) (e j) ↔
      ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2)))
    (five : (∀ i, L i) → (∃ e, ∀ b, ¬W e b) ∨
      ∃ B : Finset H, B.card = 2 ∧ ∀ a ∈ B, ∀ b, b ∉ B → W a b) :
    Fills (fun i j => L i ∧ L j ∧ i ≠ j ∧ ¬W i j) := by
  classical
  let A := Finset.univ.filter L
  have mem (i) : i ∈ A ↔ L i := by simp [A]
  simpa only [mem] using fills_strong_active A W sym
    (fun i j h => ⟨(mem _).mpr (ends i j h).1,(mem _).mpr (ends i j h).2.1,(ends i j h).2.2⟩)
    (fun _ ⟨e,ha,hw⟩ => four ⟨e,fun i => (mem _).symm.trans (ha i),hw⟩)
    (fun h5 => five fun i => (mem _).mp (by
      have eq : A = Finset.univ := Finset.eq_of_subset_of_card_le A.subset_univ (by simp [h5])
      simp [eq]))

end HNSix.Degree
