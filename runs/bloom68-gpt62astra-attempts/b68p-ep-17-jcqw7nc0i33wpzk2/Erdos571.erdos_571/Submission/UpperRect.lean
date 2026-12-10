import Submission.UpperPath

namespace E571.UpperProof
open Finset

/-- A quantitative common-neighborhood lemma for an unbalanced dense relation.
`H` bounds the large side and `D` the small side. No parameter for path multiplicity
occurs in the output loss. -/
theorem rectangle {A B : Type*} (U : Finset A) (V : Finset B) (E : Finset (A × B))
    (he : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ V) (D H M s : ℕ) (hD : 0<D) (hH : 0<H)
    (hu : U.card ≤ D) (hv : V.card ≤ H) (hbig : H*D ≤ M*E.card) (hd : 4*M*s ≤ D) :
    ∃ (S : Finset A) (Z : Finset B), S ⊆ U ∧ Z ⊆ V ∧ S.card=s ∧
      H ≤ (2*M*(4*M)^s)*Z.card ∧ ∀ u ∈ S, ∀ z ∈ Z, (u,z) ∈ E := by
  classical
  let col (z : B) := U.filter (fun u => (u,z) ∈ E)
  have hcols : E.card ≤ ∑ z ∈ V, (col z).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := V) (fun e h => (he _ h).2)]
    apply sum_le_sum; intro z _; apply count_maps (f := Prod.fst)
    · rintro ⟨u,v⟩ h; obtain ⟨hm,eq⟩ := mem_filter.mp h; change v=z at eq; subst v; exact mem_filter.mpr ⟨(he _ hm).1,hm⟩
    · intro e h f hf eq; exact Prod.ext eq ((mem_filter.mp h).2.trans (mem_filter.mp hf).2.symm)
  let hi (z : B) := D ≤ 2*M*(col z).card
  let V' := V.filter hi
  have hh : H ≤ 2*M*V'.card := by
    apply Nat.le_of_mul_le_mul_right (c := D) _ hD
    have hlow : ∀ z ∈ V, (2*M)*(col z).card ≤ D + (if hi z then (2*M)*D else 0) := by
      intro z _; split_ifs with h
      · exact le_add_left (Nat.mul_le_mul_left _ ((card_filter_le ..).trans hu))
      · simp only [Nat.add_zero]; exact le_of_not_ge h
    have hc := sum_le_sum hlow
    rw [←mul_sum,sum_add_distrib] at hc
    rw [←sum_filter (s := V) hi (fun _ => (2*M)*D)] at hc
    simp only [sum_const, Nat.nsmul_eq_mul] at hc
    have hc' : (2*M)*E.card ≤ H*D + V'.card*((2*M)*D) :=
      (Nat.mul_le_mul_left _ hcols).trans (hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hv) _))
    have hbig' := Nat.mul_le_mul_left 2 hbig
    calc H*D ≤ V'.card*((2*M)*D) := by rw [Nat.mul_assoc] at hc'; omega
         _ = _ := by ring
  have hune : U.Nonempty := by
    obtain ⟨e,he'⟩ := card_pos.mp (show 0<E.card by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hbig; omega)
    exact ⟨e.1,(he _ he').1⟩
  suffices aux : ∀ n ≤ s, ∃ (S : Finset A) (Z : Finset B), S ⊆ U ∧ Z ⊆ V' ∧ S.card=n ∧
      H ≤ (2*M*(4*M)^n)*Z.card ∧ ∀ u ∈ S, ∀ z ∈ Z, (u,z) ∈ E by
    obtain ⟨S,Z,hS,hZ,hs,hn,hr⟩ := aux s le_rfl
    exact ⟨S,Z,hS,hZ.trans (filter_subset ..),hs,hn,hr⟩
  intro n hn; induction n with
  | zero => exact ⟨∅,V',empty_subset _,Subset.rfl,rfl,by simpa using hh,by simp⟩
  | succ n ih =>
    obtain ⟨S,Z,hS,hZ,hs,hn',hrel⟩ := ih (by omega)
    let edge (u : A) (z : B) := u ∉ S ∧ (u,z)∈E
    let nb (u : A) := Z.filter (edge u)
    let ng (z : B) := U.filter (fun u => edge u z)
    have hstep (z) (hz : z ∈ Z) : D ≤ (4*M)*(ng z).card := by
      have hc : col z \ S ⊆ ng z := by intro u hu; obtain ⟨h1,h2⟩ := mem_sdiff.mp hu; exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2,(mem_filter.mp h1).2⟩
      have hh := card_le_card_sdiff_add_card (s := col z) (t := S)
      have hcc := hh.trans (Nat.add_le_add_right (card_le_card hc) _)
      have h0 : D ≤ (2*M)*(col z).card := (mem_filter.mp (hZ hz)).2
      have h1 := h0.trans (Nat.mul_le_mul_left _ hcc)
      rw [Nat.mul_add,hs] at h1
      have h2 := (Nat.mul_le_mul_left (4*M) (show n ≤ s by omega)).trans hd
      have h3 : 4*M*(ng z).card = 2*((2*M)*(ng z).card) := by ring
      have h4 : 4*M*n = 2*((2*M)*n) := by ring
      omega
    have hcount : ∑ z ∈ Z, (ng z).card = ∑ u ∈ U, (nb u).card := by
      simp only [ng,nb,card_filter]; rw [sum_comm]
    obtain ⟨u,hu',hmax⟩ := U.exists_max_image (fun u => (nb u).card) hune
    have hh' := sum_le_sum hstep
    rw [←mul_sum,hcount] at hh'
    have ht := sum_le_sum hmax
    simp only [sum_const,Nat.nsmul_eq_mul] at hh' ht
    have hratio : Z.card ≤ (4*M)*(nb u).card := by
      apply Nat.le_of_mul_le_mul_right (c := D) _ hD
      calc Z.card * D ≤ _ := hh'
           _ ≤ _ := Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_right _ hu))
           _ = _ := by ring
    have hzpos : 0 < Z.card := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn'; omega
    obtain ⟨z,hzu⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (hzpos.trans_le hratio))
    have huS : u ∉ S := (mem_filter.mp hzu).2.1
    refine ⟨insert u S,nb u,insert_subset hu' hS,(filter_subset ..).trans hZ,by simp [huS,hs],?_,?_⟩
    · exact hn'.trans ((Nat.mul_le_mul_left _ hratio).trans_eq (by rw [pow_succ]; ring))
    · intro v h v' h'; rcases mem_insert.mp h with rfl|h
      · exact (mem_filter.mp h').2.2
      · exact hrel _ h _ (mem_filter.mp h').1
end E571.UpperProof
