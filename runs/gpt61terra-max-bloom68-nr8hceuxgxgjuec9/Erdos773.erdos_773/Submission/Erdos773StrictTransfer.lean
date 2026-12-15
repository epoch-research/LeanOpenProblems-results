import Submission.Erdos773TwoColor
import Mathlib

/-!
A strict additive improvement of the two-color transfer.  The critical-vertex
argument is elementary.  It does not produce a large four-distinct-free root
set and does not improve the known Erdős 773 lower exponent.
-/

namespace Erdos773StrictTransfer

open Erdos773Diagonal Erdos773TwoColor

/-- An edge of size at least three has at most one vertex whose color is
    different from every other color on the edge. -/
theorem singleton_color_unique {α : Type*} [DecidableEq α]
    (e : Finset α) (hcard : 2 < e.card) (p : α → Prop) (v w : α)
    (_hv : v ∈ e) (hw : w ∈ e)
    (hvcrit : ∀ x ∈ e, x ≠ v → (p x ↔ ¬ p v))
    (hwcrit : ∀ x ∈ e, x ≠ w → (p x ↔ ¬ p w)) :
    v = w := by
  classical
  by_contra hvw
  have he_not : ¬ e ⊆ ({v,w} : Finset α) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    have hpair : ({v,w} : Finset α).card ≤ 2 := by simp [hvw]
    omega
  obtain ⟨z,hze,hznot⟩ := Finset.not_subset.mp he_not
  have hzv : z ≠ v := by
    intro h; apply hznot; simp [h]
  have hzw : z ≠ w := by
    intro h; apply hznot; simp [h]
  have hvw' : w ≠ v := Ne.symm hvw
  have h1 := hvcrit w hw hvw'
  have h2 := hvcrit z hze hzv
  have h3 := hwcrit z hze hzw
  tauto

/-- A properly two-colored finite hypergraph with fewer edges than vertices
    and edges of size at least three has an independent set larger than half
    its vertex set. -/
theorem two_color_strict_independent {α : Type*} [DecidableEq α]
    (V : Finset α) (E : Finset (Finset α))
    (_hEV : ∀ e ∈ E, e ⊆ V) (hE3 : ∀ e ∈ E, 2 < e.card)
    (hless : E.card < V.card)
    (C : Finset α) (hCV : C ⊆ V)
    (hcolor : ∀ e ∈ E, ¬ e ⊆ C ∧ ¬ e ⊆ V \ C) :
    ∃ T : Finset α, T ⊆ V ∧ (∀ e ∈ E, ¬ e ⊆ T) ∧ V.card < 2*T.card := by
  classical
  let D := V \ C
  have hDV : D ⊆ V := Finset.sdiff_subset
  have hsum : D.card + C.card = V.card := by
    simpa [D,Finset.inter_eq_right.mpr hCV] using Finset.card_sdiff_add_card_inter V C
  by_cases hDC : D.card < C.card
  · exact ⟨C,hCV,fun e he => (hcolor e he).1,by omega⟩
  by_cases hCD : C.card < D.card
  · exact ⟨D,hDV,fun e he => (hcolor e he).2,by omega⟩
  have hbal : C.card = D.card := by omega
  let Bad : Finset α := V.filter fun v =>
    ∃ e ∈ E, v ∈ e ∧ ∀ w ∈ e, w ≠ v → (w ∈ C ↔ v ∉ C)
  have hBadV : Bad ⊆ V := Finset.filter_subset _ _
  have hwit (v : {x // x ∈ Bad}) :
      ∃ e ∈ E, v.val ∈ e ∧
        ∀ w ∈ e, w ≠ v.val → (w ∈ C ↔ v.val ∉ C) :=
    (Finset.mem_filter.mp v.property).2
  let chosen (v : {x // x ∈ Bad}) : {e // e ∈ E} :=
    ⟨Classical.choose (hwit v), (Classical.choose_spec (hwit v)).1⟩
  have hchosen (v : {x // x ∈ Bad}) : v.val ∈ (chosen v).val ∧
      ∀ w ∈ (chosen v).val, w ≠ v.val → (w ∈ C ↔ v.val ∉ C) :=
    (Classical.choose_spec (hwit v)).2
  have hinj : Function.Injective chosen := by
    intro v w heq
    apply Subtype.ext
    have hedge : (chosen v).val = (chosen w).val := congrArg Subtype.val heq
    have hwprop := hchosen w
    rw [← hedge] at hwprop
    exact singleton_color_unique (chosen v).val (hE3 _ (chosen v).property)
      (fun x => x ∈ C) v.val w.val (hchosen v).1 hwprop.1
      (hchosen v).2 hwprop.2
  have hBadcard : Bad.card ≤ E.card := by
    have h := Fintype.card_le_of_injective chosen hinj
    simpa using h
  have hBadproper : Bad ⊂ V := by
    apply Finset.ssubset_iff_of_subset hBadV |>.2
    have hlt : Bad.card < V.card := lt_of_le_of_lt hBadcard hless
    exact Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨v,hvV,hvBad⟩ := Finset.exists_of_ssubset hBadproper
  by_cases hvC : v ∈ C
  · have hvD : v ∉ D := by simp [D,hvC]
    have hsub : insert v D ⊆ V := Finset.insert_subset hvV hDV
    have havoid : ∀ e ∈ E, ¬ e ⊆ insert v D := by
      intro e he heT
      have hve : v ∈ e := by
        by_contra hvne
        have heD : e ⊆ D := by
          intro w hw
          have hwT := heT hw
          rcases Finset.mem_insert.mp hwT with h | h
          · subst w; exact (hvne hw).elim
          · exact h
        exact (hcolor e he).2 heD
      apply hvBad
      apply Finset.mem_filter.mpr
      refine ⟨hvV,e,he,hve,?_⟩
      intro w hw hwne
      have hwD : w ∈ D := by
        rcases Finset.mem_insert.mp (heT hw) with h | h
        · exact (hwne h).elim
        · exact h
      have hwnC : w ∉ C := (Finset.mem_sdiff.mp hwD).2
      simp [hwnC,hvC]
    refine ⟨insert v D,hsub,havoid,?_⟩
    rw [Finset.card_insert_of_notMem hvD]
    omega
  · have hsub : insert v C ⊆ V := Finset.insert_subset hvV hCV
    have havoid : ∀ e ∈ E, ¬ e ⊆ insert v C := by
      intro e he heT
      have hve : v ∈ e := by
        by_contra hvne
        have heC : e ⊆ C := by
          intro w hw
          rcases Finset.mem_insert.mp (heT hw) with h | h
          · subst w; exact (hvne hw).elim
          · exact h
        exact (hcolor e he).1 heC
      apply hvBad
      apply Finset.mem_filter.mpr
      refine ⟨hvV,e,he,hve,?_⟩
      intro w hw hwne
      have hwC : w ∈ C := by
        rcases Finset.mem_insert.mp (heT hw) with h | h
        · exact (hwne h).elim
        · exact h
      simp [hwC,hvC]
    refine ⟨insert v C,hsub,havoid,?_⟩
    rw [Finset.card_insert_of_notMem hvC]
    omega

/-- Every nonempty weak Sidon set of naturals contains an ordinary Sidon
    subset strictly larger than half of it. -/
theorem fourfree_to_sidon_strict (S : Finset ℕ) (hS : S.Nonempty)
    (h4 : FourDistinctFree (S : Set ℕ)) :
    ∃ T : Finset ℕ, T ⊆ S ∧ IsSidon (T : Set ℕ) ∧ S.card < 2*T.card := by
  classical
  have hEV : ∀ e ∈ apEdges S, e ⊆ S := by
    intro e he
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
  have hE3 : ∀ e ∈ apEdges S, 2 < e.card := by
    intro e he
    obtain ⟨a,b,c,hab,hbc,hac,heq,rfl⟩ := (Finset.mem_filter.mp he).2
    simp [hab,hbc,hac]
  have hsparse : ∀ U : Finset ℕ, U ⊆ S → U.Nonempty →
      ((apEdges S).filter fun e => e ⊆ U).card < U.card := by
    intro U hUS hUne
    rw [apEdges_restrict S U hUS]
    apply apEdges_card_lt U hUne
    intro a ha b hb c hc d hd
    exact h4 a (hUS ha) b (hUS hb) c (hUS hc) d (hUS hd)
  obtain ⟨C,hCS,hcolor⟩ := sparse_hypergraph_two_color S (apEdges S)
    hEV (fun e he => Finset.card_pos.mp (by have := hE3 e he; omega)) hsparse
  obtain ⟨T,hTS,havoid,hcard⟩ := two_color_strict_independent S (apEdges S)
    hEV hE3 (apEdges_card_lt S hS h4) C hCS hcolor
  exact ⟨T,hTS,sidon_of_avoids_apEdges S T h4 hTS havoid,hcard⟩

/-- The strict extremal comparison holds for every nonempty finite ambient set. -/
theorem maxFourDistinctFree_add_one_le_twice_sidon (S : Finset ℕ)
    (hS : S.Nonempty) :
    maxFourDistinctFreeCard S + 1 ≤ 2*Finset.maxSidonSubsetCard S := by
  classical
  let P := S.powerset.filter fun T : Finset ℕ => FourDistinctFree (T : Set ℕ)
  have he : (∅ : Finset ℕ) ∈ P := by dsimp [P,FourDistinctFree]; simp
  obtain ⟨U,hUP,hmax⟩ := Finset.exists_mem_eq_sup P ⟨∅,he⟩ Finset.card
  have hsub : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hUP).1
  have h4 : FourDistinctFree (U : Set ℕ) := (Finset.mem_filter.mp hUP).2
  obtain ⟨x,hx⟩ := hS
  have hsing : ({x} : Finset ℕ) ∈ P := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),?_⟩
    intro a ha b hb c hc d hd hab
    have hae : a=x := by simpa using ha
    have hbe : b=x := by simpa using hb
    exact (hab (hae.trans hbe.symm)).elim
  have hUpos : 0 < U.card := by
    have hle : ({x} : Finset ℕ).card ≤ P.sup Finset.card := Finset.le_sup hsing
    rw [hmax] at hle
    simpa using hle
  have hUne : U.Nonempty := Finset.card_pos.mp hUpos
  obtain ⟨T,hTU,hTsid,hcard⟩ := fourfree_to_sidon_strict U hUne h4
  have hTmax : T.card ≤ Finset.maxSidonSubsetCard S := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTU.trans hsub),hTsid⟩
  have hmax' : maxFourDistinctFreeCard S = U.card := by
    change P.sup Finset.card = U.card
    exact hmax
  rw [hmax']
  omega

/-- Strict transfer for a nonempty finite family of roots. -/
theorem roots_fourfree_to_sidon_strict (A : Finset ℕ) (hA : A.Nonempty)
    (hroot : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a≠b → a≠c → a≠d → b≠c → b≠d → c≠d → a^2+b^2≠c^2+d^2) :
    ∃ B : Finset ℕ, B ⊆ A ∧
      IsSidon (((B.image (fun n : ℕ => n^2)) : Finset ℕ) : Set ℕ) ∧
      A.card < 2*B.card := by
  classical
  let sq : ℕ → ℕ := fun n => n^2
  let S := A.image sq
  have hinj : Function.Injective sq := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  have hS : S.Nonempty := hA.image sq
  have hS4 : FourDistinctFree (S : Set ℕ) := by
    intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw heq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    have hab : a≠b := by intro h; exact hxy (congrArg sq h)
    have hac : a≠c := by intro h; exact hxz (congrArg sq h)
    have had : a≠d := by intro h; exact hxw (congrArg sq h)
    have hbc : b≠c := by intro h; exact hyz (congrArg sq h)
    have hbd : b≠d := by intro h; exact hyw (congrArg sq h)
    have hcd : c≠d := by intro h; exact hzw (congrArg sq h)
    exact (hroot a ha b hb c hc d hd hab hac had hbc hbd hcd) heq
  obtain ⟨T,hTS,hTsid,hTcard⟩ := fourfree_to_sidon_strict S hS hS4
  let B : Finset ℕ := A.filter fun n => sq n ∈ T
  have hBT : B.image sq = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp (hTS hy)
      apply Finset.mem_image.mpr
      refine ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,hxy⟩
      simpa [hxy] using hy
  have hScard : S.card=A.card := Finset.card_image_of_injective A hinj
  have hBcard : T.card=B.card := by
    rw [← hBT, Finset.card_image_of_injective B hinj]
  refine ⟨B,Finset.filter_subset _ _,?_,?_⟩
  · simpa [sq,hBT] using hTsid
  · simpa [hScard,hBcard] using hTcard

end Erdos773StrictTransfer
