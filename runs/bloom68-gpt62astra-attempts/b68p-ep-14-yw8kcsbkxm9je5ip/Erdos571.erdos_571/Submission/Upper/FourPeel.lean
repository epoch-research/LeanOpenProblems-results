import Submission.Upper.FourBasic

/-! Two deletion rules on incidences `(sink,source)`. The return certificate
colors *all* sink-rule deletions in reverse deletion order, including those
before and after a source-rule deletion. -/

namespace Erdos571.Local.Four
open Finset Batch

variable {V : Type}

open Classical in
def Compatible (R : V → V → Finset V) (g : ℕ) (e f : V × V) :=
  e.1 = f.1 ∧ e.2 ≠ f.2 ∧ g ≤ (R e.1 e.2 ∩ R f.1 f.2).card

lemma Compatible.symm {R : V → V → Finset V} {g : ℕ} {e f : V × V} (h : Compatible R g e f) : Compatible R g f e := by
  classical exact ⟨h.1.symm,h.2.1.symm,by rw [inter_comm]; exact h.2.2⟩

structure Firm (R : V → V → Finset V) (g : ℕ) (T : Finset (V × V)) : Prop where
  source : ∀ e ∈ T, g ≤ (binAt T Prod.snd e.2).card
  sink : ∀ e ∈ T, g ≤ (Pool.nbr T (Compatible R g) e).card

open Classical in
def Charged (R : V → V → Finset V) (g : ℕ) (T : Finset (V × V)) (col : V × V → Option (Fin g)) :=
  (∀ u, (T.filter fun e ↦ e.2 = u ∧ col e = none).card ≤ g) ∧
  ∀ e ∈ T, ∀ f ∈ T, Compatible R g e f → ∀ i, col e = some i → col f ≠ some i

/-- Either a nonempty firm subsystem, or a bounded source charge and `g`
independent classes at each sink. This version needs no choice of a
canonical peeling order. -/
theorem peel_or_color (R : V → V → Finset V) (g : ℕ) (T : Finset (V × V)) :
    (∃ P ⊆ T, P.Nonempty ∧ Firm R g P) ∨ ∃ col, Charged R g T col := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | nn
    · exact Or.inr ⟨fun _ ↦ none,by simp [Charged]⟩
    by_cases src : ∀ e ∈ T, g ≤ (binAt T Prod.snd e.2).card
    · by_cases sink : ∀ e ∈ T, g ≤ (Pool.nbr T (Compatible R g) e).card
      · exact Or.inl ⟨T,Subset.rfl,nn,⟨src,sink⟩⟩
      push Not at sink
      obtain ⟨e,he,small⟩ := sink
      let S := T.erase e
      rcases ih S (erase_ssubset he) with ⟨P,sub,np,firm⟩ | ⟨col,cost,ind⟩
      · exact Or.inl ⟨P,sub.trans (erase_subset ..),np,firm⟩
      let used := (Pool.nbr T (Compatible R g) e).image col
      have size : used.card < (univ.image (@some (Fin g))).card := by
        rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]; exact card_image_le.trans_lt small
      obtain ⟨tag,ht,miss⟩ := exists_mem_notMem_of_card_lt_card size
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      let c := Function.update col e (some i)
      have fresh {f : V × V} (hf : f ∈ T) (rel : Compatible R g e f) : col f ≠ some i := fun eq ↦
        miss (eq ▸ mem_image_of_mem _ (Pool.mem_nbr.mpr ⟨hf,rel⟩))
      refine Or.inr ⟨c,fun u ↦ (card_le_card ?_).trans (cost u),?_⟩
      · intro f hf
        obtain ⟨hm,hu,hn⟩ := mem_filter.mp hf
        have ne : f ≠ e := by rintro rfl; simp [c] at hn
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hm⟩,hu,by simpa [c,ne] using hn⟩
      · intro p hp q hq rel j cp cq
        by_cases pe : p = e
        · subst p; have qe : q ≠ e := fun eq ↦ rel.2.1 (congrArg Prod.snd eq.symm)
          have ji : i = j := by simpa [c] using cp
          exact fresh hq rel (by simpa [c,qe,← ji] using cq)
        by_cases qe : q = e
        · subst q; have ji : i = j := by simpa [c] using cq
          exact fresh hp rel.symm (by simpa [c,pe,← ji] using cp)
        exact ind _ (mem_erase.mpr ⟨pe,hp⟩) _ (mem_erase.mpr ⟨qe,hq⟩) rel j (by simpa [c,pe] using cp) (by simpa [c,qe] using cq)
    · push Not at src; obtain ⟨e,he,small⟩ := src
      let S := T.filter fun f ↦ f.2 ≠ e.2
      have sub : S ⊆ T := filter_subset ..
      have ssub : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq ↦ (mem_filter.mp (eq ▸ he : e ∈ S)).2 rfl⟩
      rcases ih S ssub with ⟨P,inc,np,firm⟩ | ⟨col,cost,ind⟩
      · exact Or.inl ⟨P,inc.trans sub,np,firm⟩
      let c (f : V × V) := if f.2 = e.2 then none else col f
      refine Or.inr ⟨c,?_,?_⟩
      · intro u
        rcases eq_or_ne u e.2 with rfl | ne
        · exact (card_le_card (fun f hf ↦ mem_bin.mpr ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2.1⟩)).trans small.le
        apply le_trans _ (cost u); apply card_le_card
        intro f hf; obtain ⟨hm,hu,hn⟩ := mem_filter.mp hf
        have diff : f.2 ≠ e.2 := fun eq ↦ ne (hu.symm.trans eq)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,diff⟩,hu,by simpa [c,diff] using hn⟩
      · intro p hp q hq rel i cp cq
        have pn : p.2 ≠ e.2 := fun eq ↦ by simp [c,eq] at cp
        have qn : q.2 ≠ e.2 := fun eq ↦ by simp [c,eq] at cq
        exact ind _ (mem_filter.mpr ⟨hp,pn⟩) _ (mem_filter.mpr ⟨hq,qn⟩) rel i (by simpa [c,pn] using cp) (by simpa [c,qn] using cq)

end Erdos571.Local.Four
