import FormalConjecturesUtil

/-! Greedy containment of finite trees in graphs with sufficiently high minimum degree. -/
open SimpleGraph
namespace Erdos571.TreeEmbedding
universe u v

theorem isContained_of_degree_ge {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] [Nonempty W]
    (T : SimpleGraph V) (G : SimpleGraph W) [DecidableRel G.Adj]
    (hT : T.IsTree) (hdeg : ∀ w, Fintype.card V ≤ G.degree w) : T ⊑ G := by
  classical
  have aux : ∀ n : ℕ, ∀ (U : Type u) [Fintype U] (S : SimpleGraph U),
      Fintype.card U = n → S.IsTree →
      (∀ w, Fintype.card U ≤ G.degree w) → S ⊑ G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U _ S hcard hS hdegree
      rcases subsingleton_or_nontrivial U with hU | hU
      · let := hU
        refine ⟨⟨⟨fun _ => Classical.arbitrary W, ?_⟩, ?_⟩⟩
        · intro a b hab
          exact (hab.ne (Subsingleton.elim a b)).elim
        · intro a b _
          exact Subsingleton.elim a b
      · let := hU
        obtain ⟨l, hl⟩ := hS.exists_vert_degree_one_of_nontrivial
        let C : Set U := {l}ᶜ
        have hsmall : Fintype.card C < Fintype.card U :=
          Fintype.card_subtype_lt (x := l) (by simp [C])
        have hC : (S.induce C).IsTree :=
          ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hl,
            hS.isAcyclic.induce C⟩
        obtain ⟨f⟩ := ih (Fintype.card C) (by omega) C (S.induce C) rfl hC
          (fun w => hsmall.le.trans (hdegree w))
        obtain ⟨p, hp, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
        have hpC : p ∈ C := by simpa [C] using hp.ne.symm
        let p' : C := ⟨p, hpC⟩
        let used : Finset W := Finset.univ.image f
        have hused : used.card ≤ Fintype.card C := by
          exact (Finset.card_image_le).trans_eq (Finset.card_univ)
        have hroom : used.card < (G.neighborFinset (f p')).card :=
          (hused.trans_lt hsmall).trans_le (hdegree (f p'))
        obtain ⟨w, hwmem, hwfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hroom
        have hw : G.Adj (f p') w := by simpa using hwmem
        have hfresh : ∀ c : C, f c ≠ w := by
          intro c hc
          exact hwfresh (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)
        let e : U → W := fun a =>
          if ha : a = l then w else f ⟨a, by simpa [C] using ha⟩
        refine ⟨⟨⟨e, ?_⟩, ?_⟩⟩
        · intro a b hab
          by_cases ha : a = l
          · subst a
            have hb : b = p := hunique b hab
            subst b
            simpa [e, p', hp.ne.symm] using hw.symm
          · by_cases hb : b = l
            · subst b
              have hap : a = p := hunique a hab.symm
              subst a
              simpa [e, p', hp.ne.symm] using hw
            · have haC : a ∈ C := by simpa [C] using ha
              have hbC : b ∈ C := by simpa [C] using hb
              have hadj : G.Adj (f ⟨a, haC⟩) (f ⟨b, hbC⟩) := f.toHom.map_adj hab
              simpa [e, ha, hb] using hadj
        · intro a b hab
          by_cases ha : a = l
          · subst a
            by_cases hb : b = l
            · exact hb.symm
            · have hbC : b ∈ C := by simpa [C] using hb
              have hwb : w = f ⟨b, hbC⟩ := by simpa [e, hb] using hab
              exact (hfresh ⟨b, hbC⟩ hwb.symm).elim
          · by_cases hb : b = l
            · subst b
              have haC : a ∈ C := by simpa [C] using ha
              have haw : f ⟨a, haC⟩ = w := by simpa [e, ha] using hab
              exact (hfresh ⟨a, haC⟩ haw).elim
            · have haC : a ∈ C := by simpa [C] using ha
              have hbC : b ∈ C := by simpa [C] using hb
              have hf : f ⟨a, haC⟩ = f ⟨b, hbC⟩ := by simpa [e, ha, hb] using hab
              exact congrArg Subtype.val (f.injective hf)
  exact aux (Fintype.card V) V T rfl hT hdeg
end Erdos571.TreeEmbedding

