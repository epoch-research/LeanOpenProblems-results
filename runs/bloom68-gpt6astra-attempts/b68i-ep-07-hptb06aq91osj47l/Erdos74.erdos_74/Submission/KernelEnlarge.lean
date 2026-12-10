import Submission.KernelColoring

/-! A finite enlargement that increases a witnessed defect budget by one. -/

namespace E74
namespace Kernel

open SimpleGraph
universe u
variable {V : Type u}

/-- A total representative of a coloring on a finite vertex set. -/
noncomputable def extendColor (T : Finset V) (q : {v // v ∈ T} → Bool) : V → Bool := by
  classical
  exact fun v => if h : v ∈ T then q ⟨v,h⟩ else false

@[simp] lemma extendColor_mem (T : Finset V) (q : {v // v ∈ T} → Bool)
    (v : V) (h : v ∈ T) : extendColor T q v = q ⟨v,h⟩ := by
  classical
  simp [extendColor, h]

lemma enlarge [Finite V] (G : SimpleGraph V) (p : V → Bool)
    (S T : Finset V) (s D k : ℕ) (hs : S.card ≤ s) (hST : S ⊆ T)
    (hdef : ∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S)
    (cover : ∀ v : V, ∃ t : V, t ∈ S ∧ ∃ w : (goodGraph G p).Walk v t, w.length ≤ D)
    (hT : k ≤ beta (G.induce (T : Set V))) (hG : k < beta G) :
    ∃ U : Finset V, T ⊆ U ∧
      U.card ≤ T.card + 2 ^ T.card * ((2 * D + 1) * (s + 2 * k + 1) + 1) ∧
      k + 1 ≤ beta (G.induce (U : Set V)) := by
  classical
  let L := (2 * D + 1) * (s + 2 * k + 1)
  let C := {v // v ∈ T} → Bool
  have hretain (c : C) : ∃ R : Finset V, R.card ≤ L + 1 ∧
      ∀ (U : Finset V), T ⊆ U → R ⊆ U → ∀ (r : V → Bool),
        (∀ v ∈ T, extendColor T c v = r v) →
        k + 1 ≤ (localDefects G U r).card := by
    let q := extendColor T c
    have hkq : k ≤ (localDefects G T q).card := by
      rw [localDefects_card]
      exact hT.trans (beta_le_cost _ _)
    by_cases hlow : (localDefects G T q).card ≤ k
    · obtain ⟨a,ha,b,hb,w,hw,hne⟩ := exists_obstruction G p q S T D hST hdef cover
        (hlow.trans_lt hG)
      have hlen : w.length ≤ L := hw.trans (Nat.mul_le_mul_left _ (by omega))
      refine ⟨w.support.toFinset, ?_, ?_⟩
      · exact w.support.toFinset_card_le.trans (by simpa using Nat.add_le_add_right hlen 1)
      · intro U hTU hRU r heq
        have hh := obstruction_strict hST hTU heq ha hb w
          (fun v hv => hRU (List.mem_toFinset.mpr hv)) hne
        exact Nat.succ_le_of_lt (hkq.trans_lt hh)
    · refine ⟨∅, by simp, ?_⟩
      intro U hTU _ r heq
      have hh := Finset.card_le_card (localDefects_mono (G := G) hTU heq)
      exact (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlow)).trans hh
  choose R hRcard hR using hretain
  let U := T ∪ (Finset.univ : Finset C).biUnion R
  have hTU : T ⊆ U := Finset.subset_union_left
  have hRU (c : C) : R c ⊆ U := by
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,hv⟩)
  refine ⟨U,hTU,?_,?_⟩
  · have hcount : Fintype.card C = 2 ^ T.card := by simp [C]
    calc
      U.card ≤ T.card + ((Finset.univ : Finset C).biUnion R).card := Finset.card_union_le ..
      _ ≤ T.card + (Finset.univ : Finset C).card * (L + 1) :=
        Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ (fun c _ => hRcard c)) _
      _ = T.card + 2 ^ T.card * ((2 * D + 1) * (s + 2 * k + 1) + 1) := by
        simp only [Finset.card_univ, hcount, L]
  · obtain ⟨cU,hcU⟩ := exists_optimal (G.induce (U : Set V))
    let r := extendColor U cU
    let c : C := fun v => r v.val
    have heq : ∀ v ∈ T, extendColor T c v = r v := by
      intro v hv
      exact extendColor_mem T c v hv
    have hh := hR c U hTU (hRU c) r heq
    have hr : (localDefects G U r).card = beta (G.induce (U : Set V)) := by
      rw [localDefects_card]
      convert hcU using 1
      congr 1
      funext v
      exact extendColor_mem U cU v.val v.property
    exact hr ▸ hh

end Kernel
end E74
