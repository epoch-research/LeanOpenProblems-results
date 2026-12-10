import Submission.MaskInd
import Submission.RootMass6
import Submission.MaskFits
import Submission.Lubell

/-! # The rooted tree estimate

Sum the rank deficit of a rooted branch over all oriented graph edges, reserving the
second endpoint as a new vertex. Attaching a parent raises the bound by at most the
number of host vertices, by the pivotal identity. Branches sharing only the root add
their bounds by disjoint-witness subadditivity.
-/

namespace Erdos548.Rank
open Finset SimpleGraph RootMass6
open scoped Classical
noncomputable section

private def rankKernel (V : Type*) : Kernel V where
  tau := loss
  anti X P R h := by
    apply avg_mono
    intro s hs
    by_cases hP : P s
    · simp [bad, hP, h _ hs hP]
    · by_cases hR : R s <;> simp [bad, hP, hR]
  merge X P Q R _h h := loss_subadd X P Q R h
  piv X P _h := by
    change (∑ v ∈ X, (avg (X.erase v) (bad P) - avg (X.erase v) (fun s => bad P (insert v s)))) ≤ 1
    rw [pivot]
    by_cases he : P ∅ <;> by_cases ht : P X <;> simp [bad,he,ht]
  vanish X P h := by
    exact (avg_congr X _ (fun _ => 0) (by intro s hs; simp [bad,h _ hs])).trans (avg_const ..)
  full X P h := by
    exact (avg_congr X _ (fun _ => 1) (by intro s hs; simp [bad,h _ hs])).trans (avg_const ..)

private theorem rooted_mass_le {A V : Type*} [Fintype V] (T : SimpleGraph A) (hT : T.IsAcyclic)
    (G : SimpleGraph V) (M : Finset A) (r : A) (hr : r ∈ M) :
    mass G (rankKernel V) (Fits T G M r) ≤ (M.card-1 : ℚ) * (Fintype.card V : ℚ) := by
  classical
  apply MaskInd.forest_induction T hT
    (fun U a => mass G (rankKernel V) (Fits T G U a) ≤ (U.card-1 : ℚ) * (Fintype.card V : ℚ)) _ _ _ M r hr
  · intro a
    rw [mass_zero G (rankKernel V) (fun _ _ _ _ _ ↦ fits_singleton ..)]
    simp
  · intro U a b ha hb hs hU
    have h := mass_unary G (rankKernel V)
      (P := Fits T G U b) (R := Fits T G (insert a U) a)
      (fun _ _ _ hz f ↦ f.mono hz) (by
        intro u v huv S hS hf
        exact hf.addParent ha hb (fun {_} ↦ hs _) huv (fun hu ↦ by simpa [ground] using hS hu))
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    linarith
  · intro U W a haU haW ho hc hU hW
    have hlift : ∀ ⦃b c⦄, b ∈ U ∪ W → c ∈ U ∪ W → T.Adj b c →
        (b ∈ U ∧ c ∈ U) ∨ (b ∈ W ∧ c ∈ W) := by
      intro b c hb hd he
      rcases Finset.mem_union.mp hb with hb | hb <;> rcases Finset.mem_union.mp hd with hd | hd
      · exact .inl ⟨hb,hd⟩
      · rcases hc b hb c hd he with eq | eq
        · exact .inr ⟨eq ▸ haW,hd⟩
        · exact .inl ⟨hb,eq ▸ haU⟩
      · rcases hc c hd b hb he.symm with eq | eq
        · exact .inr ⟨hb,eq ▸ haW⟩
        · exact .inl ⟨eq ▸ haU,hd⟩
      · exact .inr ⟨hb,hd⟩
    have h := mass_merge G (rankKernel V)
      (P := Fits T G U a) (Q := Fits T G W a) (R := Fits T G (U ∪ W) a)
      (fun _ _ _ hz f ↦ f.mono hz) (by
        intro u v huv S hS S₁ hsub h₁ h₂
        have hf := h₁.merge h₂ haU haW (fun {b} hu hw ↦ by
          have hm := Finset.mem_inter.mpr ⟨hu,hw⟩
          rw [ho, mem_singleton] at hm
          exact hm) hlift Finset.disjoint_sdiff
        exact hf.mono (Finset.union_subset hsub Finset.sdiff_subset))
    have eqn := Finset.card_union_add_card_inter U W
    rw [ho,Finset.card_singleton] at eqn
    have eq' : ((U ∪ W).card:ℚ) + 1 = (U.card:ℚ) + (W.card:ℚ) := by exact_mod_cast eqn
    nlinarith only [h, hU, hW, congrArg (fun x : ℚ => x*(Fintype.card V:ℚ)) eq']

/-- A fresh neighbor of the root completes the leaf removed from the target. Thus if
no full tree copy exists, the deficit of its pruned rooted tree is one at every dart. -/
theorem dense_host_contains (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (h : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (ht : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let _ : Subsingleton (Fin (0+1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    let f : Fin (0+1) ↪ Fin n := Fin.castLEEmb hk
    exact ⟨⟨⟨f,fun {a b} hab ↦ (hab.ne (Subsingleton.elim a b)).elim⟩, f.injective⟩⟩
  | succ k =>
    by_contra hfree
    obtain ⟨l,hl⟩ := ht.exists_vert_degree_one_of_nontrivial
    obtain ⟨r,hr,honly⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
    let M := univ.erase l
    have hlM : l ∉ M := by simp [M]
    have hrM : r ∈ M := by simp [M,hr.ne.symm]
    have ins : insert l M = univ := insert_erase (mem_univ l)
    have full : mass G (rankKernel _) (Fits T G M r) = 2*(G.edgeSet.ncard:ℚ) := by
      apply mass_full
      intro u v huv S hS hfits
      have hf := hfits.addParent hlM hrM (fun {x} hx ha ↦ honly x ha) huv.symm
        (show v ∉ S from fun hh ↦ by simpa [ground] using hS hh)
      rw [ins] at hf
      exact hfree hf.contained
    have hle := rooted_mass_le T ht.isAcyclic G M r hrM
    have hcard : M.card = k+1 := by simp [M]
    rw [full,hcard,Fintype.card_fin] at hle
    push_cast at hle h
    linarith

end
end Erdos548.Rank
