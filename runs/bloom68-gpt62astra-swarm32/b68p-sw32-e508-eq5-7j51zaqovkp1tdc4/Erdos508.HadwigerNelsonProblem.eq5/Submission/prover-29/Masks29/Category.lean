import FormalConjecturesUtil

/-!
# Five upper semicontinuous masks: exclusion of an open three-support region
-/

open Set
open scoped Topology
namespace Reg29

private theorem five_sum (a b c : Fin 5) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ d e : Fin 5, ∀ f : Fin 5 → ℝ, ∑ i, f i = f a + f b + f c + f d + f e := by
  let s : Finset (Fin 5) := {a,b,c}
  have hcard : (Finset.univ \ s).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [s, hab, hbc, hac]
  obtain ⟨d,e,hde,he⟩ := Finset.card_eq_two.mp hcard
  refine ⟨d,e,fun f => ?_⟩
  have h := Finset.sum_sdiff (f := f) (Finset.subset_univ s)
  rw [he] at h
  simpa [s, hde, hab, hbc, hac, add_assoc, add_left_comm, add_comm] using h.symm

/-- Only *density* of the scalar mass inequalities is needed. In particular the singular
points at which a five-fold radial partition might fail to cover play no role. -/
theorem category_masks (F : Fin 5 → Set ℂ) (hF : ∀ i, IsClosed (F i))
    (h : Fin 5 → ℂ → ℝ) (usc : ∀ i, UpperSemicontinuous (h i))
    (hz : ∀ i, interior (F i) ⊆ closure {x | h i x = 0})
    (hmass : Dense {x : ℂ | 1 ≤ ∑ i, h i x ∧ ∀ i, h i x ≤ 1/2})
    (hnosat : ∀ (i : Fin 5) (W : Set ℂ), IsOpen W → W.Nonempty → ¬ ∀ x ∈ W, 1/2 ≤ h i x) :
    Dense {q : ℂ | ∃ a b, ∀ i : Fin 5, q ∈ F i → i = a ∨ i = b} := by
  classical
  have ht {a b c : Fin 5} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
      ¬ (interior (F a) ∩ interior (F b) ∩ interior (F c)).Nonempty := by
    intro hn
    obtain ⟨d,e,hde⟩ := five_sum a b c hab hbc hac
    let W := interior (F a) ∩ interior (F b) ∩ interior (F c)
    have hW : IsOpen W := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
    apply hnosat d W hW hn
    intro x hx
    by_contra! hlt
    let ε := (1/2 - h d x)/4
    have heps : 0 < ε := by dsimp [ε]; linarith
    let sub (i : Fin 5) : Set ℂ := {w | h i w < ε}
    let D := {w | h d w < 1/2 - 3*ε}
    have hoS (i) : IsOpen (sub i) := (usc i).isOpen_preimage ε
    have hoD : IsOpen D := (usc d).isOpen_preimage _
    have hxD : x ∈ D := by change h d x < 1/2 - 3 * ((1/2 - h d x)/4); linarith
    have pick {i U} (hU : IsOpen U) (hnU : U.Nonempty) (hsUi : U ⊆ interior (F i)) :
        (U ∩ sub i).Nonempty := by
      obtain ⟨y, hy⟩ := hnU
      obtain ⟨z, hzU, hz0 : h i z = 0⟩ := mem_closure_iff.mp (hz i (hsUi hy)) U hU hy
      exact ⟨z, hzU, (hz0 ▸ heps : h i z < ε)⟩
    have h₁ := pick (i := a) (hW.inter hoD) ⟨x, hx, hxD⟩ fun _ hz => hz.1.1.1
    have h₂ := pick (i := b) ((hW.inter hoD).inter (hoS a)) h₁ fun _ hz => hz.1.1.1.2
    have h₃ := pick (i := c) (((hW.inter hoD).inter (hoS a)).inter (hoS b)) h₂ fun _ hz => hz.1.1.1.2
    obtain ⟨z, ⟨⟨⟨⟨_, hzd⟩, hza⟩, hzb⟩, hzc⟩, hl, hu⟩ := hmass.inter_open_nonempty _
      ((((hW.inter hoD).inter (hoS a)).inter (hoS b)).inter (hoS c)) h₃
    have he := hu e
    rw [hde (fun i => h i z)] at hl
    change h d z < 1/2 - 3*ε at hzd
    change h a z < ε at hza
    change h b z < ε at hzb
    change h c z < ε at hzc
    linarith
  have hd : Dense (⋂ i, (frontier (F i))ᶜ) := by
    refine dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl) fun i x => ?_
    rw [closure_compl, interior_frontier (hF _)]
    exact id
  refine hd.mono ?_
  intro q hq
  have hqi (i : Fin 5) (hi : q ∈ F i) := (mem_interior_iff_notMem_frontier hi).mpr (mem_iInter.mp hq i)
  by_cases hq' : ∃ a, q ∈ F a
  · obtain ⟨a,ha⟩ := hq'
    by_cases hq'' : ∃ b, q ∈ F b ∧ a ≠ b
    · obtain ⟨b,hb,hab⟩ := hq''
      refine ⟨a,b,fun i hi => ?_⟩
      by_contra! hbad
      exact ht hab hbad.2.symm hbad.1.symm ⟨q,⟨hqi _ ha,hqi _ hb⟩,hqi _ hi⟩
    · exact ⟨a,a,fun i hi => Or.inl (by by_contra! h; exact hq'' ⟨i,hi,h.symm⟩)⟩
  · exact ⟨0,0,fun i hi => False.elim (hq' ⟨i,hi⟩)⟩

end Reg29
#print axioms Reg29.category_masks
