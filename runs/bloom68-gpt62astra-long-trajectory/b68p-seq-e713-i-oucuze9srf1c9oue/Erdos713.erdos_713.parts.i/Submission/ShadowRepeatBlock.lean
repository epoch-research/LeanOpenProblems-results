import Submission.ShadowRepeatSeed
import Submission.ShadowRepeatHits
import Submission.ShadowRepeatSampling

/-! The seed argument on an ordered sample of one block. We only apply
closure to admissible tuples and charge collisions as bad pair tests. -/
namespace Shadow713.Trace.Repeat
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

variable {T} in
theorem mem_thinAt {k η : ℝ} {b : B} {t : Fin 3 → P} : t ∈ T.thinAt k η b ↔
    Injective t ∧ (∀ i, t i ∈ T.block b) ∧ (T.mult (tripleSet t) : ℝ) < (1-η)*k := by
  simp [Trace.thinAt]

private theorem passing_sample {I : Type*} [Fintype I] {D : Finset (Finset P)} (hh : Hits T D)
    {b : B} (f : I → T.block b) (hf : ¬ failure (badOn T b) (hitsOn T D b) f) :
    let g (i : I) : P := f i
    Injective g ∧ Clean T (univ.image g) := by
  let g (i : I) : P := f i
  let X := univ.image g
  have hn (i j) (hij : i ≠ j) (hs : g i = g j ∨ T.bad (g i) (g j)) : False :=
    hf (Or.inl ⟨i,j,hij,badOn_of_mem T (f i).property (f j).property hs⟩)
  have hg : Injective g := fun i j he ↦ by_contra fun hm ↦ hn i j hm (Or.inl he)
  have hA : X ⊆ T.block b := by intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (f i).property
  refine ⟨hg,⟨?_,?_⟩⟩
  · intro x hx y hy hxy hbad
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hn i j (fun he ↦ hxy (congrArg g he)) (Or.inr hbad)
  · intro p hp hm; by_contra! hthin
    have onB (i : Fin 6) : b ∈ T.pool (tripleSet (p ∘ sideRows i)) :=
      mem_pool.mpr ((side_sub hm i).trans hA)
    have blue (i : Fin 6) : tripleSet (p ∘ sideRows i) ∈ T.blue :=
      mem_filter.mpr ⟨mem_univ _,side_card hp i,card_pos.mpr ⟨b,onB i⟩,hthin i⟩
    obtain ⟨i,hi⟩ := hh.hits p (mem_blueCopies.mpr ⟨hp,blue⟩)
    let t := p ∘ sideRows i
    have ht : Injective t := hp.comp (sideRows_linear.1 i)
    choose v _ hv using fun j : Fin 3 ↦ mem_image.mp (hm (sideRows i j))
    have hinj : Injective v := fun a b he ↦ ht ((hv a).symm.trans ((congrArg g he).trans (hv b)))
    have hmem (j : Fin 3) : (f (v j)).val ∈ tripleSet t := by
      rw [hv]; exact mem_image_of_mem t (mem_univ j)
    exact hf (Or.inr ⟨tripleSet t,mem_filter.mpr ⟨hi,onB i⟩,v 0,v 1,v 2,
      hinj.ne (by decide),hinj.ne (by decide),hinj.ne (by decide),hmem 0,hmem 1,hmem 2⟩)

/-- A low-multiplicity row must use one of the two exceptional points, and
different rows use disjoint points in a passing sample. -/
private theorem passing_rows {k δ η : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (he : 23*δ ≤ η)
    (h : T.AtScale k δ) {D : Finset (Finset P)} (hh : Hits T D) (b : B) {m : ℕ}
    (seed : ∀ X : Finset P, m ≤ X.card → Clean T X → ∃ L ⊆ X, L.card = 10 ∧ RedClique T L)
    (f : Fin m × Fin 3 → T.block b) (hf : ¬ failure (badOn T b) (hitsOn T D b) f) :
    (univ.filter fun j ↦ sampleRow f j ∈ T.thinAt k η b).card ≤ 2 := by
  let g (i : Fin m × Fin 3) : P := f i
  let X := univ.image g
  obtain ⟨hg,hc⟩ := passing_sample T hh f hf
  have hsize : m ≤ X.card := by simp [X,g,card_image_of_injective _ hg]; omega
  obtain ⟨L,hl,hn,hr⟩ := seed X hsize hc
  obtain ⟨E,hE,hpool⟩ := seed_collapse T hk hδ h hc hl hn hr
  let J := univ.filter fun j ↦ sampleRow f j ∈ T.thinAt k η b
  have touch (j : J) : ∃ i, sampleRow f j.val i ∈ E := by
    by_contra! hout
    have ht := mem_thinAt.mp (mem_filter.mp j.property).2
    have hs : tripleSet (sampleRow f j.val) ⊆ X \ E := by
      intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem g (mem_univ (j.val,i)),hout i⟩
    have hb := hpool _ hs
    rw [card_tripleSet ht.1] at hb
    exact ht.2.2.not_ge ((mul_le_mul_of_nonneg_right (by norm_num; linarith only [he]) hk).trans hb)
  choose l hl using touch
  let code (j : J) : E := ⟨sampleRow f j.val (l j),hl j⟩
  have hi : Injective code := by
    intro i j he; apply Subtype.ext
    exact congrArg Prod.fst (hg (show g (i.val,l i) = g (j.val,l j) from congrArg (fun x : E ↦ x.val) he))
  exact (card_le_card_of_injective hi).trans hE

/-- Per-block cubic estimate, valid even for empty or very small blocks. -/
theorem block_bound {k δ η : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (he : 23*δ ≤ η)
    (h : T.AtScale k δ) {D : Finset (Finset P)} (hh : Hits T D) (m : ℕ) (hm : 0 < m)
    (seed : ∀ X : Finset P, m ≤ X.card → Clean T X → ∃ L ⊆ X, L.card = 10 ∧ RedClique T L) (b : B) :
    ((T.thinAt k η b).card : ℝ) ≤ (2/(m : ℝ))*((T.block b).card : ℝ)^3 +
      (3*(m : ℝ))^2 * (badOn T b).card * (T.block b).card + 27*(3*(m : ℝ))^3 * (hitsOn T D b).card := by
  apply sample_budget m hm _ _ (fun t ht ↦ (mem_thinAt.mp ht).2.1)
  · intro u hu; exact (mem_filter.mp (hh.blue (mem_filter.mp hu).1)).2.1.le
  · exact passing_rows T hk hδ he h hh b seed

end
end Shadow713.Trace.Repeat
