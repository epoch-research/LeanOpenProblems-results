import Submission.RouteOps
import Submission.Loose

/-! Fitting a single row of a tile while avoiding earlier rows. -/
namespace EP713
open Finset
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ}
    {L M : V} {k : ℕ} {c : ℕ → V} {u v : Occ → V}

lemma mem_bank {x : V} : x ∈ bank u ↔ ∃ o, u o = x := by
  simp only [bank,mem_image,mem_univ,true_and]

/-- A row with the right ends and the additional freedom needed in both directions. -/
structure Fitted (G : SimpleGraph V) (d : Finset V → ℝ) (L M : V) (k : ℕ)
    (c : ℕ → V) (u v : Occ → V) (o : Occ) (r : Route V) : Prop where
  neat : r.Neat G L M k
  start : r.p 0 = u o
  finish : r.p k = v o
  colors : ∀ i, i < k → r.c i = c i
  left : ∀ w ∈ r.body k, w ≠ u o → d (bank u) < d (insert w (bank u))
  right : ∀ w ∈ r.body k, w ≠ v o → d (bank v) < d (insert w (bank v))
  next : ∀ j, j ≠ o → ∀ w ∈ r.body k,
    let A := {u j, v j} ∪ (range k).image c
    d A < d (insert w A)

private lemma keep_free {E A D : Finset V} {w : V} (h : IsDim d)
    (he : d (E ∪ insert w A) = d E + d (insert w A))
    {P : Finset V} (hp : P ⊆ A) (hd : D ⊆ E ∪ P)
    (hw : d P < d (insert w P)) : d D < d (insert w D) := by
  have h1 := h.indep_cut he (Subset.refl E) (show insert w P ⊆ insert w A from insert_subset_insert _ hp)
  dcalc [h.dr1 w hd,h.sub E P,h1,hw]

lemma fit_one (R : Room G d) (hz : d {L,M} = 0)
    (hu : Function.Injective u) (hv : Function.Injective v) (hd : Disjoint (bank u) (bank v))
    (hl : Loose d ((range k).image c) (bank u ∪ bank v))
    (o : Occ) (h : Link G d L M k c (u o) (v o)) (P : Finset V)
    (hp : ∀ w ∈ P, let A := {u o, v o} ∪ (range k).image c
      d A < d (insert w A)) :
    ∃ r : Route V, Fitted G d L M k c u v o r ∧ Disjoint (r.body k) P := by
  let C := (range k).image c
  let A := {u o, v o} ∪ C
  let E := (bank u ∪ bank v) \ {u o, v o}
  obtain ⟨r,hn,hg,h0,hk,hc⟩ := h
  have u_mem (i : Occ) : u i ∈ bank u := mem_bank.mpr ⟨i,rfl⟩
  have v_mem (i : Occ) : v i ∈ bank v := mem_bank.mpr ⟨i,rfl⟩
  have ne (i j : Occ) : u i ≠ v j := fun e => disjoint_left.mp hd (u_mem i) (e.symm ▸ v_mem j)
  have co : r.colors k = C := image_congr (fun i hi => hc i (mem_range.mp hi))
  have hdis : Disjoint E A := by
    apply disjoint_left.mpr
    intro x hx hA
    have h1 := mem_sdiff.mp hx
    rcases mem_union.mp hA with h2|h2
    · exact h1.2 h2
    · exact disjoint_left.mp (hl.disj R.toIsDim) h2 h1.1
  have ha : A ⊆ C ∪ (bank u ∪ bank v) := by
    intro x hx
    rcases mem_union.mp hx with h1|h1
    · simp only [mem_insert, mem_singleton] at h1
      rcases h1 with rfl|rfl <;> simp [u_mem,v_mem]
    exact mem_union_left _ h1
  have hfree := hl.add R.toIsDim (show E ⊆ bank u ∪ bank v from sdiff_subset) ha hdis
  obtain ⟨f, hf,hL,hM⟩ := R.copyLM A (E ∪ P) hz
  let z := r.map f
  have hx : z.p 0 = u o := by
    change f (r.p 0) = _
    rw [h0,hf.fix _ (by simp [A])]
  have hy : z.p k = v o := by
    change f (r.p k) = _
    rw [hk,hf.fix _ (by simp [A])]
  have hcol : z.colors k = C := by
    rw [show z = r.map f from rfl,Route.map_colors,co,hf.fix_image (B:=E ∪ P) subset_union_right]
  have hlive := hg.map hf.toReplica
  have hi (w : V) (hw : w ∈ z.body k) : d (E ∪ insert w A) = d E + d (insert w A) := by
    rw [show z = r.map f from rfl, Route.map_body] at hw
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    have h1 := hf.middle R.toIsDim {b} (C:=A ∪ E) subset_union_left (by dsub)
    have h2 := hf.dim (insert b A)
    rw [image_insert, hf.fix_image (Subset.refl _)] at h2
    dcalc [hfree,h1,h2]
  refine ⟨z,⟨hn.map hf.toReplica hL hM,hx,hy,?_,?_,?_,?_⟩,?_⟩
  · intro i hi
    change f (r.c i) = _
    rw [hc i hi,hf.fix _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))]
  · intro w hw he
    apply keep_free R.toIsDim (hi w hw) (P:={u o}) (by simp [A])
    · intro b hb
      by_cases hbe : b = u o
      · exact mem_union_right _ (mem_singleton.mpr hbe)
      have hne := disjoint_left.mp hd hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_left _ hb, by
        simpa [hbe] using show b ≠ v o from fun e => hne (e.symm ▸ v_mem o)⟩)
    · rw [← hx]
      exact hlive.start w hw (by rw [show (r.map f).p 0 = u o from hx]; exact he)
  · intro w hw he
    apply keep_free R.toIsDim (hi w hw) (P:={v o}) (by simp [A])
    · intro b hb
      by_cases hbe : b = v o
      · exact mem_union_right _ (mem_singleton.mpr hbe)
      have hne := disjoint_right.mp hd hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_union_right _ hb, by
        simpa [hbe] using show b ≠ u o from fun e => hne (e.symm ▸ u_mem o)⟩)
    · rw [← hy]
      exact hlive.finish w hw (by rw [show (r.map f).p k = v o from hy]; exact he)
  · intro j hj w hw
    have hj1 : u j ∈ E := mem_sdiff.mpr ⟨mem_union_left _ (u_mem j),
      by simp [ne,hu.ne hj]⟩
    have hj2 : v j ∈ E := mem_sdiff.mpr ⟨mem_union_right _ (v_mem j),
      by simp [(ne o j).symm,hv.ne hj]⟩
    have hj3 : {u j,v j} ⊆ E := by exact insert_subset hj1 (singleton_subset_iff.mpr hj2)
    apply keep_free R.toIsDim (hi w hw) (P:=C) subset_union_right (union_subset_union_left hj3)
    rw [← hcol]
    exact hlive.body _ hw
  · apply disjoint_left.mpr
    intro w hw hw'
    rw [show z = r.map f from rfl, Route.map_body] at hw
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    have hm := hf.fresh1 b
    rw [insert_eq_of_mem (mem_union_right _ (mem_union_right _ hw'))] at hm
    have hd := hf.dim (insert b A)
    rw [image_insert, hf.fix_image (Subset.refl _)] at hd
    have hg : d A < d (insert (f b) A) := hp _ hw'
    linarith only [hm,hd,hg]

end EP713
