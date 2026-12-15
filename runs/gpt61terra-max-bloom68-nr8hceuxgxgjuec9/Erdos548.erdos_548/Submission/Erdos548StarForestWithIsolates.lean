import Submission.Erdos548StarForestPacking

/-! Extending the star-forest packing theorem to include isolated designated
centers. This does not establish unrestricted Erdős--Sós. -/

open Finset SimpleGraph Erdos548StarForestPacking
open scoped Classical
namespace Erdos548StarForestWithIsolates
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

/-- Pack a star forest with possible isolated centers: `P` indexes all
centers, `I` indexes leaves, and `parent` is arbitrary.  All center images
lie in `R`; all leaf images are distinct and disjoint from the centers. -/
theorem star_forest_with_isolates {I P V : Type} [Fintype I] [Fintype P] [Fintype V]
    [DecidableEq I] [DecidableEq P] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (parent : I → P) (R : Finset V)
    (hR : Fintype.card I + Fintype.card P ≤ R.card)
    (hdeg : ∀ v ∈ R, Fintype.card I ≤ G.degree v) :
    ∃ (f : P → V) (g : I → V),
      Function.Injective f ∧ Function.Injective g ∧
      (∀ p, f p ∈ R) ∧ (∀ p i, f p ≠ g i) ∧
      (∀ i, G.Adj (f (parent i)) (g i)) := by
  classical
  let A : Finset P := Finset.univ.image parent
  have hA : ∀ i, parent i ∈ A := fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  let e : Fin A.card ≃ ↥A := A.equivFin.symm
  let par : I → Fin A.card := fun i => e.symm ⟨parent i,hA i⟩
  have hpar : Function.Surjective par := by
    intro j
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (e j).property
    refine ⟨i,?_⟩
    apply e.injective
    change e (e.symm ⟨parent i,hA i⟩) = e j
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hi
  have hAcard : A.card ≤ Fintype.card P := Finset.card_le_univ A
  have hR' : Fintype.card I + A.card ≤ R.card := by omega
  obtain ⟨f0,g,hf0inj,hginj,hf0R,hf0g,hgedge⟩ :=
    star_forest_packing G A.card par hpar R hR' hdeg
  let fA : ↥A → V := fun a => f0 (e.symm a)
  have hfAinj : Function.Injective fA := by
    intro a b hab
    exact e.symm.injective (hf0inj hab)
  have hfAR : ∀ a, fA a ∈ R := fun a => hf0R (e.symm a)
  have hfAg : ∀ a i, fA a ≠ g i := fun a i => hf0g (e.symm a) i
  let L : Finset V := Finset.univ.image g
  let avail : Finset V := R \ L
  have hLcard : L.card = Fintype.card I := by
    simp [L,Finset.card_image_of_injective _ hginj]
  have havail : Fintype.card P ≤ avail.card := by
    have hparts := Finset.card_sdiff_add_card_inter R L
    have hinter : (R ∩ L).card ≤ L.card := Finset.card_le_card Finset.inter_subset_right
    dsimp [avail]
    omega
  have hfAavail : ∀ a, fA a ∈ avail := by
    intro a
    apply Finset.mem_sdiff.mpr
    refine ⟨hfAR a,?_⟩
    intro hmem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
    exact hfAg a i hi.symm
  let choices : P → Finset V := fun p => if hp : p ∈ A then {fA ⟨p,hp⟩} else avail
  have hchoices : ∀ p, choices p ⊆ avail := by
    intro p v hv
    by_cases hp : p ∈ A
    · have hv' : v = fA ⟨p,hp⟩ := by simpa [choices,hp] using hv
      subst v
      exact hfAavail ⟨p,hp⟩
    · simpa [choices,hp] using hv
  have hHall : ∀ S : Finset P, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_cases hex : ∃ p ∈ S, p ∉ A
    · obtain ⟨p,hpS,hpA⟩ := hex
      have hsub : avail ⊆ S.biUnion choices := by
        intro v hv
        apply Finset.mem_biUnion.mpr
        exact ⟨p,hpS,by simpa [choices,hpA] using hv⟩
      exact (Finset.card_le_univ S).trans (havail.trans (Finset.card_le_card hsub))
    · have hSA : S ⊆ A := by
        intro p hpS
        by_contra hpA
        exact hex ⟨p,hpS,hpA⟩
      let inj : ↥S → ↥(S.biUnion choices) := fun p =>
        ⟨fA ⟨p.val,hSA p.property⟩, by
          apply Finset.mem_biUnion.mpr
          refine ⟨p.val,p.property,?_⟩
          simp [choices,hSA p.property]⟩
      have hinj : Function.Injective inj := by
        intro a b hab
        apply Subtype.ext
        have hh : fA ⟨a.val,hSA a.property⟩ = fA ⟨b.val,hSA b.property⟩ :=
          congrArg Subtype.val hab
        have hh' : (⟨a.val,hSA a.property⟩ : ↥A) = ⟨b.val,hSA b.property⟩ := hfAinj hh
        exact congrArg (fun x : ↥A => x.val) hh'
      have hc := Fintype.card_le_of_injective inj hinj
      simpa only [Fintype.card_coe] using hc
  obtain ⟨f,hfinj,hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hHall
  have hfavail : ∀ p, f p ∈ avail := fun p => hchoices p (hfmem p)
  refine ⟨f,g,hfinj,hginj,?_,?_,?_⟩
  · intro p; exact (Finset.mem_sdiff.mp (hfavail p)).1
  · intro p i he
    have hn := (Finset.mem_sdiff.mp (hfavail p)).2
    apply hn
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,he.symm⟩
  · intro i
    have he : f (parent i) = fA ⟨parent i,hA i⟩ := by
      have hh := hfmem (parent i)
      simpa [choices,hA i] using hh
    rw [he]
    exact hgedge i

#print axioms star_forest_with_isolates
end Erdos548StarForestWithIsolates
