import Submission.BipInterface
import Submission.BIParity
import Submission.BITransition
import Submission.BIOrbits

/-! Initialization of the cyclic-word decomposition for bipartite graphs. -/
namespace EG184
open Finset

namespace BI

private def cell {I J : Type*} (u : I → ℕ) (v : J → ℕ) (z : I × J) := s(u z.1,v z.2)

/-- Work in row and column coordinates. The two terms in the budget are bounded
separately: omitted cells by parity correction, and descents by wraparound. -/
private theorem matrixWords {I J : Type*} [Fintype I] [Fintype J]
    (u : I ↪ ℕ) (v : J ↪ ℕ) (F : Finset (I × J)) (hinj : Function.Injective (cell u v)) :
    ∃ W : List (List ℕ), (W.flatMap cyclicEdges).Nodup ∧
      (W.flatMap cyclicEdges).toFinset ⊆ F.image (cell u v) ∧
      ((F.image (cell u v)) \ (W.flatMap cyclicEdges).toFinset).card + (W.map desc).sum ≤
        2 * (Fintype.card I + Fintype.card J) := by
  classical
  let inc : I ⊕ J → I × J → Prop := Sum.elim (fun i z => z.1 = i) (fun j z => z.2 = j)
  obtain ⟨T, hTF, heven, hsmall⟩ := parityCore F univ inc
  simp only [card_univ, Fintype.card_sum] at hsmall
  let x (d : T) := d.val.1
  let y (d : T) := d.val.2
  have hfilter (P : I × J → Prop) [DecidablePred P] :
      Fintype.card {d : T // P d.val} = (T.filter P).card := by
    rw [Fintype.card_subtype, univ_eq_attach, filter_attach, card_map, card_attach]
  have hrow (i : I) : Even (Fintype.card {d : T // x d = i}) := by
    rw [hfilter (fun z => z.1 = i)]
    exact heven (.inl i) (mem_univ _)
  have hcol (j : J) : Even (Fintype.card {d : T // y d = j}) := by
    rw [hfilter (fun z => z.2 = j)]
    exact heven (.inr j) (mem_univ _)
  let rows : Blocks x (v ∘ y) := Blocks.ofEven
    (fun a b h k => Subtype.ext (Prod.ext h (v.injective k))) hrow
  let cols : Blocks y (u ∘ x) := Blocks.ofEven
    (fun a b h k => Subtype.ext (Prod.ext (u.injective k) h)) hcol
  obtain ⟨p, src, hfix, hs, hbad⟩ := transition x y u v rows cols
  obtain ⟨W, hnd, hcover, hcount⟩ := orbitWords p hfix src (fun d : T => cell u v d.val)
    (hinj.comp Subtype.val_injective) hs
  have hT : (W.flatMap cyclicEdges).toFinset = T.image (cell u v) := by
    rw [hcover]; ext; simp
  have hsub : T.image (cell u v) ⊆ F.image (cell u v) := image_subset_image hTF
  refine ⟨W, hnd, hT ▸ hsub, ?_⟩
  rw [hT, card_sdiff_of_subset hsub, card_image_of_injective _ hinj,
    card_image_of_injective _ hinj, hcount]
  rw [card_sdiff_of_subset hTF] at hsmall
  omega

end BI

theorem bipInit : BipInit := by
  classical
  refine ⟨2, ?_⟩
  intro V A E hon hb
  let L := V ∩ A
  let R := V \ A
  let u : ↥L ↪ ℕ := Function.Embedding.subtype (· ∈ L)
  let v : ↥R ↪ ℕ := Function.Embedding.subtype (· ∈ R)
  have hu (a : L) : u a ∈ A := (mem_inter.mp a.property).2
  have hv (b : R) : v b ∉ A := (mem_sdiff.mp b.property).2
  have hinj : Function.Injective (BI.cell u v) := by
    intro a b h
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · exact Prod.ext (u.injective h₁) (v.injective h₂)
    · exact False.elim (hv b.2 (h₁ ▸ hu a.1))
  let F := univ.filter fun z : ↥L × ↥R => BI.cell u v z ∈ E
  have hE : F.image (BI.cell u v) = E := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨z,hz,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hz).2
    · intro e
      induction e using Sym2.inductionOn with | _ a b =>
        intro hab
        obtain ⟨ha,hbV,_⟩ := hon hab
        by_cases h : a ∈ A
        · let z : ↥L × ↥R := (⟨a, mem_inter.mpr ⟨ha,h⟩⟩,
            ⟨b, mem_sdiff.mpr ⟨hbV,(hb hab).mp h⟩⟩)
          exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _,hab⟩, rfl⟩
        · have hbA : b ∈ A := by by_contra hn; exact h ((hb hab).mpr hn)
          let z : ↥L × ↥R := (⟨b, mem_inter.mpr ⟨hbV,hbA⟩⟩,
            ⟨a, mem_sdiff.mpr ⟨ha,h⟩⟩)
          have hz : BI.cell u v z = s(a,b) := Sym2.eq_swap
          exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz ▸ hab⟩, hz⟩
  have hsize : Fintype.card ↥L + Fintype.card ↥R = V.card := by
    simp only [Fintype.card_coe, L, R]
    rw [Nat.add_comm, card_sdiff_add_card_inter]
  simpa only [hE, hsize] using BI.matrixWords u v F hinj

end EG184
