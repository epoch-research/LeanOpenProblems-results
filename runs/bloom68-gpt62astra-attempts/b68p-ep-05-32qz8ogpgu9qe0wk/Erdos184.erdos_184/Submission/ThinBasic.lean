import Submission.Interfaces
import Submission.KernelMatch

/-! Restriction, incidence counts, and combining paid edge sets. -/
namespace EG184.Thin
open Finset Kernel

open scoped Classical in
noncomputable def inside (E : ES) (A : Block) : ES := E.filter fun e => ∀ v ∈ e, v ∈ A

lemma inside_sub (E : ES) (A : Block) : inside E A ⊆ E := by classical exact filter_subset ..
lemma verts_inside (E : ES) (A : Block) : verts (inside E A) ⊆ A := by
  classical
  intro x hx; obtain ⟨e,he,hx⟩ := mem_verts.mp hx; exact (mem_filter.mp he).2 x hx

lemma all_cross {E : ES} {A : Block} (hA : verts E ⊆ A) : E ⊆ cross E A A := by
  intro e; induction e using Sym2.ind with | _ u v =>
    intro he; exact mem_cross.mpr ⟨u,hA (left_v he),v,hA (right_v he),he,rfl⟩

lemma cross_size (E : ES) (X Y : Block) : (cross E X Y).card ≤ ∑ z ∈ X, (nb E z ∩ Y).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

lemma cross_size' (E : ES) (X Y : Block) : (cross E X Y).card ≤ X.card*Y.card := calc
  _ ≤ ∑ z ∈ X, (nb E z ∩ Y).card := cross_size ..
  _ ≤ ∑ _ ∈ X, Y.card := sum_le_sum fun _ _ => card_le_card inter_subset_right
  _ = _ := by simp

lemma omitted_edges {E : ES} {A U : Block} (hA : verts E ⊆ A) :
    E \ inside E (A \ U) ⊆ cross E U A := by
  classical
  intro e; induction e using Sym2.ind with | _ u v =>
    intro h; obtain ⟨he,hn⟩ := mem_sdiff.mp h
    have hu := hA (left_v he); have hv := hA (right_v he)
    by_cases h : u ∈ U
    · exact mem_cross.mpr ⟨u,h,v,hv,he,rfl⟩
    · have hh : v ∈ U := by
        by_contra h'; apply hn; apply mem_filter.mpr; refine ⟨he,?_⟩
        intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl
        exacts [mem_sdiff.mpr ⟨hu,h⟩,mem_sdiff.mpr ⟨hv,h'⟩]
      exact mem_cross.mpr ⟨v,hh,u,hu,swap_mem.mp he,Sym2.eq_swap⟩

/-- The handshake inequality on a specified (possibly incomplete) vertex set. -/
lemma degree_sum (D : ES) (A : Block) : (∑ z ∈ A, (nb D z).card) ≤ 2*D.card := by
  classical
  let r (e : Sym2 ℕ) (x : ℕ) := x ∈ e
  have hinc (z : ℕ) : (nb D z).card ≤ (D.bipartiteBelow r z).card := by
    apply card_le_card_of_injOn (fun y => s(z,y)) (fun y hy => mem_filter.mpr ⟨mem_nb.mp hy,Sym2.mem_mk_left ..⟩)
    exact fun _ _ _ _ h => Sym2.congr_right.mp h
  calc
    _ ≤ ∑ z ∈ A, (D.bipartiteBelow r z).card := sum_le_sum (fun z _ => hinc z)
    _ = ∑ e ∈ D, (A.bipartiteAbove r e).card := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ ≤ ∑ _ ∈ D, 2 := by
      apply sum_le_sum; intro e _; induction e using Sym2.ind with | _ u v =>
        have hsub : A.bipartiteAbove r s(u,v) ⊆ {u,v} := by
          intro x hx; simpa using Sym2.mem_iff.mp (mem_filter.mp hx).2
        exact (card_le_card hsub).trans (card_le_two)
    _ = _ := by simp [Nat.mul_comm]

/-- Restrict a strip budget without changing its residual. -/
lemma strip_le {E R : ES} {k j : ℕ} (h : Strip E R k) (hk : k ≤ j) : Strip E R j := ⟨h.1,h.2.mono hk⟩

/-- Strip edge-disjoint jobs in parallel. -/
lemma strip_union_family {ι : Type*} {J : Finset ι} {E R : ι → ES} {k : ι → ℕ}
    (hd : (J : Set ι).PairwiseDisjoint E) (h : ∀ i ∈ J, Strip (E i) (R i) (k i)) :
    Strip (J.biUnion E) (J.biUnion R) (∑ i ∈ J, k i) := by
  classical
  have eq : J.biUnion E \ J.biUnion R = J.biUnion (fun i => E i \ R i) := by
    ext e; constructor
    · intro he; obtain ⟨hE,hR⟩ := mem_sdiff.mp he
      obtain ⟨i,hi,hEi⟩ := mem_biUnion.mp hE
      exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hEi, fun hr => hR (mem_biUnion.mpr ⟨i,hi,hr⟩)⟩⟩
    · intro he; obtain ⟨i,hi,he⟩ := mem_biUnion.mp he
      obtain ⟨hEi,hRi⟩ := mem_sdiff.mp he
      refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hEi⟩,?_⟩
      intro hr; obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hr
      by_cases hij : i = j
      · subst j; exact hRi hr
      · exact disjoint_left.mp (hd hi hj hij) hEi ((h _ hj).1 hr)
  refine ⟨biUnion_mono (fun i hi => (h _ hi).1),?_⟩
  rw [eq]; exact Pay.biUnion (fun i hi => (h _ hi).2) (fun _ hi _ hj hn => (hd hi hj hn).mono sdiff_subset sdiff_subset)

end EG184.Thin
