import Submission.KernelPath

/-! The finite maximal matching and the oriented cross-edge representation. -/
namespace EG184.Kernel
open Finset

def cross (E : ES) (T P : Block) : ES := T.biUnion fun t => ((nb E t) ∩ P).image fun v => s(t,v)

lemma mem_cross {E : ES} {T P : Block} {e : Sym2 ℕ} : e ∈ cross E T P ↔
    ∃ t ∈ T, ∃ v ∈ P, s(t,v) ∈ E ∧ s(t,v) = e := by
  simp only [cross,mem_biUnion,mem_image,mem_inter,mem_nb]; aesop

lemma cross_sub {E : ES} {T P : Block} : cross E T P ⊆ E := by
  intro e he; obtain ⟨t,ht,v,hv,hE,rfl⟩ := mem_cross.mp he; exact hE

lemma cross_mono {E : ES} {T P T' P' : Block} (ht : T ⊆ T') (hp : P ⊆ P') :
    cross E T P ⊆ cross E T' P' := by
  intro e he; obtain ⟨t,ht',v,hv,hE,rfl⟩ := mem_cross.mp he
  exact mem_cross.mpr ⟨t,ht ht',v,hp hv,hE,rfl⟩

lemma cross_verts {E : ES} {T P : Block} : verts (cross E T P) ⊆ T ∪ P := by
  intro x hx; obtain ⟨e,he,hx⟩ := mem_verts.mp hx
  obtain ⟨t,ht,v,hv,_,rfl⟩ := mem_cross.mp he
  rcases Sym2.mem_iff.mp hx with rfl | rfl; exacts [mem_union_left _ ht,mem_union_right _ hv]

lemma cross_disjoint {E : ES} {T U P : Block} (hd : Disjoint T U) (hP : Disjoint T P) :
    Disjoint (cross E T P) (cross E U P) := by
  apply Finset.disjoint_left.mpr; intro e h1 h2
  obtain ⟨t,ht,v,hv,_,rfl⟩ := mem_cross.mp h1
  obtain ⟨u,hu,w,hw,_,he⟩ := mem_cross.mp h2
  rcases Sym2.eq_iff.mp he with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · exact Finset.disjoint_left.mp hd ht hu
  · exact Finset.disjoint_left.mp hP ht hw

/-- Slots in `P.erase r` get distinct private middles in `T`. Any remaining
edge from an unused middle to a non-root slot has its slot already occupied. -/
theorem matching (E : ES) (r : ℕ) (T P : Block) : ∃ (D : Block) (m : ℕ → ℕ),
    D ⊆ P.erase r ∧ (∀ v ∈ D, m v ∈ T ∧ s(m v,v) ∈ E) ∧ Set.InjOn m D ∧
    ∀ t ∈ T \ D.image m, ∀ v ∈ P.erase r, s(t,v) ∈ E → v ∈ D := by
  classical
  let fit (D : Block) := ∃ (m : ℕ → ℕ), (∀ v ∈ D, m v ∈ T ∧ s(m v,v) ∈ E) ∧ Set.InjOn m D
  let J := (P.erase r).powerset.filter fit
  have hz : (∅ : Block) ∈ J := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ => 0,by simp,by simp⟩
  obtain ⟨D,hD,hmax⟩ := J.exists_max_image Finset.card ⟨∅,hz⟩
  obtain ⟨hD0,m,hm,hi⟩ := mem_filter.mp hD
  have hDP := mem_powerset.mp hD0
  refine ⟨D,m,hDP,hm,hi,?_⟩
  intro t ht v hv he; by_contra hf
  obtain ⟨htT,htu⟩ := mem_sdiff.mp ht
  let g := Function.update m v t
  have hfit : fit (insert v D) := by
    refine ⟨g,?_,?_⟩
    · intro w hw; rcases mem_insert.mp hw with rfl | hw
      · simpa [g] using And.intro htT he
      · simpa [g, ne_of_mem_of_not_mem hw hf] using hm w hw
    · intro x hx y hy hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · have hyD := (mem_insert.mp hy).resolve_left hyv
        have h : t = m y := by simpa [g,hxv,hyv] using hxy
        exact (htu (mem_image.mpr ⟨_,hyD,h.symm⟩)).elim
      · have hxD := (mem_insert.mp hx).resolve_left hxv
        have h : m x = t := by simpa [g,hxv,hyv] using hxy
        exact (htu (mem_image.mpr ⟨_,hxD,h⟩)).elim
      · apply hi ((mem_insert.mp hx).resolve_left hxv) ((mem_insert.mp hy).resolve_left hyv)
        simpa [g,hxv,hyv] using hxy
  have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hDP),hfit⟩)
  rw [card_insert_of_notMem hf] at this; omega

end EG184.Kernel
