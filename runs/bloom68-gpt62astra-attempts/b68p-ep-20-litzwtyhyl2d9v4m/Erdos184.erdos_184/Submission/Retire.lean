import Submission.Classes
import Submission.Ports
import Submission.RedPaths
import Submission.Routing
import Submission.Bipartite

/-! # Retiring a dense patch by packing all edges incident to its red set -/

namespace EG184
open Finset

private theorem mem_inside_pair {V : Type*} {F : Edges V} {Y : Finset V} {u v : V} :
    s(u,v) ∈ inside F Y ↔ s(u,v) ∈ F ∧ u ∈ Y ∧ v ∈ Y := by
  classical
  simp only [inside, mem_filter, Sym2.forall_mem_pair]

private theorem mem_incident_pair {V : Type*} {F : Edges V} {Y : Finset V} {u v : V} :
    s(u,v) ∈ incident F Y ↔ s(u,v) ∈ F ∧ (u ∈ Y ∨ v ∈ Y) := by
  classical
  simp only [incident, mem_filter, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]

/-- Retire a nonempty vertex set in a dense patch while charging the packing
of its incident edges to the number of retired vertices. -/
theorem dense_retire {V : Type*} [Fintype V] [LinearOrder V] {E : Edges V}
    {K S U X : Finset V} {b : ℕ} (h : On E K) (hSU : S ⊆ U) (hUK : U ⊆ K)
    (hNS : ∀ x ∈ S, nbr E K x ⊆ U) (hXS : X ⊆ S) (hb : 10000 ≤ b)
    (hl : b^1000 ≤ U.card) (hu : U.card ≤ b^1001) (hX : U.card ≤ 6 * X.card)
    (hd : ∀ x ∈ X, b^999 ≤ (nbr E K x).card) :
    ∃ (A : Finset V) (T : Edges V) (k : ℕ), A.Nonempty ∧ A ⊆ K ∧ T ⊆ E ∧
      Pack T k ∧ k ≤ 1100000 * A.card ∧ On (E \ T) (K \ A) := by
  classical
  let H := inside E U
  have hHE : H ⊆ E := by simp only [H, inside, filter_subset]
  have hH : On H U := by
    intro u v he
    obtain ⟨heE, huU, hvU⟩ := mem_inside_pair.mp he
    exact ⟨huU, hvU, (h u v heE).2.2⟩
  have hnbr (x : V) (hx : x ∈ S) : nbr H U x = nbr E K x := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyU, he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hUK hyU, hHE he⟩
    · intro hy
      have hyU := hNS x hx hy
      exact mem_filter.mpr ⟨hyU, mem_inside_pair.mpr ⟨(mem_filter.mp hy).2, hSU hx, hyU⟩⟩
  have hXU := hXS.trans hSU
  obtain ⟨c⟩ := exists_classes H U X b hb hl hu hH hXU hX (by
    intro x hx
    rw [hnbr x (hXS hx)]
    exact hd x hx)
  obtain ⟨r⟩ := exists_ports hb hl hu hH hXU c
  have hrS : r.red ⊆ S := (r.covered.trans (biUnion_subset.mpr c.sub)).trans hXS
  have hred : On (inside H r.red) U := fun u v he => hH u v (mem_inside_pair.mp he).1
  obtain ⟨P, hcount, hend⟩ := paths_bounded (inside H r.red) U hred
  obtain ⟨C, hcover, hCH, hpackC⟩ := close_red hb hl hu hH hXU c r P hcount hend

  -- Every remaining edge incident to red crosses the cut: C covers both-red edges.
  let B := incident (H \ C) r.red
  have hB : B ⊆ H \ C := by simp only [B, incident, filter_subset]
  have hBH : B ⊆ H := hB.trans sdiff_subset
  have hcut (u v : V) (he : s(u,v) ∈ B) : u ∈ r.red ↔ v ∉ r.red := by
    obtain ⟨hrem, htouch⟩ := mem_incident_pair.mp he
    obtain ⟨heH, hnotC⟩ := mem_sdiff.mp hrem
    exact ⟨fun hur hvr => hnotC (hcover (mem_inside_pair.mpr ⟨heH, hur, hvr⟩)),
      htouch.resolve_right⟩
  have hpackB := bipartite_pack B U r.red (fun u v he => hH u v (hBH he)) hcut
  have hdis : Disjoint C B := disjoint_left.mpr fun _ hc he => (mem_sdiff.mp (hB he)).2 hc
  let T := C ∪ B

  -- Restricting to U lost no edge at a red vertex, since red lies in S.
  have avoids {u v : V} (he : s(u,v) ∈ E \ T) : u ∉ r.red := by
    intro hur
    obtain ⟨heE, hnotT⟩ := mem_sdiff.mp he
    have hv : v ∈ nbr H U u := by
      rw [hnbr u (hrS hur)]
      exact mem_filter.mpr ⟨(h u v heE).2.1, heE⟩
    apply hnotT
    by_cases hc : s(u,v) ∈ C
    · exact mem_union_left _ hc
    · exact mem_union_right _ (mem_incident_pair.mpr
        ⟨mem_sdiff.mpr ⟨(mem_filter.mp hv).2, hc⟩, Or.inl hur⟩)

  have hbpos : 0 < b := (by decide : 0 < 10000).trans_le hb
  have hUpos : 0 < U.card := (pow_pos hbpos 1000).trans_le hl
  have hne : r.red.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hUpos.trans_le r.large))
  refine ⟨r.red, T, 100 * U.card + 10 * U.card, hne, hrS.trans (hSU.trans hUK),
    (union_subset hCH hBH).trans hHE, Pack.union hpackC hpackB hdis, ?_, ?_⟩
  · calc
      100 * U.card + 10 * U.card = 110 * U.card := (Nat.add_mul 100 10 _).symm
      _ ≤ 110 * (10000 * r.red.card) := Nat.mul_le_mul_left _ r.large
      _ = 1100000 * r.red.card := (Nat.mul_assoc 110 10000 _).symm
  · intro u v he
    obtain ⟨huK, hvK, huv⟩ := h u v (mem_sdiff.mp he).1
    have he' : s(v,u) ∈ E \ T := Sym2.eq_swap ▸ he
    exact ⟨mem_sdiff.mpr ⟨huK, avoids he⟩, mem_sdiff.mpr ⟨hvK, avoids he'⟩, huv⟩

end EG184
