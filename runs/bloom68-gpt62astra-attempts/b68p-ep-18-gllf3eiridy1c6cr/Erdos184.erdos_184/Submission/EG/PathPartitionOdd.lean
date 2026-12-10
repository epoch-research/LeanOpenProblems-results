import Submission.EG.PathPartitionIndex

/-! Lovász's path decomposition in the all-odd case. -/

namespace EG
namespace PathPacking

theorem deg_eq_nbr {V : Vs} {E : Ed} (h : On V E) (z : ℕ) : deg E z = (nbr E V z).card := by
  have hf : (E.filter fun e => z ∈ e) = (nbr E V z).image fun w => s(z,w) := by
    ext e
    induction e using Sym2.inductionOn with | _ a b =>
    constructor
    · intro he
      obtain ⟨he,hz⟩ := Finset.mem_filter.mp he
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Finset.mem_image.mpr ⟨b,Finset.mem_filter.mpr ⟨(h z b he).2.1,he⟩,rfl⟩
      · exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨(h a z he).1,Sym2.eq_swap ▸ he⟩,
          Sym2.eq_swap⟩
    · intro he
      obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨hw' ▸ (Finset.mem_filter.mp hw).2,hw' ▸ Sym2.mem_mk_left ..⟩
  rw [deg,hf,Finset.card_image_of_injective]
  intro a b hh
  rcases Sym2.eq_iff.mp hh with h | h <;> simp_all

theorem budget_of_odd {V : Vs} {E : Ed} (h : On V E) {z : ℕ} (hz : Odd (nbr E V z).card) :
    budget E z = 1 := by simp [budget,deg_eq_nbr h,Nat.odd_iff.mp hz]

end PathPacking

open PathPacking in
/-- All edges partition into simple nontrivial paths. The endpoint multiset is
exactly the vertex set (multiplicity one), and hence there are `|V|/2` paths.
Equality of the edge *multisets* includes edge-disjointness. -/
theorem lovasz_allOdd {V : Vs} {E : Ed} (h : On V E) (ho : ∀ z ∈ V, Odd (nbr E V z).card) :
    ∃ D : Multiset (List ℕ), Valid V D ∧ edges D = E.val ∧ ends D = V.val ∧
      (∀ p ∈ D, p.headD 0 ≠ p.getLastD 0) ∧ 2 * D.card = V.card := by
  obtain ⟨D,hg,he,hb⟩ := packed_of_on h
  have ht : ends D = V.val := by
    ext z
    by_cases hz : z ∈ V
    · rw [hb z hz,budget_of_odd h (ho z hz),Multiset.count_eq_one_of_mem V.nodup hz]
    · rw [Multiset.count_eq_zero.mpr (fun hm => hz (ends_mem hg hm)),Multiset.count_eq_zero.mpr hz]
  refine ⟨D,hg,he,ht,?_,?_⟩
  · intro p hp hh
    have hn : (ends D).Nodup := ht ▸ V.nodup
    have := (Multiset.nodup_bind.mp hn).1 p hp
    exact (by simpa [tips] using this : p.headD 0 ≠ p.getLastD 0) hh
  · simpa [two_mul] using (ends_card D).symm.trans (congrArg Multiset.card ht)

end EG
