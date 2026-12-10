import Submission.VW.Graded
import Submission.VW.Names
import Submission.VW.Guard
import Submission.VW.Classify
import Submission.VW.Dockets
import Submission.VW.Ordinary

/-!
# Coloring the ordinary interval

A guard bit is chosen first on the graded chart keys. It takes each bit on at least a
third of the terms of every packet whose keys have low multiplicity. The carry analysis
and the field readouts (`classify_packet`) then give two ways to charge a monochromatic
packet: either many distinct addresses would need their guard bits flipped, or its
payload is a pair of bounded-degree polynomials in the progression index. The latter
packets are charged by their key and polynomial words, not by their placements.
`exists_coloring_of_dockets` chooses one flip table avoiding both kinds of monochromatic
packet simultaneously.
-/
namespace VW

open Finset

/-- Uniform finite construction: every parameter tuple passing the scale tests gives a
coloring on the entire interval, not only on selected charts. -/
theorem colorable_of_setting {m k r p L J : ℕ} (s : Setting m k r p L J) :
    Colorable k (p^(m^2)) := by
  classical
  let : Fact p.Prime := ⟨s.hp⟩
  let h := m^2
  let N := p^h
  let R := k^3
  have hk : 0 < k := by have := s.hk; omega
  have hR : 0 < R := pow_pos hk _
  have hQ := Nat.mul_pos s.hL hR
  have hN : 0 < N := pow_pos s.hp.pos _
  obtain ⟨B, hgraded, _, hsize⟩ := exists_graded k N R hk hN hR
  change B.card ≤ cap k N R at hsize
  let S := names (cellKey m p L k B) k N
  let H := S.filter (fun w ↦ ∀ x, r * occ w x ≤ 2*k)
  let small := fun (w : Fin k → Key h) ↦ ¬Function.Injective (fun t ↦ (w t).1)
  have hSc : S.card ≤ totalBound h k L R N := calc
    _ ≤ globalNameBound h k (L*R) R B.card := names_card_le B hQ hR
    _ ≤ _ := globalNameBound_le_pow ..
    _ ≤ _ := by unfold totalBound; gcongr
  have hHc : H.card ≤ totalBound h k L R N := (card_filter_le ..).trans hSc
  have hloc (x : Key h) : (H.filter (fun w ↦ (∃ t, w t=x) ∧ small w)).card ≤
      localBound h k R N := calc
    _ ≤ (S.filter (fun w ↦ (∃ t, w t=x) ∧ small w)).card :=
      card_le_card (filter_subset_filter _ (filter_subset ..))
    _ ≤ localNameBound h k R B.card := names_local_card_le B hR x
    _ ≤ _ := localNameBound_le_pow ..
    _ ≤ _ := by unfold localBound; gcongr
  obtain ⟨β,hβ⟩ := exists_guard H small s.hr s.hrk
    (fun w hw ↦ (mem_filter.mp hw).2)
    (fun w _ hn i j he ↦ (Classical.not_not.mp hn) (congrArg Prod.fst he)) hHc
    (fun x ↦ by convert! hloc x) s.hguard
  apply exists_coloring_of_dockets s B β _ hSc
  rintro ⟨a,d⟩ hv
  obtain ⟨hmem,hd,_⟩ := mem_filter.mp hv
  have hdN : d < N := mem_range.mp (mem_product.mp hmem).2
  apply classify_packet s hgraded β hd hdN
  intro w ho
  have hw : packet (cellKey m p L k B) k a d ∈ S := by
    simp only [S, names, mem_image]
    exact ⟨(a,d), hv, rfl⟩
  exact hβ _ (mem_filter.mpr ⟨hw, ho⟩)

end VW
