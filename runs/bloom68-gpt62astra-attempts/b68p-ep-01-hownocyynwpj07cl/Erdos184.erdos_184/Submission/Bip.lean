import Submission.Base
import Submission.BipEven
import Submission.BipCycles

/-! A bipartite graph supported on `V` decomposes into at most `2 * V.card` cycles
and single edges. One copy of the vertex budget corrects degree parity; the other
bounds two-step descents in an ordered transition system on the even subgraph. -/
namespace EG184
open Finset BipProof

theorem bip_two (E : Edges) (V : Finset ℕ) (hOn : On E V) (hBip : Bip E V) :
    Sol E (2 * V.card) := by
  obtain ⟨R,hR,hsize,he⟩ := even_part E V
  have hF : On (E \ R) V := fun x y h => hOn x y (sdiff_subset h)
  obtain ⟨D,p,hedges,hr,hp,hcost⟩ := orient _ V hF he
  obtain ⟨S,_,hcut⟩ := hBip
  have cut (d : Arrow) (hd : d ∈ D) : d.1 ∈ S ↔ d.2 ∉ S := by
    have hm := mem_image_of_mem edgeOf hd
    rw [hedges] at hm
    exact hcut d.1 d.2 (sdiff_subset hm)
  have solF := decompose D p hp hr S cut
  rw [hedges] at solF
  have solR := singles R V (fun x y h => hOn x y (hR h))
  have sol := Sol.join disjoint_sdiff solR solF
  rw [union_sdiff_of_subset hR] at sol
  exact Sol.mono (by omega) sol

theorem bip_linear : ∃ b : ℕ, ∀ (E : Edges) (V : Finset ℕ),
    On E V → Bip E V → Sol E (b * V.card) := ⟨2, bip_two⟩

end EG184
