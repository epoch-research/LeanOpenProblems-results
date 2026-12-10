import Submission.PathCapFamily
import Submission.PathCapCount

/-! # Turning all four fibre bounds into choices outside arbitrary bounded sets -/
namespace E571.PathCap
open SimpleGraph Finset
noncomputable section
variable {n j A w r D U : ℕ} {H : Host n} {S : Finset (Path H j)}

open scoped Classical in
theorem Rich.clean (core : Rich S w r D) (degree : ∀ x, H.G.degree x ≤ D) (pin : OnePin S A)
    (hw : (j+1)*U*A ≤ w) (hr : U ≤ r) : Clean S U := by
  classical
  constructor
  · intro p hp X hX
    let T := fiber S Path.ends p.ends
    have hi : #(Ioo 0 j) ≤ j+1 := by rw [Nat.card_Ioo]; omega
    obtain ⟨q,hq,hfresh⟩ := exists_fresh_at T (Ioo 0 j) X (c := A) (fun i hi x _ =>
      pin p hp i (mem_Ioo.mp hi).1 (mem_Ioo.mp hi).2 x) (lt_of_le_of_lt (by
        apply le_trans _ hw; gcongr) (core.root p hp))
    exact ⟨q,(mem_fiber.mp hq).1,(mem_fiber.mp hq).2,fun i h₀ h₁ => hfresh i (mem_Ioo.mpr ⟨h₀,h₁⟩)⟩
  · intro p hp a b ha hb hab X hX
    by_cases zero : a+b = 0
    · exact ⟨p,hp,rfl,by omega,by omega⟩
    let T := fiber S (frame a b hab) (frame a b hab p)
    let I : Finset ℕ := (if a=1 then {0} else ∅) ∪ (if b=1 then {j} else ∅)
    have hI : #I ≤ a+b := (card_union_le ..).trans (by split_ifs <;> simp <;> omega)
    have hi {i} (h : i ∈ I) : (a = 1 ∧ i = 0) ∨ (b = 1 ∧ i = j) := by
      by_cases he : a = 1 <;> by_cases he' : b = 1 <;> simp_all only [I,if_true,if_false,mem_union,mem_singleton,notMem_empty,true_and,false_and,or_false,false_or]
    have common {q q' : Path H j} (hq : q ∈ T) (hq' : q' ∈ T) := (frame_eq_iff hab).mp
      ((mem_fiber.mp hq).2.trans (mem_fiber.mp hq').2.symm)
    have hits (i : ℕ) (hpos : i ∈ I) (x : Fin n) (_ : x ∈ X) : #(fiber T (·.pt i) x) ≤ D^(a+b-1) := by
      let bad := fiber T (·.pt i) x
      have atPin {q q' : Path H j} (hq : q ∈ bad) (hq' : q' ∈ bad) : q.pt i = q'.pt i :=
        (mem_fiber.mp hq).2.trans (mem_fiber.mp hq').2.symm
      rcases hi hpos with ⟨left,atLeft⟩|⟨right,atRight⟩
      · have count := card_fixed_interval degree bad (a := 0) (b := j-b) (by omega) (by omega) (by
          intro q hq q' hq' k _ hk
          by_cases h : i = k
          · exact h ▸ atPin hq hq'
          · exact common (mem_fiber.mp hq).1 (mem_fiber.mp hq').1 k (by omega) hk)
        simpa only [show 0+(j-(j-b)) = a+b-1 by omega] using count
      · have count := card_fixed_interval degree bad (a := a) (b := j) (by omega) le_rfl (by
          intro q hq q' hq' k hk hk'
          by_cases h : i = k
          · exact h ▸ atPin hq hq'
          · exact common (mem_fiber.mp hq).1 (mem_fiber.mp hq').1 k hk (by omega))
        simpa only [show a+(j-j) = a+b-1 by omega] using count
    obtain ⟨q,hq,hqX⟩ := exists_fresh_at T I X hits ((show #I*#X*D^(a+b-1) ≤ (a+b)*r*D^(a+b-1) by
      gcongr; exact hX.trans hr).trans_lt (core.leaves p hp a b ha hb (by omega) hab))
    exact ⟨q,(mem_fiber.mp hq).1,(mem_fiber.mp hq).2,fun h => hqX 0 (by simp [I,h]),fun h => hqX j (by simp [I,h])⟩

end
end E571.PathCap
