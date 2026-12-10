import Submission.R970.BoxCert10
import Submission.R970.GraphFields10

/-! # The primary producer's tag fields give `GraphSupply.Geometry` on its actual box -/
namespace Erdos970.GraphSupply
open GraphFields10 F185 PhysicalBox10 LargeGraphRows10 Finset

abbrev wordBox (m : ℕ) (ps : Finset ℕ) (gs : Finset (List ℕ)) : Box ℕ (List ℕ) :=
  ⟨m,ps,gs,id,List.prod⟩

theorem geometry_of_fields {s H m : ℕ} {Q R : ℝ} {ps : Finset ℕ} {gs : Finset (List ℕ)}
    (f : Fields s H Q R m ps gs) : Geometry (wordBox m ps gs) s H R Q := by
  refine ⟨Finset.ext (fun P => (f.terms P).trans mem_closedPrimes.symm),
    fun P _ u _ => Nat.mul_right_comm m P u.prod, ?_, ?_⟩
  · intro P hP u hu
    exact ⟨(f.each P hP u hu).1, (f.each P hP u hu).2.1⟩
  · intro P hP u hu
    obtain ⟨lo,hi,sq,rough⟩ := (f.each P hP u hu).2.2
    exact ⟨lo,hi,sq,rough⟩

end Erdos970.GraphSupply
