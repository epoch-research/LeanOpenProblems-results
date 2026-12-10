import Submission.Proof713.AliasMixTree

/-! The actual six-line path, in the row order of `Alias713`. A short finite
certificate checks the cost of exposing the remaining roles for each triple. -/
open SimpleGraph Finset Function
namespace Erdos713.AliasLow
open Erdos713.Seq Alias
namespace Role

def order : Role → List Role
  | .x 0 => [.x 0, .m 0, .m 1, .x 1, .a 2, .x 3, .a 4, .m 3, .m 5, .x 5, .a 3, .x 2, .a 6, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .x 1 => [.x 1, .m 0, .m 3, .x 0, .a 2, .x 5, .a 3, .m 1, .m 2, .x 3, .a 4, .x 6, .a 0, .m 5, .m 4, .x 2, .a 6, .x 4, .a 1, .a 5]
  | .x 2 => [.x 2, .m 5, .x 3, .a 6, .m 1, .x 0, .a 4, .m 0, .x 1, .a 2, .m 3, .x 5, .a 3, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .x 3 => [.x 3, .m 1, .m 5, .x 0, .a 4, .x 2, .a 6, .m 0, .x 1, .a 2, .m 3, .x 5, .a 3, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .x 4 => [.x 4, .m 4, .x 6, .a 1, .m 2, .x 5, .a 0, .m 3, .x 1, .a 3, .m 0, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .x 5 => [.x 5, .m 2, .m 3, .x 6, .a 0, .x 1, .a 3, .m 4, .m 0, .x 4, .a 1, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .x 6 => [.x 6, .m 2, .m 4, .x 5, .a 0, .x 4, .a 1, .m 3, .x 1, .a 3, .m 0, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .a 0 => [.a 0, .m 2, .x 5, .x 6, .m 3, .m 4, .x 1, .a 3, .x 4, .a 1, .m 0, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .a 1 => [.a 1, .m 4, .x 6, .x 4, .m 2, .x 5, .a 0, .m 3, .x 1, .a 3, .m 0, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .a 2 => [.a 2, .m 0, .x 0, .x 1, .m 1, .m 3, .x 3, .a 4, .x 5, .a 3, .m 5, .m 2, .x 2, .a 6, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .a 3 => [.a 3, .m 3, .x 1, .x 5, .m 0, .m 2, .x 0, .a 2, .x 6, .a 0, .m 1, .m 4, .x 3, .a 4, .x 4, .a 1, .m 5, .x 2, .a 6, .a 5]
  | .a 4 => [.a 4, .m 1, .x 3, .x 0, .m 5, .m 0, .x 2, .a 6, .x 1, .a 2, .m 3, .x 5, .a 3, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .a 5 => [.a 5, .x 0, .m 0, .m 1, .x 1, .a 2, .x 3, .a 4, .m 3, .m 5, .x 5, .a 3, .x 2, .a 6, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1]
  | .a 6 => [.a 6, .m 5, .x 2, .x 3, .m 1, .x 0, .a 4, .m 0, .x 1, .a 2, .m 3, .x 5, .a 3, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .m 0 => [.m 0, .x 0, .x 1, .a 2, .m 1, .m 3, .x 3, .a 4, .x 5, .a 3, .m 5, .m 2, .x 2, .a 6, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .m 1 => [.m 1, .x 3, .x 0, .a 4, .m 5, .m 0, .x 2, .a 6, .x 1, .a 2, .m 3, .x 5, .a 3, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]
  | .m 2 => [.m 2, .x 5, .x 6, .a 0, .m 3, .m 4, .x 1, .a 3, .x 4, .a 1, .m 0, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .m 3 => [.m 3, .x 1, .x 5, .a 3, .m 0, .m 2, .x 0, .a 2, .x 6, .a 0, .m 1, .m 4, .x 3, .a 4, .x 4, .a 1, .m 5, .x 2, .a 6, .a 5]
  | .m 4 => [.m 4, .x 6, .x 4, .a 1, .m 2, .x 5, .a 0, .m 3, .x 1, .a 3, .m 0, .x 0, .a 2, .m 1, .x 3, .a 4, .m 5, .x 2, .a 6, .a 5]
  | .m 5 => [.m 5, .x 2, .x 3, .a 6, .m 1, .x 0, .a 4, .m 0, .x 1, .a 2, .m 3, .x 5, .a 3, .m 2, .x 6, .a 0, .m 4, .x 4, .a 1, .a 5]

theorem order_spec : ∀ r : Role, (order r).length = 20 ∧ ∀ v : Role, v ∈ order r := by decide
theorem near_row : ∀ (j : Fin 6) (v : Role), v ∈ near (.m j) ↔
    v = .a (anchor j.castSucc.castSucc) ∨ v = .x (parent j.castSucc.castSucc) ∨
      ∃ i, child j.castSucc.castSucc = some i ∧ v = .x i := by decide
theorem near_symm : ∀ i j : Role, i ∈ near j ↔ j ∈ near i := by decide
set_option maxHeartbeats 8000000 in
theorem wedge_cert : ∀ i j k : Role, i ∈ near j → k ∈ near j → i ≠ k →
    work false near {i,j,k} (order j) ≤ 18 := by decide +kernel
set_option maxHeartbeats 50000000 in
theorem thin_cert : ∀ i j k : Role, free3 i j k →
    work true near {i,j,k} (order i) ≤ 16 ∨ work true near {i,j,k} (order j) ≤ 16 ∨
      work true near {i,j,k} (order k) ≤ 16 := by decide +kernel

end Role
end Erdos713.AliasLow
