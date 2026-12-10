import Submission.Proof.Work.MarkerCutContracts10
import Submission.Proof.Work.HamSandwich
import Submission.Proof.Work.ComponentBound
import Submission.Proof.Work3.TraceCombined

/-!
.                                                                          

                                                                                       
                                                                                      
                                                                                         
                                                                                            

                                                                                        
                                                                                        
                                                                                
-/

namespace Erdos1083.MarkerCut10

universe u
open Finset MvPolynomial
open scoped Classical

/-- .                                                                            -/
abbrev degreeBudget (H : ℕ) := 2 * H^2

/-- .                                                                                    
                                                                                  -/
theorem hamBlocks (H : ℕ) (hH : 1 ≤ H) : HamBlocks.{u} H (degreeBudget H) := by
  intro b α E y
  obtain ⟨F,hF,hd,hs⟩ := HamCut.Partition.exists_sign_partition_blocks HamCut.sandwichOracle
    hH (fun e : E => y e) b
  refine ⟨F,hF,hd,fun s => ?_⟩
  have h := hs s
  simp only [HamCut.Partition.cellLabels, univ_eq_attach,
    filter_attach (fun e => HamCut.Partition.InSignCell F s (y e)), card_map, card_attach, Fintype.card_coe] at h
  refine (Finset.card_le_card ?_).trans h
  intro e he
  obtain ⟨he,heS⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨he, fun i => ?_⟩
  have hz := heS i
  cases hi : s i <;> simpa only [hi, side, HamCut.Partition.StrictSide] using hz

/-- .                                                           -/
theorem ambientAt (H : ℕ) : AmbientAt H := Partition.card_nonzeroComponent_representatives

/-- .                                                                           -/
theorem traceAt (H r D : ℕ) : ∃ T, TraceAt H r D T :=
  Trace.wall_component_image H r D (fun j _ => ambientAt j)

/-- .                                                                              -/
theorem exists_cut_with_degree (H : ℕ) (hH : 1 ≤ H) :
    ∃ C : ℕ, 1 ≤ C ∧ CutFamily.{u} H C (degreeBudget H) :=
  exists_of_oracles H (degreeBudget H) hH (hamBlocks H hH) (ambientAt H) (traceAt H (H-1) 2)

/-- .                                                                                       
                                                                                          -/
theorem exists_cut (H : ℕ) (hH : 1 ≤ H) :
    ∃ C d : ℕ, 1 ≤ C ∧ 1 ≤ d ∧ CutFamily.{u} H C d := by
  obtain ⟨C,hC,h⟩ := exists_cut_with_degree.{u} H hH
  exact ⟨C, degreeBudget H, hC, Nat.mul_pos (by decide) (pow_pos hH _), h⟩

end Erdos1083.MarkerCut10
