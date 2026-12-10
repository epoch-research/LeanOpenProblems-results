import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Plan20.WittGrade

/-! .                                                                       

                                                                                         
                                                                                           
                                                                                            
                                               -/

noncomputable section

namespace Erdos1083.PolarClaims5

open Submodule QuadraticMap
open Module (finrank)

section Representatives

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {X : Finset (Space (Dual V))} {Y : Finset (Space V)}

/-- .                                                                                 
                                                                            -/
structure NegGradeOne (Q : QuadraticForm ℝ V) (G : QuadricCore.Good (associated Q))
    (x : X → V) (y : Y → V) : Prop where
  red_grade (U : X) : associated Q G.e (x U) = 1
  blue_grade (S : Y) : associated Q G.e (y S) = 1
  red_neg (U : X) : Q (x U) < 0
  blue_null (S : Y) : Q (y S) = 0
  red_span (U : X) : ℝ ∙ associated Q (x U) = U.val
  blue_span (S : Y) : ℝ ∙ y S = S.val

namespace NegGradeOne

variable {Q : QuadraticForm ℝ V} {G : QuadricCore.Good (associated Q)} {x : X → V} {y : Y → V}

/-- .                                                                                -/
theorem annihilates_iff (h : NegGradeOne Q G x y) (U : X) (S : Y) :
    Annihilates U.val S.val ↔ associated Q (x U) (y S) = 0 := by
  rw [← h.red_span U, ← h.blue_span S, Annihilates, span_singleton_le_iff_mem]
  change associated Q (x U) ∈ ((ℝ ∙ y S).dualAnnihilator : Set (Dual V)) ↔ _
  simp

theorem red_injective (h : NegGradeOne Q G x y) : Function.Injective x := by
  intro U U' heq
  apply Subtype.ext
  rw [← h.red_span U, ← h.red_span U', heq]

theorem blue_injective (h : NegGradeOne Q G x y) : Function.Injective y := by
  intro S S' heq
  apply Subtype.ext
  rw [← h.blue_span S, ← h.blue_span S', heq]

theorem red_ne_zero (h : NegGradeOne Q G x y) (U : X) : x U ≠ 0 := by
  intro hu
  simpa [hu] using h.red_grade U

theorem blue_ne_zero (h : NegGradeOne Q G x y) (S : Y) : y S ≠ 0 := by
  intro hs
  simpa [hs] using h.blue_grade S

end NegGradeOne
end Representatives

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {Q : QuadraticForm ℝ V}

omit [FiniteDimensional ℝ V] in
private theorem red_generator {U : Space (Dual V)} (hU : LinearCarrier 0 U)
    (h : ∃ r : V, Q r < 0 ∧ associated Q r ∈ U) :
    ∃ r : V, Q r < 0 ∧ ℝ ∙ associated Q r = U := by
  obtain ⟨r, hr, hrU⟩ := h
  have hcov : associated Q r ≠ 0 := by
    intro hz
    apply hr.ne
    simpa only [associated_eq_self_apply, LinearMap.zero_apply] using DFunLike.congr_fun hz r
  exact ⟨r, hr, (eq_span_singleton_of_mem_of_finrank_eq_one hU hrU hcov).symm⟩

/-- .                                                                             
                                                              -/
private theorem blue_generator {S : Space V} (hS : RealCanon (associated Q) 0 S) :
    ∃ b : V, b ≠ 0 ∧ Q b = 0 ∧ ℝ ∙ b = S := by
  change QuadricCore.Carrier (associated Q) 0 S at hS
  obtain ⟨b, hbS, hb⟩ := exists_mem_ne_zero_of_ne_bot hS.ne_bot
  rcases hS with ⟨hn, hd⟩ | ⟨⟨H⟩, hd⟩
  · exact ⟨b, hb, (associated_eq_self_apply ℝ Q b).symm.trans (hn b hbS b hbS),
      (eq_span_singleton_of_mem_of_finrank_eq_one hd hbS hb).symm⟩
  · let C : LinearMap.BilinForm ℝ V := associated Q
    have hs : C.IsSymm := ⟨associated_isSymm ℝ Q⟩
    have := (H.finrank_range_ge (QuadricCore.restrict_symm C hs S)).trans
      (C.restrict S).finrank_range_le
    omega

variable {A B R : ℕ} {X : Finset (Space (Dual V))} {Y : Finset (Space V)}

/-- .                                                                              
                                                                         -/
theorem exists_neg_grade_one_of_rank (hdim : finrank ℝ V = A + B + 1) (hA : 1 ≤ A)
    (h3 : 3 ≤ finrank ℝ V) (hX : Good LinearCarrier A 0 R X)
    (hY : Good (RealCanon (associated Q)) B 0 R Y) (ha : Admissible .neg A B Q X) :
    ∃ (G : QuadricCore.Good (associated Q)) (x : X → V) (y : Y → V), NegGradeOne Q G x y := by
  classical
  obtain ⟨hp, hn, hneg⟩ := ha
  choose r hr hrU using fun U : X => red_generator (hX.mem_carrier U U.property) (hneg U U.property)
  choose b hb0 hb hbS using fun S : Y => blue_generator (hY.mem_carrier S S.property)
  have hr0 (U : X) : r U ≠ 0 := fun hz => by simpa [hz] using hr U
  obtain ⟨G, hG⟩ := WittGrade.exists_good_of_full_signature Q (by omega) (by omega) (by omega)
    h3 (Sum.elim r b) (Sum.rec hr0 hb0)
  let g := associated Q G.e
  let rep (v : V) := (g v)⁻¹ • v
  have gr (U : X) : g (r U) ≠ 0 := hG (.inl U)
  have gb (S : Y) : g (b S) ≠ 0 := hG (.inr S)
  have grade (v : V) (hv : g v ≠ 0) : g (rep v) = 1 := by simp [rep, hv]
  refine ⟨G, fun U => rep (r U), fun S => rep (b S),
    ⟨fun U => grade _ (gr U), fun S => grade _ (gb S), ?_, ?_, ?_, ?_⟩⟩
  · intro U
    simp only [rep, Q.map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr (inv_ne_zero (gr U))) (hr U)
  · intro S
    simp [rep, Q.map_smul, hb S]
  · intro U
    simp only [rep, map_smul]
    rw [span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (gr U))), hrU]
  · intro S
    dsimp only [rep]
    rw [span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (gb S))), hbS]

/-- .                                                                              
                                                                                   -/
theorem exists_neg_grade_one (hdim : finrank ℝ V = A + B + 1) (hA : 1 ≤ A) (hAB : A ≤ B)
    (hX : Good LinearCarrier A 0 R X) (hY : Good (RealCanon (associated Q)) B 0 R Y)
    (ha : Admissible .neg A B Q X) :
    ∃ (G : QuadricCore.Good (associated Q)) (x : X → V) (y : Y → V), NegGradeOne Q G x y :=
  exists_neg_grade_one_of_rank hdim hA (by omega) hX hY ha

end Erdos1083.PolarClaims5
