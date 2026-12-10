import Submission.StepInvariant
import Submission.StepPowerMap
import Submission.ApexArithmetic
import Submission.BCLower
import Submission.Claw

/-! # Realization of rational exponents by the two-apex step

This combines the upper transfer with an induction on the offset from 1. At every
intermediate offset the upper bound holds for *all* positive powers of the chosen
rooted graph. Only at the very end do we fix the power given by the algebraic
lower-bound construction.
-/

open Filter Asymptotics SimpleGraph
namespace Erdos571

/-- Every finite properly colored connected base with exponent at most `1+x` gives an
upper bound at the transformed exponent for its apex graph. -/
def ApexTransferLaw : Prop := ∀ {V : Type} [Fintype V] (B : SimpleGraph V) (c : V → Bool),
  B.Connected → (∀ {u v : V}, B.Adj u v → c u ≠ c v) → ∀ (j : ℕ), 1 ≤ j → ∀ (x : ℝ),
  0 ≤ x → x < 1 →
  (fun n : ℕ => (extremalNumber n B : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 + x)) →
  (fun n : ℕ => (extremalNumber n (apexGraph B c j) : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (1 + 1 / ((j : ℝ) + 1 - x)))

private theorem contained_upper {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G ⊑ H) {g : ℕ → ℝ} (he : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] g) :
    (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] g := by
  apply IsBigO.trans _ he
  apply isBigO_of_le
  intro n
  simp only [Real.norm_natCast, Nat.cast_le]
  exact h.extremalNumber_le

private structure Package (x : ℚ) where
  R : Type
  U : Type
  fR : Finite R
  fU : Finite U
  iR : Nonempty R
  iU : Nonempty U
  B : SimpleGraph (R ⊕ U)
  c : R ⊕ U → Bool
  proper : ∀ {v w}, B.Adj v w → c v ≠ c w
  connected : B.Connected
  independent : ∀ r s : R, ¬ B.Adj (.inl r) (.inl s)
  le_edges : Nat.card U ≤ Nat.card B.edgeSet
  offset : x = 1 - (Nat.card U : ℚ) / (Nat.card B.edgeSet : ℚ)
  upper : ∀ t : ℕ, 0 < t →
    (fun n : ℕ => (extremalNumber n (rootPower B (Fin t)) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ)))

private abbrev K := completeBipartiteGraph (Fin 1) (Fin 1)

private def unitPowerCopy (t : ℕ) : Copy (rootPower K (Fin t)) (completeBipartiteGraph (Fin 1) (Fin t)) := by
  let g : PowVert (Fin 1) (Fin 1) (Fin t) → (Fin 1 ⊕ Fin t) := Sum.map id Prod.fst
  have hgi : Function.Injective g :=
    Sum.map_injective.mpr ⟨Function.injective_id, fun x y h => Prod.ext h (Subsingleton.elim ..)⟩
  exact ⟨⟨g, by rintro (r | i) (s | j) h <;> exact h.1⟩, hgi⟩

private theorem star_upper (t : ℕ) : (fun n : ℕ => (extremalNumber n
    (completeBipartiteGraph (Fin 1) (Fin t)) : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1+(0:ℝ))) := by
  classical
  apply IsBigO.of_bound (t : ℝ)
  apply Eventually.of_forall
  intro n
  simp only [add_zero, Real.rpow_one, Real.norm_natCast]
  have he := extremalNumber_le_iff (V := Fin n) (completeBipartiteGraph (Fin 1) (Fin t)) (t*n)
  rw [Fintype.card_fin] at he
  norm_cast
  apply he.mpr
  intro G _ hg
  have hd := (free_star_iff_degree_lt G t).mp hg
  have hn : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, t := Finset.sum_le_sum (fun v _ => (hd v).le)
  rw [G.sum_degrees_eq_twice_card_edges] at hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm n t] at hn
  omega

private theorem basePackage : Nonempty (Package 0) := by
  have hkcol : ∀ {v w}, K.Adj v w → v.isRight ≠ w.isRight := by
    rintro (v|v) (w|w) h <;> simp_all [K]
  have he : Nat.card K.edgeSet = 1 := by
    have h := encard_edgeSet_completeBipartiteGraph (W₁ := Fin 1) (W₂ := Fin 1)
    change ENat.card K.edgeSet = _ at h
    simp only [ENat.card_eq_coe_natCard, Nat.card_fin, Nat.cast_one, one_mul] at h
    exact_mod_cast h
  refine ⟨{
    R := Fin 1
    U := Fin 1
    fR := inferInstance
    fU := inferInstance
    iR := inferInstance
    iU := inferInstance
    B := K
    c := Sum.isRight
    proper := @hkcol
    connected := ?_
    independent := by simp [K]
    le_edges := by simp [he]
    offset := by simp [he]
    upper := ?_ }⟩
  · have htop : K = ⊤ := by
      ext (u|u) (v|v) <;> simp [K, Subsingleton.elim u v]
    rw [htop]; exact connected_top
  · intro t _; simpa using contained_upper ⟨unitPowerCopy t⟩ (star_upper t)

private theorem stepPackage (law : ApexTransferLaw) (x : ℚ) (j : ℕ)
    (hx₀ : 0 ≤ x) (hx₁ : x < 1) (hj : 1 ≤ j) :
    Nonempty (Package x) → Nonempty (Package (1 / ((j:ℚ)+1-x))) := by
  classical
  rintro ⟨P⟩
  have := P.fR; have := P.fU; have := P.iR; have := P.iU
  have ha : 0 < Nat.card P.U := Nat.card_pos
  have hb := ha.trans_le P.le_edges
  refine ⟨{
    R := StepR P.c
    U := StepU P.B P.c j
    fR := inferInstance
    fU := inferInstance
    iR := inferInstance
    iU := inferInstance
    B := stepGraph P.B P.c j
    c := stepColor P.B P.c j
    connected := stepGraph_connected P.B P.c j P.connected @P.proper hj
    independent := stepGraph_no_rootEdges P.B P.c j P.independent hj
    proper := stepColor_proper P.B P.c j hj
    le_edges := ?_
    offset := ?_
    upper := ?_ }⟩
  · rw [natCard_stepU _ _ _ @P.proper, natCard_stepEdge _ _ _ @P.proper, add_comm (Nat.card P.U)]
    gcongr; omega
  · rw [natCard_stepU _ _ _ @P.proper, natCard_stepEdge _ _ _ @P.proper]
    apply (congrArg (fun z : ℚ => 1/((j : ℚ)+1-z)) P.offset).trans
    exact (apex_ratio_step hb ha P.le_edges hj).symm
  · intro t ht
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    let _ := Fintype.ofFinite (PowVert P.R P.U (Fin t))
    apply contained_upper (rootPower_stepGraph_isContained P.B P.c j (Fin t) hj P.independent)
    have h := law (rootPower P.B (Fin t)) (P.c ∘ powFold) (rootPower_connected _ P.connected)
      (rootPower_color P.B P.c @P.proper) j hj x (by exact_mod_cast hx₀) (by exact_mod_cast hx₁) (P.upper t ht)
    push_cast
    exact h

/-- The universal extremal-number realization follows from the two-apex upper transfer. -/
theorem realization_of_apexTransfer (law : ApexTransferLaw) (α : ℚ) (hα : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  classical
  obtain ⟨P⟩ := apex_rat_induction (fun x => Nonempty (Package x)) basePackage
    (stepPackage law) (α-1) (by linarith) (by linarith)
  have := P.fR; have := P.fU; have := P.iU
  obtain ⟨t, ht, hl⟩ := Lower.exists_rootPower_lower P.B P.independent P.le_edges
  have he : (α : ℝ) = 2 - (Nat.card P.U : ℝ) / Nat.card P.B.edgeSet := by
    have h' := P.offset
    have hq : α = 2 - (Nat.card P.U : ℚ) / Nat.card P.B.edgeSet := by linarith
    simpa using congrArg (fun r : ℚ => (r : ℝ)) hq
  let H := rootPower P.B (Fin t)
  let _ := Fintype.ofFinite (PowVert P.R P.U (Fin t))
  let e := Fintype.equivFin (PowVert P.R P.U (Fin t))
  let I := Iso.map e H
  have hc : H.IsBipartite := by
    let C : H.Coloring Bool := Coloring.mk (P.c ∘ powFold) (rootPower_color P.B P.c @P.proper)
    simpa only [Fintype.card_bool] using C.colorable
  refine ⟨_, _, Colorable.of_hom I.symm.toHom hc, ?_⟩
  simp_rw [← extremalNumber_congr_right I]
  refine ⟨?_, ?_⟩
  · have hu := P.upper t ht
    push_cast at hu
    simpa only [show (1:ℝ) + ((α:ℝ) - 1) = α by ring] using hu
  · rwa [he]

end Erdos571
