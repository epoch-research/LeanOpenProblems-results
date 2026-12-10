import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-! Isolation of low positive degrees: the vertex type never changes. -/
namespace HeavyTag713
open SimpleGraph Finset
open scoped Classical
variable {C : Type*} [Fintype C]

/-- A certificate that the result is obtained precisely by repeatedly
isolating a vertex of *current* degree in `[1,D)`. -/
inductive LowPruning (D : ℕ) : SimpleGraph C → SimpleGraph C → Prop where
  | stop (Q : SimpleGraph C) : LowPruning D Q Q
  | isolate {Q R : SimpleGraph C} (v : C) (hv : 0 < Q.degree v) (hlo : Q.degree v < D)
      (tail : LowPruning D (Q.deleteIncidenceSet v) R) : LowPruning D Q R

theorem LowPruning.le {D : ℕ} {Q R : SimpleGraph C} (h : LowPruning D Q R) : R ≤ Q := by
  induction h with
  | stop => exact le_rfl
  | isolate v _ _ _ ih => exact ih.trans (deleteIncidenceSet_le _ v)

/-- A terminal spanning subgraph after genuine low-degree isolations. The
number of deleted edges is at most `(D-1)` times the initial support size. -/
theorem exists_isolation_pruning (Q : SimpleGraph C) (D : ℕ) :
    ∃ R, LowPruning D Q R ∧ (∀ v, R.degree v = 0 ∨ D ≤ R.degree v) ∧
      Q.edgeFinset.card ≤ R.edgeFinset.card + (D-1)*Fintype.card Q.support := by
  classical
  have aux (n : ℕ) (A : SimpleGraph C) (hn : Nat.card A.support ≤ n) :
      ∃ R, LowPruning D A R ∧ (∀ v, R.degree v = 0 ∨ D ≤ R.degree v) ∧
        Nat.card A.edgeSet ≤ Nat.card R.edgeSet+(D-1)*n := by
    induction n generalizing A with
    | zero =>
      refine ⟨A,.stop _,fun v => Or.inl ?_,by simp⟩
      by_contra! h
      have hv := (A.degree_pos_iff_mem_support v).mp (Nat.pos_of_ne_zero h)
      have hpos : 0 < Nat.card A.support := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
      omega
    | succ n ih =>
      by_cases done : ∀ v, A.degree v = 0 ∨ D ≤ A.degree v
      · exact ⟨A,.stop _,done,Nat.le_add_right ..⟩
      push Not at done
      obtain ⟨v,hv,hlo⟩ := done
      let K := A.deleteIncidenceSet v
      have hvpos := Nat.pos_of_ne_zero hv
      have hs := A.card_support_deleteIncidenceSet ((A.degree_pos_iff_mem_support v).mp hvpos)
      simp only [← Nat.card_eq_fintype_card] at hs
      have hK : Nat.card K.support ≤ n := hs.trans (by omega)
      obtain ⟨R,cert,hd,loss⟩ := ih K hK
      refine ⟨R,.isolate v hvpos hlo cert,hd,?_⟩
      have h₁ : K.edgeFinset.card = A.edgeFinset.card - A.degree v := A.card_edgeFinset_deleteIncidenceSet v
      have h₂ := A.degree_le_card_edgeFinset v
      simp only [edgeFinset_card,← Nat.card_eq_fintype_card] at h₁ h₂
      calc
        _ = Nat.card K.edgeSet + A.degree v := by omega
        _ ≤ Nat.card R.edgeSet+(D-1)*n+(D-1) := Nat.add_le_add loss (by omega)
        _ = _ := by rw [Nat.mul_succ,Nat.add_assoc]
  simpa only [edgeFinset_card,← Nat.card_eq_fintype_card] using aux _ Q le_rfl

/-- Convenient cutoff interface for the quotient theorem, with an edge-count
loss bound in terms of the number of *all* class labels. -/
theorem prune_low_degree (Q : SimpleGraph C) (D : ℕ) :
    ∃ R : SimpleGraph C, R ≤ Q ∧ (∀ v, 0 < R.degree v → D ≤ R.degree v) ∧
      Q.edgeFinset.card ≤ R.edgeFinset.card+(D-1)*Fintype.card C := by
  obtain ⟨R,h,hd,loss⟩ := exists_isolation_pruning Q D
  exact ⟨R,h.le,fun v hv => (hd v).resolve_left hv.ne',loss.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _)) _)⟩

/-- Enumeration-independent form, including the case of an empty vertex type. -/
theorem prune_low_degree_finite {W : Type*} [Finite W] (Q : SimpleGraph W) (D : ℕ) :
    ∃ R : SimpleGraph W, R ≤ Q ∧ (∀ v, 0 < Nat.card (R.neighborSet v) → D ≤ Nat.card (R.neighborSet v)) ∧
      Nat.card Q.edgeSet ≤ Nat.card R.edgeSet+(D-1)*Nat.card W := by
  classical
  let : Fintype W := Fintype.ofFinite W
  obtain ⟨R,hle,hdeg,hloss⟩ := prune_low_degree Q D
  refine ⟨R,hle,?_,?_⟩
  · simpa only [Nat.card_eq_fintype_card,R.card_neighborSet_eq_degree] using hdeg
  · simpa only [edgeFinset_card,← Nat.card_eq_fintype_card] using hloss

end HeavyTag713
