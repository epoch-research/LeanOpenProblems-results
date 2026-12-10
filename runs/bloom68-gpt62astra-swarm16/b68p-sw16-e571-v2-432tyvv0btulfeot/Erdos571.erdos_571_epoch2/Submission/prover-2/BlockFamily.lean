import Submission.BlocksBase
import Submission.BlocksStep
import Submission.ToIncidence

/-! Arithmetic and power-family induction for the apex-subdivision construction. -/

namespace Erdos571
open Fintype Filter SimpleGraph

abbrev PowerUpper {V : Type} (H : SimpleGraph V) (x : ℚ) :=
  (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ) ^ (1 + (x:ℝ)))

/-- A family of graphs with the upper bound and lower-bound block certificates. -/
def RealizableUpper (x : ℚ) : Prop :=
  ∃ A B C : Type, ∃ _ : Fintype A, ∃ _ : Fintype B, ∃ _ : Fintype C,
    Nonempty B ∧ Nonempty C ∧ card B ≤ card C ∧ x = 1 - (card B : ℚ)/(card C : ℚ) ∧
    ∀ p : ℕ, 0 < p → ∃ X Y : Type, ∃ _ : Fintype X, ∃ _ : Fintype Y, ∃ R : X→Y→Prop,
       (∃ x y, R x y) ∧ (incidenceGraph R).Connected ∧
       Nonempty (Blocks (incidenceGraph R) (Fin p) A B C) ∧ PowerUpper (incidenceGraph R) x

theorem realizableUpper_zero : RealizableUpper 0 := by
  refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,le_rfl,by simp,?_⟩
  intro p hp
  exact ⟨Unit, Fin p, inferInstance, inferInstance, baseRel p, ⟨(),⟨0,hp⟩,trivial⟩,
    baseRel_connected _, baseRel_blocks _, by simpa [PowerUpper] using baseRel_extremal_isBigO p⟩

/-- The finite cardinal identities for the block certificate suffice for the negative
continued-fraction step, given the `O` estimate for the actual transformed graph. -/
theorem RealizableUpper.step {x : ℚ} (h : RealizableUpper x) (k : ℕ)
    (force : ∀ {X Y : Type} [Fintype X] [Fintype Y] (R : X → Y → Prop),
      (∃ x y, R x y) → (incidenceGraph R).Connected → PowerUpper (incidenceGraph R) x →
      (Step.graph R k).Connected ∧ (Step.graph R k).IsBipartite ∧
        PowerUpper (Step.graph R k) (1/((k:ℚ)+2-x))) :
    RealizableUpper (1/((k:ℚ)+2-x)) := by
  classical
  obtain ⟨A,B,C,fA,fB,fC,nB,nC,hBC,hx,ev⟩ := h
  refine ⟨A⊕Bool,B⊕(C×Fin k),(C×Fin (k+1))⊕B,inferInstance,inferInstance,inferInstance,
    nB.map Sum.inl,nB.map Sum.inr,?_,?_,?_⟩
  · simp only [card_sum,card_prod,card_fin,Nat.mul_succ]; omega
  · simp only [card_sum,card_prod,card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    have cpos : 0 < (card C : ℚ) := by exact_mod_cast (Fintype.card_pos_iff.mpr nC)
    have bpos : 0 < (card B : ℚ) := by exact_mod_cast (Fintype.card_pos_iff.mpr nB)
    have hden : (card C:ℚ)*((k:ℚ)+1)+(card B:ℚ) ≠ 0 := by positivity
    have hneq : (k:ℚ)+2-x ≠ 0 := by
      rw [hx]; linarith [div_pos bpos cpos, Nat.cast_nonneg (α:=ℚ) k]
    have hCx : (card C : ℚ)*x = (card C : ℚ)-(card B : ℚ) := by
      rw [hx]; field_simp [cpos.ne']
    field_simp [hden,hneq]
    nlinarith [hCx]
  · intro t ht
    obtain ⟨X,Y,fX,fY,R,he,hconn,⟨b⟩,hub⟩ := ev t ht
    obtain ⟨hconn',hbi',ho'⟩ := force R he hconn hub
    have hedge : ∃ u v, (Step.graph R k).Adj u v := by
      obtain ⟨e,_,_⟩ := he; exact ⟨_,_,Step.adj_apex_old (.inl e)⟩
    obtain ⟨X',Y',fX',fY',P,nX',nY',⟨f⟩⟩ := exists_iso_incidence_of_isBipartite_of_exists_adj (Step.graph R k) hbi' hedge
    have hE : ∃ x y, P x y := by
      obtain ⟨i,j,hij⟩ := hedge
      have h := f.toHom.map_adj hij
      change (incidenceGraph P).Adj (f i) (f j) at h
      rcases hi : f i with xi|yi <;> rcases hj : f j with xj|yj <;>
        simp only [hi,hj,incidenceGraph.inl_inr,incidenceGraph.inr_inl,incidenceGraph.not_inl_inl,
          incidenceGraph.not_inr_inr] at h <;> exact ⟨_,_,h⟩
    refine ⟨X',Y',fX',fY',P,hE,f.connected_iff.mp hconn', ⟨(b.step k).map f.toCopy⟩,?_⟩
    simpa only [PowerUpper,extremalNumber_congr_right f.symm] using ho'

end Erdos571
