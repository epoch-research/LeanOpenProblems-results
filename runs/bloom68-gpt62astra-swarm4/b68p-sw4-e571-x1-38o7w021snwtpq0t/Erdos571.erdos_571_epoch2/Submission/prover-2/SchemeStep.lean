import Submission.RealScheme
import Submission.ExponentRecursion
import Submission.SparseLift
import Submission.LiftConnected

namespace Erdos571.Rooted
open SimpleGraph Filter Fintype Asymptotics

/-- The upper estimate needed to lift a connected containing graph. -/
def LiftInput : Prop := ∀ {W E : Type} [Fintype W] [Fintype E]
    (l r : E → W) (side : W → Bool), (∀ e, side (l e) = false) → (∀ e, side (r e) = true) →
    Function.Injective (fun e => s(l e, r e)) → (Lift.base l r).Connected →
    ∀ (k : ℕ), 0 < k → ∀ (y : ℝ), 0 ≤ y → y < 1 →
    ((fun n : ℕ => (extremalNumber n (Lift.base l r) : ℝ)) =O[atTop] fun n : ℕ => (n:ℝ)^(1+y)) →
    (fun n : ℕ => (extremalNumber n (Lift.apexLift l r side k) : ℝ)) =O[atTop]
        fun n : ℕ => (n:ℝ)^(1+1/((k:ℝ)+1-y))

theorem scheme_step_of (hlift : LiftInput) (a b k : ℕ) (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k)
    (hs : Scheme a b) : Scheme (a + (k-1)*b) (a + k*b) := by
  classical
  obtain ⟨R,A,B,fR,fA,fB,T,ht,hA,hB,h⟩ := hs
  refine ⟨Bool ⊕ R, A ⊕ B × Fin (k-1), A ⊕ B × Fin k, inferInstance, inferInstance,
    inferInstance, T.sparse k hk, T.sparse_touches ht k hk, ?_, ?_, ?_⟩
  · simp [hA, hB, Nat.mul_comm]
  · simp [hA, hB, Nat.mul_comm]
  intro t htpos
  obtain ⟨V,E,fV,fE,H,hne,hconn,⟨f⟩,hup⟩ := h t htpos
  let _ := hne
  have hne' : Nonempty (OG.FE V E k) := ⟨.inl (H.l (Classical.choice hne))⟩
  refine ⟨Lift.UV V E k, OG.FE V E k, inferInstance, inferInstance, H.full k hk, hne', ?_,
    ⟨(T.sparseBlowMap ht (Fin t) k hk).trans (f.full k hk)⟩, ?_⟩
  · rw [H.full_graph]
    exact H.apex_connected hconn k hk
  · rw [H.full_graph, lift_exponent a b k ha hab hk]
    have hbp : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
    have hap : (0:ℝ) < a := by exact_mod_cast ha
    have haf : (a:ℝ) / b ≤ 1 := (div_le_one hbp).mpr (by exact_mod_cast hab)
    apply hlift H.l H.r H.side H.hl H.hr H.inj hconn k hk _ (sub_nonneg.mpr haf)
      (sub_lt_self _ (div_pos hap hbp))
    convert hup using 1
    funext n
    congr 1
    ring

end Erdos571.Rooted
