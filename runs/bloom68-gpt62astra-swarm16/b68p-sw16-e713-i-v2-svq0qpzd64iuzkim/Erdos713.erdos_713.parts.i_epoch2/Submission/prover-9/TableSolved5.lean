import Submission.ChartWindow
import Submission.TableNormalize5
import Submission.TableRoundLast5

/-! # Finite stability of characteristic-two affine charts -/
namespace Plane713
open SimpleGraph Finset Function
open scoped Classical BigOperators

/-- The square and commutation counts from a chart force a near-elementary-abelian-2 order. -/
theorem table_rounding_verified : TableRounding (1/1000000000000000000) 1 := by
  intro d hd T hu hb
  let ε : ℝ := 1/1000000000000000000
  change (1-16*ε)*(d:ℝ)^2 ≤ _ at hu
  change _ ≤ 64*ε*(d:ℝ)^3 at hb
  have hH : (#T.usedᶜ:ℝ) ≤ 16*ε*(d:ℝ)^2 := by
    have h : (#T.used:ℝ) + #T.usedᶜ = (d:ℝ)^2 := by
      exact_mod_cast (show #T.used+#T.usedᶜ=d^2 by simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using card_add_card_compl T.used)
    nlinarith only [h,hu]
  obtain ⟨a0,hs,hc⟩ := T.exists_normalizing_base hd
  let F := T.normalized a0
  have hi := (Nat.le_div_iff_mul_le hd).1 hs
  have hsq : ((∑ a, hammingDist ⇑(F a * F a) ⇑(1 : Equiv.Perm (Fin d)) : ℕ) : ℝ) ≤ 64*ε*(d:ℝ)^2 := by
    have h : ((∑ a, hammingDist ⇑(F a * F a) ⇑(1 : Equiv.Perm (Fin d)) : ℕ) : ℝ) * d ≤ #T.badTriples := by exact_mod_cast hi
    apply le_of_mul_le_mul_right (a:=(d:ℝ)) _ (Nat.cast_pos.mpr hd)
    nlinarith only [h,hb]
  obtain ⟨σ,hσ⟩ := PermClosure.exists_product_selector F T.used (T.normalized_latin a0)
  let τ (a : Fin d) := (σ.trans (F a)).trans σ.symm
  have hσ' : ((∑ a, ∑ b, hammingDist ⇑(F a * F b) ⇑(F (τ a b)) : ℕ):ℝ) ≤
      3*#(PermClosure.commErrors F) + 3*d*#T.usedᶜ := by exact_mod_cast hσ
  have hc' : (#(PermClosure.commErrors F):ℝ) ≤ 3*#T.badTriples := by exact_mod_cast hc
  have hD : 1000*ε ≤ TableThin.δ := by norm_num [ε,TableThin.δ]
  have hsmall2 : 64*ε*(d:ℝ)^2 ≤ TableThin.δ*(d:ℝ)^2 := by
    gcongr; norm_num [ε,TableThin.δ]
  have hsmall3 : 1000*ε*(d:ℝ)^3 ≤ TableThin.δ*(d:ℝ)^3 := mul_le_mul_of_nonneg_right hD (by positivity)
  have hholes : (#T.usedᶜ:ℝ) ≤ TableThin.δ*(d:ℝ)^2 := hH.trans <| mul_le_mul_of_nonneg_right (by norm_num [ε,TableThin.δ]) (sq_nonneg _)
  have hz : 0 ≤ ε*(d:ℝ)^3 := by dsimp [ε]; positivity
  have hsc : 3*(#(PermClosure.commErrors F):ℝ)+3*d*#T.usedᶜ ≤ 1000*ε*(d:ℝ)^3 := by
    nlinarith only [hc',hb,mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α:=ℝ) d),hz]
  obtain ⟨A,B,hAB⟩ := TableThin.exists_thin F T.used τ hd (T.normalized_latin a0)
    hholes (hsq.trans hsmall2) (hσ'.trans (hsc.trans hsmall3))
  exact TableThin.exists_pow_two_of_bounds hd hAB

/-- The finite uncolored four-cycle/non-Fano *family* has a strict multiplicative gap. -/
theorem chart_family_gap :
    ∃ γ : ℝ, 0<γ ∧ γ<1 ∧ ∃ K : ℕ, ∀ k≥K, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      LinearInc G → concreteNF.Free G → InWindow k (Fintype.card V) →
      2*(#G.edgeFinset:ℝ) < (1-γ)*Real.sqrt (Fintype.card V)^3 :=
  gap_of_rounding (by norm_num) table_rounding_verified

#print axioms chart_family_gap
end Plane713
