import Submission.Kernel
import Submission.Cap
import Submission.Levels
import Submission.Bridge
import Submission.Slow

/-!
# Uniform witnesses and a divergent hereditary cut budget

Strong induction on the minimum ordered-defect budget either finds a bounded
full-budget core or descends to a smaller-budget non-three-colorable cap. Every
small witness in the cap transfers back to original vertices. The resulting
uniform schedule has a divergent slow inverse.
-/

namespace E74

open SimpleGraph
universe u

/-- A deliberately generous uniform schedule of witness orders. -/
def schedule : ℕ → ℕ
  | 0 => 0
  | b + 1 => schedule b + 1 + Kernel.radiusBound (2 * (b + 1))
      (2 * (b + 1) * (schedule b + 1 + 3)) (b + 1)

lemma schedule_mono : Monotone schedule := by
  apply monotone_nat_of_le_succ
  intro b
  rw [schedule]
  omega

/-- Every finite non-three-colorable graph has a bounded witness at one of the
positive budget thresholds up to its own budget. -/
theorem finite_witness_at (b : ℕ) :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V), beta G = b → ¬ G.Colorable 3 →
      ∃ k, 0 < k ∧ k ≤ b ∧ Witness G k (schedule k) := by
  classical
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro V _ G hbeta hG
    cases b with
    | zero => exact False.elim (hG (beta_eq_zero_colorable G hbeta))
    | succ n =>
      let M := schedule n + 1
      let D := 2 * (n + 1) * (M + 3)
      have hM : 1 ≤ M := by dsimp [M]; omega
      obtain ⟨p, hp⟩ := exists_optimal G
      obtain ⟨S, hS, hdef⟩ := exists_terminals G p
      obtain ⟨lev, hlip, hpzero, T, hT, hTdef, hcover⟩ :=
        exists_levels G p S D (fun {_ _} h he => hdef h he)
      let P := G.induce {v | lev v ≤ D}
      have hTbound : T.card ≤ 2 * (n + 1) := by
        calc
          T.card ≤ S.card := hT
          _ ≤ 2 * cost G p := hS
          _ = 2 * (n + 1) := by rw [hp, hbeta]
      have hPle : beta P ≤ n + 1 := (beta_induce_le G _).trans_eq hbeta
      by_cases hless : beta P < n + 1
      · obtain ⟨q, hq⟩ := exists_optimal P
        let rho : V → Bool := fun v => if h : lev v ≤ D then q ⟨v, h⟩ else false
        have heq : (rho ∘ Subtype.val : {v : V // lev v ≤ D} → Bool) = q := by
          funext v
          simp [rho, v.property]
        have hrho : cost P (rho ∘ Subtype.val) = beta P :=
          (congrArg (cost P) heq).trans hq
        have hcost : cost (G.induce {v | lev v ≤ 2 * (n + 1) * (M + 3)})
            (rho ∘ Subtype.val) < n + 1 := hrho.trans_lt hless
        obtain ⟨a, ha, hcollar⟩ := exists_empty_collar G rho lev (n + 1) M hcost
        obtain ⟨W, hW, K, hKcost, hKcolor, htransfer⟩ :=
          cap_descent G p rho lev a M D hM ha
            (fun {_ _} h => hlip h) (fun {_ _} h he => hpzero h he)
            (fun {_ _} h hx hy he => hcollar h hx hy he)
        let : Finite W := hW
        have hKlt : beta K < n + 1 := hKcost.trans_lt (hrho.trans_lt hless)
        have hKnot : ¬ K.Colorable 3 := fun h => hG (hKcolor h)
        obtain ⟨k, hkpos, hkK, X, hXcard, hkX⟩ := ih (beta K) hKlt K rfl hKnot
        have hkn : k ≤ n := by omega
        have hXM : X.card ≤ M := by
          exact hXcard.trans ((schedule_mono hkn).trans (Nat.le_succ _))
        obtain ⟨Y, hYX, hXY⟩ := htransfer X hXM
        exact ⟨k, hkpos, by omega, Y, hYX.trans hXcard, hkX.trans hXY⟩
      · have hfull : beta P = n + 1 := by omega
        obtain ⟨U, _, hUcard, hUbeta⟩ := Kernel.lower_witness
          (2 * (n + 1)) D (n + 1) P (p ∘ Subtype.val) T hTbound
          (fun {_ _} h he => hTdef h he) hcover hfull.ge
        have hbound : Kernel.radiusBound (2 * (n + 1)) D (n + 1) ≤ schedule (n + 1) := by
          change Kernel.radiusBound (2 * (n + 1)) D (n + 1) ≤
            schedule n + 1 + Kernel.radiusBound (2 * (n + 1)) D (n + 1)
          omega
        have hw : Witness P (n + 1) (schedule (n + 1)) :=
          ⟨U, hUcard.trans hbound, hUbeta⟩
        exact ⟨n + 1, by omega, le_rfl,
          hw.map Subtype.val Subtype.val_injective (fun {_ _} h => h)⟩

theorem finite_witness {V : Type u} [Finite V] (G : SimpleGraph V)
    (hG : ¬ G.Colorable 3) : ∃ k, 0 < k ∧ Witness G k (schedule k) := by
  obtain ⟨k, hk, _, hw⟩ := finite_witness_at (beta G) G rfl hG
  exact ⟨k, hk, hw⟩

/-- The same uniform finite witnesses exist in arbitrary non-three-colorable graphs. -/
theorem witness {V : Type u} (G : SimpleGraph V) (hG : ¬ G.Colorable 3) :
    ∃ k, 0 < k ∧ Witness G k (schedule k) :=
  global_witness schedule (fun H hH => finite_witness H hH) G hG

/-- A single divergent hereditary edge-deletion budget forces three-colorability. -/
theorem divergent_budget : ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
    ∀ {V : Type u} (G : SimpleGraph V),
      (∀ S : Finset V, beta (G.induce (S : Set V)) ≤ 2 * f S.card) →
        G.Colorable 3 := by
  obtain ⟨f, hf, hslow⟩ := exists_slow_function schedule
  refine ⟨f, hf, ?_⟩
  intro V G hbudget
  by_contra hG
  obtain ⟨k, hk, S, hS, hbeta⟩ := witness G hG
  exact (Nat.not_le_of_lt (hslow S.card k hk hS)) (hbeta.trans (hbudget S))

end E74
