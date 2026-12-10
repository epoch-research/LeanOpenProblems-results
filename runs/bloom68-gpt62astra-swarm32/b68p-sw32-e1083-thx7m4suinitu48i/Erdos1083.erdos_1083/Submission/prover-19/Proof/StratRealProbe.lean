import Submission.Proof.StratRealProbeTemplate
import Submission.Proof.StratGermUniform
import Submission.Proof.DependGrid

/-! .                                                                   

                                                                                      
                                                                                     
                                                    
-/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Erdos1083.Strat

/-- .                                                                                  
                                                                                    
                                                                -/
private theorem fixed_real_probe_relation (n j k D : ℕ) (col : Fin k → Fin n) :
    ∃ D', ∀ (f : Fin k → MvPolynomial (Fin n) ℝ) (g : Fin j → MvPolynomial (Fin n) ℝ),
      (∀ r, (f r).totalDegree ≤ D) → (∀ i, (g i).totalDegree ≤ D) → n < j + k →
      ∃ p : MvPolynomial (Fin j) ℝ, p ≠ 0 ∧ p.totalDegree ≤ D' ∧
        ∀ x, (⟨k, f, col⟩ : Block (Fin n) ℝ).ValidAt (eval x) →
          eval (fun i => eval x (g i)) p = 0 := by
  by_cases hn : n < j + k
  · let a := Block.cutModel (Fin n) k j D col
    let G (i : Fin j) := modelEqn (Fin n) (k + j) D (Fin.natAdd k i)
    obtain ⟨D', hD'⟩ := template_real_probe_relation a G
      (by simpa only [Fintype.card_fin, a, Block.cutModel] using hn)
    refine ⟨D', fun f g hf hg _ => ?_⟩
    let F := Fin.append f g
    have hF (i : Fin (k + j)) : (F i).totalDegree ≤ D :=
      Fin.addCases (fun r => by simpa only [F, Fin.append_left] using hf r)
        (fun t => by simpa only [F, Fin.append_right] using hg t) i
    let u (z : Fin (k + j) × Mon (Fin n) D) := coeff (expo (Fin n) D z.2) (F z.1)
    have he (r : Fin k) : MvPolynomial.map (specPol u) (a.eqn r) = f r :=
      (spec_modelEqn F hF (Fin.castAdd j r)).trans (Fin.append_left ..)
    have ha : a.mapCoeff (specPol u) = (⟨k, f, col⟩ : Block (Fin n) ℝ) :=
      congrArg (fun e : Fin k → MvPolynomial (Fin n) ℝ => (⟨k, e, col⟩ : Block (Fin n) ℝ)) (funext he)
    have hG (i : Fin j) : MvPolynomial.map (specPol u) (G i) = g i :=
      (spec_modelEqn F hF (Fin.natAdd k i)).trans (Fin.append_right ..)
    simpa only [ha, hG] using hD' u
  · exact ⟨0, fun _ _ _ _ h => (hn h).elim⟩

/-- .                                                                             
                                                               -/
def realProbeBound (n j D : ℕ) : ℕ :=
  univ.sup fun k : Fin (n + 1) => univ.sup fun col : Fin k.val → Fin n =>
    (fixed_real_probe_relation n j k.val D col).choose

/-- .                                                                         
                                                                -/
theorem realProbeBound_spec {n j D : ℕ} (b : Block (Fin n) ℝ)
    (g : Fin j → MvPolynomial (Fin n) ℝ) (hb : ∀ r, (b.eqn r).totalDegree ≤ D)
    (hg : ∀ i, (g i).totalDegree ≤ D) (hn : n < j + b.k) :
    ∃ p : MvPolynomial (Fin j) ℝ, p ≠ 0 ∧ p.totalDegree ≤ realProbeBound n j D ∧
      ∀ x, b.ValidAt (eval x) → eval (fun i => eval x (g i)) p = 0 := by
  by_cases hk : b.k ≤ n
  · have hle : (fixed_real_probe_relation n j b.k D b.col).choose ≤ realProbeBound n j D :=
      le_sup_of_le (mem_univ (⟨b.k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)))
        (le_sup (f := fun col : Fin b.k → Fin n => (fixed_real_probe_relation n j b.k D col).choose)
          (mem_univ b.col))
    obtain ⟨p, hp, hd, hz⟩ := (fixed_real_probe_relation n j b.k D b.col).choose_spec b.eqn g hb hg hn
    exact ⟨p, hp, hd.trans hle, hz⟩
  · --                                                                  
    refine ⟨1, one_ne_zero, by simp, fun x hx => ?_⟩
    exact (hk (by simpa only [Fintype.card_fin] using hx.size_le)).elim

/-- .                                                                                  -/
theorem uniform_real_probe_relation (n j D : ℕ) :
    ∃ D' : ℕ, ∀ (b : Block (Fin n) ℝ) (g : Fin j → MvPolynomial (Fin n) ℝ),
      (∀ r, (b.eqn r).totalDegree ≤ D) → (∀ i, (g i).totalDegree ≤ D) → n < j + b.k →
      ∃ p : MvPolynomial (Fin j) ℝ, p ≠ 0 ∧ p.totalDegree ≤ D' ∧
        ∀ x, b.ValidAt (eval x) → eval (fun i => eval x (g i)) p = 0 :=
  ⟨realProbeBound n j D, realProbeBound_spec⟩

/-- .                                                                               
                                                                                     
                                                                            -/
theorem projectionRelations_of_probe_lifts {ι : Type*} {n h D : ℕ} (b : Block (Fin n) ℝ)
    (g : ι → MvPolynomial (Fin n) ℝ) (hb : ∀ r, (b.eqn r).totalDegree ≤ D)
    (hg : ∀ i, (g i).totalDegree ≤ D) (hh : n - b.k ≤ h) (E : Finset (ι → ℝ))
    (hE : ∀ y ∈ E, ∃ x, b.ValidAt (eval x) ∧ y = fun i => eval x (g i)) :
    DependGrid.ProjectionRelations E (h + 1) (realProbeBound n (h + 1) D) := by
  intro e
  have hn : n < (h + 1) + b.k := by omega
  obtain ⟨p, hp, hd, hz⟩ := realProbeBound_spec b (fun i => g (e i)) hb (fun i => hg (e i)) hn
  refine ⟨p, hp, hd, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hE y hy
  exact hz x hx

/-- .                                                               -/
theorem projectionRelations_probe_image {ι : Type*} [DecidableEq (ι → ℝ)] {n h D : ℕ}
    (b : Block (Fin n) ℝ)
    (g : ι → MvPolynomial (Fin n) ℝ) (hb : ∀ r, (b.eqn r).totalDegree ≤ D)
    (hg : ∀ i, (g i).totalDegree ≤ D) (hh : n - b.k ≤ h) (A : Finset (Fin n → ℝ))
    (hA : ∀ x ∈ A, b.ValidAt (eval x)) :
    DependGrid.ProjectionRelations (A.image (fun x i => eval x (g i))) (h + 1)
      (realProbeBound n (h + 1) D) := by
  apply projectionRelations_of_probe_lifts b g hb hg hh
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact ⟨x, hA x hx, rfl⟩

/-- .                                                                          
                                       -/
theorem uniform_real_projection_relations (n h D : ℕ) :
    ∃ D' : ℕ, ∀ (m : ℕ) (b : Block (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ r, (b.eqn r).totalDegree ≤ D) → (∀ i, (g i).totalDegree ≤ D) → n - b.k ≤ h →
      ∀ A : Finset (Fin n → ℝ), (∀ x ∈ A, b.ValidAt (eval x)) →
        DependGrid.ProjectionRelations (A.image (fun x i => eval x (g i))) (h + 1) D' :=
  ⟨realProbeBound n (h + 1) D, fun _ => projectionRelations_probe_image⟩

end Erdos1083.Strat
end
