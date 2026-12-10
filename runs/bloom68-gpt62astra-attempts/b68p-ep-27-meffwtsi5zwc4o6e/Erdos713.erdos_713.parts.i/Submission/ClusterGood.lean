import Submission.ClusterBasic

/-! Markov bounds for the exceptions in the choice of centres and in their rows. -/
namespace E713.Cluster
open Finset SimpleGraph Gate
open scoped Classical
noncomputable section
variable {n k : ℕ} (G : SimpleGraph (Fin n))

def good (k : ℕ) (τ β e D : ℝ) := univ.filter (fun b =>
  (1-e)*D ≤ ((nb G b).card : ℝ) ∧ (faults G k τ β b : ℝ) ≤ e/8*D^2)

def badYs (k : ℕ) (τ β : ℝ) (b x : Fin n) := (nb G b).filter fun y =>
  (((nb G x ∩ nb G y) ∩ near G τ b).card : ℝ) < (1-β)*r k

theorem sum_badYs (τ β : ℝ) (b : Fin n) :
    ∑ x ∈ nb G b, (badYs G k τ β b x).card = faults G k τ β b := by simp only [badYs,card_filter,faults]

/-- Use the nonnegative deficit from the *upper* degree cap. No lower degree is
required at an arbitrary vertex, and no vertices are deleted from the graph. -/
theorem many_good {τ β e : ℝ} (P : Prepared G k τ β) (hβ : 0 ≤ β) (he : 0 < e)
    (tiny : 8*β ≤ e^2) (hD : 0 < Quotient.d0 k n) :
    (1-2*e)*n ≤ ((good G k τ β e (Quotient.d0 k n)).card : ℝ) := by
  let D := Quotient.d0 k n
  let L := univ.filter (fun b : Fin n => ((nb G b).card : ℝ) < (1-e)*D)
  let F := univ.filter (fun b : Fin n => e/8*D^2 < (faults G k τ β b : ℝ))
  have hD' : 0 < D := hD
  have hl : (L.card : ℝ) ≤ e*n := by
    let w (b : Fin n) := (1+β)*D - ((nb G b).card : ℝ)
    have mass : ∑ b, w b = n*((1+β)*D) - (arcs G : ℝ) := by simp [w,sum_sub_distrib,arcs]
    have c := charge (w := w) (c := e*D) (subset_univ L) (fun b _ => sub_nonneg.mpr (P.degree b)) (by
      intro b hb; have h := (mem_filter.mp hb).2
      dsimp only [w]; nlinarith only [h,mul_nonneg hβ hD'.le])
    rw [mass] at c
    apply le_of_mul_le_mul_right (a := e*D) _ (mul_pos he hD')
    have many : (1-β)*n*D ≤ arcs G := P.many
    nlinarith only [c,many,mul_le_mul_of_nonneg_right (show 2*β ≤ e^2 by linarith) (mul_nonneg (Nat.cast_nonneg n) hD'.le)]
  have hf : (F.card : ℝ) ≤ e*n := by
    have c := charge (w := fun b => (faults G k τ β b : ℝ)) (c := e/8*D^2) (subset_univ F)
      (fun _ _ => Nat.cast_nonneg _) (fun _ hb => (mem_filter.mp hb).2.le)
    rw [← Nat.cast_sum] at c
    have budget : ((∑ b, faults G k τ β b : ℕ) : ℝ) ≤ β*n*D^2 := P.localMass
    apply le_of_mul_le_mul_right (a := e/8*D^2) _ (by positivity)
    nlinarith only [c,budget,mul_le_mul_of_nonneg_right tiny (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg D))]
  let A := good G k τ β e D
  have sub : univ \ A ⊆ L ∪ F := by
    intro b hb; have h := (mem_sdiff.mp hb).2
    by_cases hl : ((nb G b).card : ℝ) < (1-e)*D
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
    · apply mem_union_right; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      exact lt_of_not_ge (fun hf => h (mem_filter.mpr ⟨mem_univ _,le_of_not_gt hl,hf⟩))
  have cut : ((univ \ A).card : ℝ) ≤ L.card + (F.card : ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le ..)
  have partition : ((univ \ A).card : ℝ) + A.card = n := by
    exact_mod_cast (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  change _ ≤ (A.card : ℝ); linarith

/-- A row with more than `e D` failed partners is expensive at a good centre. -/
theorem heavy_rows {τ β e D : ℝ} {b : Fin n} (he : 0 < e) (hD : 0 < D)
    (hb : (faults G k τ β b : ℝ) ≤ e/8*D^2) :
    (((nb G b).filter (fun x => e*D < ((badYs G k τ β b x).card : ℝ))).card : ℝ) ≤ D/8 := by
  have c := charge (w := fun x => ((badYs G k τ β b x).card : ℝ)) (c := e*D)
    (filter_subset (fun x => e*D < ((badYs G k τ β b x).card : ℝ)) (nb G b))
    (fun _ _ => Nat.cast_nonneg _) (fun _ hx => (mem_filter.mp hx).2.le)
  rw [← Nat.cast_sum,sum_badYs] at c
  apply le_of_mul_le_mul_right (a := e*D) _ (mul_pos he hD); nlinarith only [c,hb]

end
end E713.Cluster
