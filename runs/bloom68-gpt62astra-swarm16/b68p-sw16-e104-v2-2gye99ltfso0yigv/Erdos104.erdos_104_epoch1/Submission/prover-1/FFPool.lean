import Submission.FFSlowPins
import Submission.SlowStarTally

/-! From a fixed palette of slow pins to a fixed density of slow actual stars.
The exceptional supports are encoded by one nonzero bivariate polynomial. -/

namespace Erdos104.FFPool
open TauCeti MvPolynomial SlowPins FFHeight SlowStarTally
variable {K : Type*} [Field K]

/-- The concrete bivariate polynomial representing a cline. -/
private noncomputable def eqn (f : Form K) : MvPolynomial (Fin 2) K :=
  C f.xy * X 0 * X 1 + C f.x * X 0 + C f.y * X 1 + C f.c

private theorem eval_eqn (f : Form K) (s r : K) : eval ![s,r] (eqn f) = f.eval s r := by
  simp [eqn,Form.eval]

private theorem degree_eqn (f : Form K) : (eqn f).totalDegree ≤ 2 := by
  have hc (a : K) (i : Fin 2) : (C a * X i : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
    simpa only [totalDegree_C,totalDegree_X,zero_add] using totalDegree_mul (C a) (X i)
  have hxy : (C f.xy * X 0 * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 2 := by
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := hc f.xy 0; omega)
  unfold eqn
  apply (totalDegree_add _ _).trans (max_le ?_ (by simp))
  apply (totalDegree_add _ _).trans (max_le ?_ (le_trans (hc _ _) (by decide)))
  exact (totalDegree_add _ _).trans (max_le hxy (le_trans (hc _ _) (by decide)))

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Algebra k K]

/-- Two split sites are neighbors certified by an actual common center. -/
def unitMates (a b : K × K) : Prop := ∃ z w : K,
  (a.1-z)*(a.2-w)=1 ∧ (b.1-z)*(b.2-w)=1

set_option maxRecDepth 4000 in
/-- One height threshold and one polynomial cover *all* choices of 2304 neighbors
from the fixed palette. The three pins determining a cline need not be chosen in advance. -/
theorem pool_cover (hK : IsFunctionField k K) {L : ℕ} (a : Fin L → K × K)
    (hx : Function.Injective (Prod.fst ∘ a)) (hy : Function.Injective (Prod.snd ∘ a)) :
    ∃ H : ℕ, ∃ p : MvPolynomial (Fin 2) K, p ≠ 0 ∧ p.totalDegree ≤ 2*L^3 ∧
      ∀ b : K × K, height k b.2 ≤ height k b.1 →
        (∃ f : Fin 2304 ↪ Fin L, ∀ i, unitMates (a (f i)) b) →
        height k b.1 ≤ H ∨ eval ![b.1,b.2] p = 0 := by
  classical
  choose B hB using fun (f : Fin 2304 ↪ Fin L) => ff_unit_bars_height_or_cline hK (a ∘ f) (hx.comp f.injective)
  let H := Finset.univ.sup B
  let S := (Finset.univ : Finset (Fin L × Fin L × Fin L)).filter
    (fun v => v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2)
  let f := fun v : Fin L × Fin L × Fin L => eqn (cline (a v.1) (a v.2.1) (a v.2.2))
  let p := ∏ v ∈ S, f v
  have hn (v) (hv : v ∈ S) : f v ≠ 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp hv).2
    have he := cline_nonzero _ _ _ (hx.ne h₁) (hx.ne h₂) (hy.ne h₂.symm) (hy.ne h₃)
    intro hz
    apply he
    rw [← eval_eqn]
    change eval _ (f v) = 0
    rw [hz,map_zero]
  refine ⟨H,p,Finset.prod_ne_zero_iff.mpr hn,?_,?_⟩
  · calc p.totalDegree ≤ ∑ v ∈ S, (f v).totalDegree := totalDegree_finsetProd ..
         _ ≤ ∑ _ ∈ S, 2 := Finset.sum_le_sum (fun v _ => degree_eqn _)
         _ ≤ 2 * L^3 := by
           have hs : S.card ≤ L^3 := by simpa [pow_succ,mul_assoc] using S.card_le_univ
           simpa [mul_comm 2] using Nat.mul_le_mul_right 2 hs
  intro b hb hf
  obtain ⟨g,hg⟩ := hf
  rcases hB g b.1 b.2 hb hg with h|⟨i,j,l,hij,hil,hjl,he⟩
  · left
    exact le_trans h (Finset.le_sup (f := B) (Finset.mem_univ g))
  right
  change eval _ (∏ v ∈ S, f v) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (i := (g i,g j,g l))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.injective.ne hij, g.injective.ne hil, g.injective.ne hjl⟩
  · exact (eval_eqn _ _ _).trans he

end Erdos104.FFPool
