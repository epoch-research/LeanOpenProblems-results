import Submission.E101.Additive.Sampler
import Submission.E101.Additive.SamplerGeneric

/-! # Six-factor physical handoff

Enumerate the zero-sum triples of the finite signal alphabet in any order;
`p` and `q` below are their first and second entries. The counting theorem
in fact works for any two lists. The six pairs of displacement columns are
exactly the outer three states followed by `A,B,C,D,D` from the circuit.
-/
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical Pointwise
namespace E101.Terminal.Sampler

private def parallelAxes {r : ℕ} {K : Type*} (x y : K) : Fin (r+r) → K := Fin.append (fun _ => x) (fun _ => y)

/-- The two nonzero choices in each of the six factors, in `Q(t)`. -/
def sixColumns {t : ℝ} {r : ℕ} (p q : Fin r → Coeff t) :
    (Fin 6 → Fin (r+r) → Coeff t) × (Fin 6 → Fin (r+r) → Coeff t) :=
  let z : Coeff t := ⟨t,Subfield.subset_closure (by simp)⟩
  (![Fin.append p (-p), parallelAxes (-1) 1, parallelAxes z (-z), parallelAxes z 0,
     parallelAxes 1 0, parallelAxes 1 0],
   ![Fin.append (p+q) (-(p+q)), parallelAxes (-z) 1, parallelAxes z (-1), parallelAxes 0 1,
     parallelAxes 0 1, parallelAxes 0 1])

/-- The whole sampling/extraction handoff at fixed ratio, on a *single*
crop, before any capped redraw. The reciprocal start-density `M` is fixed
before the polynomial exceptions or side length. `Frame.rows` reads all
four private vectors on every one of the extracted original cells. -/
theorem terminal_six {t : ℝ} (ht : t ≠ 0) (alg : IsIntegral ℚ t) {r k : ℕ} (hk : 0 < k)
    (p q : Fin r → Coeff t) :
    let u i j : ℝ := (sixColumns p q).1 i j
    let v i j : ℝ := (sixColumns p q).2 i j
    let d := (minpoly ℚ t).natDegree
    ∃ M : ℕ, 0 < M ∧ ∀ P : MvPolynomial (Fin (6+(r+r))) ℝ, P ≠ 0 → ∃ L₀ : ℕ, 0 < L₀ ∧
      ∀ L ≥ L₀, let B := powerBox t d L
        ∀ n ≥ cropSize k d L, ∀ T : Table Col t k n, TruePencils T →
          ∃ s b g, g ≠ 0 ∧ Nonempty (Frame s b g) ∧ B.card^2 ≤ boxCost k d*(patch T B s b g).card ∧
            Nonempty (Family B (patch T B s b g) u v P M) := by
  intro u v d
  have pos : 0 < boxCost k d := by unfold boxCost restrictionCost; positivity
  obtain ⟨M,hM,chooseSide⟩ := fixed_steps alg u v (fun i j => ((sixColumns p q).1 i j).property)
    (fun i j => ((sixColumns p q).2 i j).property) pos
  refine ⟨M,hM,fun P hp => ?_⟩
  obtain ⟨L₀,hL₀,occ⟩ := chooseSide P hp
  refine ⟨L₀,hL₀,?_⟩
  intro L hL B n hn T H
  obtain ⟨s,b,g,hg,F,mass⟩ := normal_box ht alg hk L (hL₀.trans_le hL) T H hn
  have bm : B.card^2 ≤ boxCost k d*(patch T B s b g).card := by rw [powerBox_card]; exact mass
  exact ⟨s,b,g,hg,F,bm,occ L hL _ (fun _ h => (mem_patch.mp h).1) bm⟩

/-- Pinning six steps still leaves quadratically many **distinct** designated
input pairs (not merely many copies of the same two inputs). -/
theorem Family.designated_pairs {r q M : ℕ} {B : Finset ℝ} (pos : 0 < B.card) {E u v P}
    (F : Family (r := r+1) (q := q) B E u v P M) (i j : Fin (r+1)) :
    let pair (s : Fin ((r+1)+(r+1)) → ℝ) := (s (i.castAdd (r+1)),s (Fin.natAdd (r+1) j))
    B.card^2 ≤ M*(F.starts.image pair).card := by
  intro pair
  let left (s : Fin ((r+1)+(r+1)) → ℝ) (a : Fin (r+1)) := s (a.castAdd (r+1))
  let right (s : Fin ((r+1)+(r+1)) → ℝ) (a : Fin (r+1)) := s (Fin.natAdd (r+1) a)
  have cap : F.starts.card ≤ ((F.starts.image pair) ×ˢ cube B r ×ˢ cube B r).card := by
    apply card_le_card_of_injOn (fun s => (pair s,i.removeNth (left s),j.removeNth (right s)))
    · intro s hs; have hb := mem_cube.mp (F.start_mem hs)
      exact mk_mem_product (mem_image_of_mem _ hs) (mk_mem_product (mem_cube.mpr fun _ => hb _) (mem_cube.mpr fun _ => hb _))
    · intro s _ t _ eqn
      obtain ⟨ep,el,er⟩ := (Prod.mk.inj eqn).imp_right Prod.mk.inj
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj ep
      funext k; apply Fin.addCases (motive := fun k => s k = t k) _ _ k
      · exact (Fin.forall_iff_succAbove i).mpr ⟨e₁,congrFun el⟩
      · exact (Fin.forall_iff_succAbove j).mpr ⟨e₂,congrFun er⟩
  simp only [card_product,card_cube] at cap
  apply Nat.le_of_mul_le_mul_right (c := B.card^r*B.card^r) _ (Nat.mul_pos (Nat.pow_pos pos) (Nat.pow_pos pos))
  calc _ = B.card^(r+1+(r+1)) := by ring
       _ ≤ M*((F.starts.image pair).card*(B.card^r*B.card^r)) := F.count.trans (Nat.mul_le_mul_left _ cap)
       _ = _ := by ring

end E101.Terminal.Sampler
