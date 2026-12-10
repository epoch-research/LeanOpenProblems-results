import Submission.Proof.MixedMinor
import Submission.Proof.MixedMinorUltra

/-! # Transfer of a fixed good minor along the ultrafilter

In particular, plane polynomials over the limit field can be lifted *without
increasing their degree*. Finiteness is used to test all rows simultaneously.
-/
namespace MixedMinor.Ultra
noncomputable section
open Filter MvPolynomial
variable {F : ℕ → Type*} [∀ n, Field (F n)] {I : Type*}

def limPt (X : ∀ n, Pt (F n)) : Pt (Limit F) := (val F (fun n ↦ (X n).1),val F (fun n ↦ (X n).2))

theorem lim_dist (X Y : ∀ n, Pt (F n)) :
    distSq (limPt X) (limPt Y) = val F (fun n ↦ distSq (X n) (Y n)) := by
  unfold distSq limPt; rw [← map_sub,← map_sub,← map_mul]; rfl

theorem lim_rect (T : ∀ n, I → Fin 4 → F n) (r : I) (c : Fin 4) (i : I) (j : Fin 4) :
    rectangle (fun i j ↦ val F (fun n ↦ T n i j)) r c i j = val F (fun n ↦ rectangle (T n) r c i j) := by
  simp only [rectangle,← map_mul,← val_div]; rfl

private theorem map_at {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) (p : Plane R) :
    f (eval ![x,y] p) = eval ![f x,f y] (map f p) := by
  rw [map_eval, show f ∘ ![x,y] = ![f x,f y] by funext j; fin_cases j <;> rfl]

private theorem lift_poly (p : Plane (Limit F)) : ∃ q : Plane (Seq F), map (val F) q = p ∧ q.totalDegree ≤ p.totalDegree := by
  classical
  choose pick hp using surj F
  let q : Plane (Seq F) := ∑ m ∈ p.support, monomial m (pick (coeff m p))
  refine ⟨q,?_,totalDegree_finsetSum_le fun m hm ↦ (totalDegree_monomial_le m _).trans (le_totalDegree hm)⟩
  simpa only [q,map_sum,map_monomial,hp] using p.as_sum.symm

/-- The row-rank condition transfers over the *entire* limit field. -/
theorem lim_rank [Finite I] (P : ∀ n, I → Pt (F n)) (h : ∀ n, RowRank (P n)) : RowRank (fun i ↦ limPt (fun n ↦ P n i)) := by
  intro p hd hz
  obtain ⟨q,hq,hdq⟩ := lift_poly p
  let π := Pi.evalRingHom F
  let E (i : I) : Seq F := eval ![fun n ↦ (P n i).1,fun n ↦ (P n i).2] q
  have HE (i : I) : ∀ᶠ n in U, E i n = 0 := (eq_zero F _).mp (by
    change val F (eval _ q) = 0; rw [map_at, hq]; exact hz i)
  have HG : ∀ᶠ n in U, map (π n) q = 0 := by
    filter_upwards [eventually_all.mpr HE] with n hn
    apply h n _ ((show (map (π n) q).totalDegree ≤ q.totalDegree from Finset.sup_mono (support_map_subset ..)).trans (hdq.trans hd))
    intro i; exact (map_at (π n) (fun n ↦ (P n i).1) (fun n ↦ (P n i).2) q).symm.trans (hn i)
  rw [← hq]; ext m; rw [coeff_map,coeff_zero,eq_zero]
  filter_upwards [HG] with n hn
  simpa only [coeff_map,coeff_zero,π,Pi.evalRingHom_apply] using congrArg (coeff m) hn

theorem lim_good [Finite I] (P : ∀ n, I → Pt (F n)) (A : ∀ n, Fin 4 → Pt (F n)) (T : ∀ n, I → Fin 4 → F n)
    (H : ∀ n, Good (P n) (A n) (T n)) :
    Good (fun i ↦ limPt (fun n ↦ P n i)) (fun j ↦ limPt (fun n ↦ A n j)) (fun i j ↦ val F (fun n ↦ T n i j)) where
  nonzero i j := val_ne_zero F fun n ↦ (H n).nonzero i j
  trace i j := by
    rw [lim_dist,← val_inv,← map_ofNat (val F) 2,← map_sub,← map_sub,eq_iff]
    exact Eventually.of_forall fun n ↦ (H n).trace i j
  noniso i j h := by rw [lim_dist]; exact val_ne_zero F fun n ↦ (H n).noniso i j h
  rank := lim_rank P (fun n ↦ (H n).rank)
  three := by
    intro i x y t he
    obtain ⟨x,rfl⟩ := surj F x; obtain ⟨y,rfl⟩ := surj F y; obtain ⟨t,rfl⟩ := surj F t
    have hs (j : Fin 3) : ∀ᶠ n in U, ((P n i).1-(A n j.castSucc).1)*y n + ((P n i).2-(A n j.castSucc).2)*x n +
        gamma (T n i j.castSucc)*t n = 0 := by
      have hh := he j
      simp only [limPt,gamma,← val_inv,← map_sub,← map_mul,← map_add,eq_zero] at hh
      exact hh
    have hz := (eventually_all.mpr hs).mono fun n hn ↦ (H n).three i _ _ _ hn
    exact ⟨(eq_zero ..).mpr (hz.mono fun _ hh ↦ hh.1), (eq_zero ..).mpr (hz.mono fun _ hh ↦ hh.2.1),
      (eq_zero ..).mpr (hz.mono fun _ hh ↦ hh.2.2)⟩

end
end MixedMinor.Ultra
