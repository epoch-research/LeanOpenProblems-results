import Submission.Extremal.F571Result
import Submission.Extremal.F571Witness

/-! # A genuine extraction: with a single nonroot, distinct pages are disjoint off the roots -/
namespace Family571
open BC SimpleGraph Asymptotics Filter
noncomputable section
open Classical

/-- This is special to `a = 1`: the value of the one nonroot determines a
whole page once the roots have been fixed. -/
theorem Pages.oneNonroot_power {r t : ℕ} {T : SimpleGraph (Vertex r 1)} {V : Type} {G : SimpleGraph V}
    (P : Pages T t G) (ht : 0 < t) : power T t ⊑ G := by
  let z (i : Fin t) := P.page i (.inr 0)
  have hinj : Function.Injective z := by
    intro i j hh
    apply P.inj; ext x
    cases x with
    | inl k => rw [P.agree,P.agree]
    | inr k => simpa only [Subsingleton.elim k 0] using hh
  have hroot : Function.Injective P.root := by
    intro k l h
    let i : Fin t := ⟨0,ht⟩
    exact Sum.inl.inj ((P.page i).injective ((P.agree i k).trans (h.trans (P.agree i l).symm)))
  have hdiff (k : Fin r) (i : Fin t) : P.root k ≠ z i := by
    rw [← P.agree i k]; exact fun h ↦ Sum.inl_ne_inr ((P.page i).injective h)
  let split := (finProdFinEquiv : Fin t × Fin 1 ≃ Fin (t*1)).symm
  let g : Vertex r (t*1) → V := Sum.elim P.root (fun j ↦ z (split j).1)
  have hg : Function.Injective g := by
    rintro (k|x) (l|y) h
    · exact congrArg Sum.inl (hroot h)
    · exact (hdiff k _ h).elim
    · exact (hdiff l _ h.symm).elim
    · exact congrArg Sum.inr (split.injective (Prod.ext (hinj h) (Subsingleton.elim ..)))
  have hs (i : Fin t) (x : Vertex r 1) : g (slot i x) = P.page i x := by
    cases x with
    | inl k => exact (P.agree i k).symm
    | inr k =>
      change z (split (finProdFinEquiv (i,k))).1 = P.page i (.inr k)
      rw [show split (finProdFinEquiv (i,k)) = (i,k) from finProdFinEquiv.symm_apply_apply _]
      exact congrArg (fun l : Fin 1 ↦ P.page i (.inr l)) (Subsingleton.elim ..)
  refine ⟨⟨⟨g,?_⟩,hg⟩⟩
  rintro _ _ ⟨i,x,y,hxy,rfl,rfl⟩
  rw [hs,hs]; exact (P.page i).toHom.map_adj hxy

/-- The finite-family extremal number really equals a single-graph one for
one-nonroot templates, at every order, not just asymptotically. -/
theorem oneNonroot_extremal_eq {r t : ℕ} (T : SimpleGraph (Vertex r 1)) (ht : 0 < t) (n : ℕ) :
    extremalNumberForFamily n (powerFamily T t) = extremalNumber n (power T t) := by
  rw [extremal_eq_of_common_member (powerLabel_mem (T := T) (by decide) ht) ?_ n,
    ← extremalNumber_congr_right (powerLabelIso T t)]
  intro H hH
  obtain ⟨P,_⟩ := mem_powerFamily.mp hH
  exact IsContained.trans ⟨(powerLabelIso T t).symm.toCopy⟩ (P.oneNonroot_power ht)

/-- An application where the criterion really does select a single graph:
for `b ≥ 1` the one-nonroot templates realize the subseries `2 - 1/b`.
There is no analogous general disjointness argument for `a > 1`. -/
theorem reciprocal_single_graph (b : ℕ) (hb : 0 < b) :
    ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^(2-1/(b:ℝ))) := by
  obtain ⟨r,T,tree,he,hbal⟩ := Caterpillar.exists_balanced_tree (by decide : 0 < 1) hb
  obtain ⟨L,hL⟩ := balanced_tree_family_theta (by decide) hb T tree he hbal
  let t := L+1
  have ht : 0 < t := by dsimp [t]; omega
  refine ⟨_,(powerLabel T t).2,(mem_bipFamily.mp (powerLabel_mem_bip (by decide) ht tree.isBipartite)).2,?_⟩
  have h := (hL t (by dsimp [t]; omega)).1
  simpa only [oneNonroot_extremal_eq T ht,extremalNumber_congr_right (powerLabelIso T t),Nat.cast_one] using h

end
end Family571
