import Submission.FiniteCode17Cost
import Submission.FiniteCode17Window

/-!
# Combined finite-input interface

`RankedSites.certified_onEuclideanFinset` accepts the fields/lemmas of the ordinary
rich-center array: its actual unit coordinates, distinct roles, finite polynomial tests,
permutation return count and ordinary rank-distance bound. It returns all certificates
for one and the same `FiniteArray` without importing any chart or sorting machinery.
-/

open Finset Function MeasureTheory
open scoped Classical ENNReal

namespace Erdos104.Stationary

/-- Convert a finite list of specified slot edges to the path used in the return bound. -/
theorem nextPath_of_fin {x : Code} (n : ℕ) (s : Fin (n+1) → Slot)
    (h : ∀ i : Fin n, Next x (s i.castSucc) (s i.succ)) : NextPath x n (s 0) (s (Fin.last n)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨s (Fin.succ 0),h 0,ih (fun i => s i.succ) (fun i => h i.succ)⟩

theorem shortReturn_of_fin {x : Code} {n k : ℕ} (hn : n ∈ Icc 1 k) (s : Fin (n+1) → Slot)
    (h : ∀ i : Fin n, Next x (s i.castSucc) (s i.succ)) (hclose : s (Fin.last n) = s 0) :
    ShortReturn x k (s 0) := ⟨n,hn,hclose ▸ nextPath_of_fin n s h⟩

namespace FiniteArray

/-- Quantitative and geometric certificates are separate from the raw finite object. -/
structure Certified {m : ℕ} [NeZero m] (A : FiniteArray m) (P : Finset (Polynomial ℚ)) (C D : ℕ) : Prop where
  geometry : A.Geometry P
  distinct : ∀ u : A.occupied, Injective (fun i : Role => A.label (u,i))
  cycles : A.CycleBound C
  cost : A.totalCost ≤ D * m^2

variable {m C D : ℕ} [NeZero m] {A : FiniteArray m} {P : Finset (Polynomial ℚ)}

theorem Certified.shortReturn_le (h : A.Certified P C D) (k : ℕ) :
    (A.law : Measure Code) {x | ∃ i, ShortReturn x k (0,i)} ≤ (C*k : ℕ) / (m : ℝ≥0∞) := by
  refine (A.shortReturn_mass_le h.cycles k).trans_eq ?_
  rw [Nat.cast_mul,sq,ENNReal.mul_div_mul_right _ _ (by simp [NeZero.ne m]) (by simp)]

theorem Certified.jumpCost_le (h : A.Certified P C D) : Palm.Rank.jumpCost (A.law : Measure Code) ≤ D := by
  rw [A.jumpCost_law,ENNReal.div_le_iff (by simp [NeZero.ne m]) (by simp)]
  exact_mod_cast h.cost

end FiniteArray

namespace RankedSites

open FiniteArray

/-- One-call transfer from ordinary Euclidean rank arrays. In particular `hret` is exactly
`FiniteInput.Array.short_cycles`, `hc` its ordinary `cost` with `D=12`, and `ha` its `Avoids`.
`C=1` for this interface because `hret` counts at most `k*m` finite slots. -/
theorem certified_onEuclideanFinset {m D : ℕ} [NeZero m] (U : Finset (Torus.Square m))
    (q : ↥U → EuclideanSpace ℝ (Fin 2)) (p : ↥U × Role → EuclideanSpace ℝ (Fin 2))
    (e : Equiv.Perm (↥U × Role)) (he : ∀ s, p (e s) = p s) {P : Finset (Polynomial ℚ)}
    (hq : Injective q) (hd : ∀ u : U, Injective (fun i : Role => p (u,i)))
    (hu : ∀ s, dist (p s) (q s.1) = 1) (ha : ∀ (u : U) (i j : Role), i ≠ j → ∀ f ∈ P, f ≠ 0 →
      Polynomial.aeval (dist (p (u,i)) (p (u,j)) ^ 2) f ≠ 0)
    {dr : ∀ k : ℕ, DecidablePred (fun s : ↥U × Role => ∃ t ∈ Icc 1 k, (e^t) s = s)}
    (hret : ∀ k, (@Finset.filter _ (fun s : ↥U × Role => ∃ t ∈ Icc 1 k, (e^t) s = s) (dr k) univ).card ≤ k*m)
    (hc : ∑ s : ↥U × Role, (Nat.dist s.1.val.1.val (e s).1.val.1.val +
      Nat.dist s.1.val.2.val (e s).1.val.2.val) ≤ D*m^2) :
    (ofRank (onEuclideanFinset U q p e he)).Certified P 1 D := by
  let B := onEuclideanFinset U q p e he
  refine ⟨geometry_onEuclideanFinset U q p e he hq hu ha,?_,?_,?_⟩
  · intro u i j hij
    obtain ⟨v,rfl⟩ := B.siteEquiv.surjective u
    change (ofRank B).label (B.slotEquiv (v,i)) = (ofRank B).label (B.slotEquiv (v,j)) at hij
    rw [ofRank_label,ofRank_label] at hij
    exact hd v (coords_injective hij)
  · intro k
    rw [ofRank_shortSlots_card,one_mul]
    convert hret k using 1
    congr 1
    exact @Finset.filter_congr _ _ _ (fun _ => Classical.propDecidable _) (dr k) _ (fun _ _ => Iff.rfl)
  · change (∑ s : (ofRank B).FSlot, (((ofRank B).jump s).1.natAbs + ((ofRank B).jump s).2.natAbs)) ≤ _
    rw [ofRank_manhattan]; exact hc

end RankedSites
end Erdos104.Stationary
