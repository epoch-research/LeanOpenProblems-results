import Submission.FlagBridgeHits

/-! # From the stationary endpoint law to robust compatible paths

The failing pair chooses its own blocker. A *single* positive-weight trajectory
avoiding all three events supplies the required finite path, including injectivity
across the midpoint and the two endpoints.
-/
set_option warningAsError true

namespace FlagWalk.Complex
open Finset Function
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

private def hasPath (t : ℕ) (B : Finset V) (x z : C.F) : Prop :=
  ∃ w : Fin (t+1) → C.F, w 0 = x ∧ w (Fin.last t) = z ∧
    (∀ j : Fin t, Cross C (w j.castSucc) (w j.succ)) ∧ Injective (labels C w) ∧
    ∀ i : Fin (t+1), i ≠ 0 → i ≠ Fin.last t → ∀ b : Bool, labels C w (i,b) ∉ B

/-- At a good pair the empty blocker works for this implication; at a failing
pair choose a witness against the universal blocker quantifier. -/
private theorem blockers (t M : ℕ) : ∃ B : C.F → C.F → Finset V,
    (∀ x z, (B x z).card ≤ M) ∧ ∀ x z, C.hasPath t (B x z) x z → Compatible C t M x z := by
  have each (x z : C.F) : ∃ S : Finset V, S.card ≤ M ∧ (C.hasPath t S x z → Compatible C t M x z) := by
    by_cases ok : Compatible C t M x z
    · exact ⟨∅,by simp,fun _ => ok⟩
    change ¬ ∀ S : Finset V, S.card ≤ M → C.hasPath t S x z at ok
    obtain ⟨S,h⟩ := not_forall.mp ok
    obtain ⟨card,no⟩ := Classical.not_imp.mp h
    exact ⟨S,card,fun path => (no path).elim⟩
  choose B card test using each
  exact ⟨B,card,test⟩

private theorem interior_hit (l : ℕ) (B : C.F → C.F → Finset V) (w : C.Trace)
    (i : Fin (l+l+1)) (hi : i ≠ 0) (hj : i ≠ Fin.last (l+l)) (b : Bool)
    (hit : flagCoord (w i).val b ∈ B (w 0) (w (l+l))) : C.firstHits l B w ∨ C.lastHits l B w := by
  have pos : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have top : i.val ≠ l+l := fun h => hj (Fin.ext h)
  have hh := C.labelHit_of_coord_mem _ _ b hit
  by_cases first : i.val ≤ l
  · let j : Fin l := ⟨i.val-1,by omega⟩
    exact Or.inl ⟨j,by simpa only [show j.val+1 = i.val by dsimp [j]; omega] using hh⟩
  · let j : Fin l := ⟨l+l-i.val-1,by omega⟩
    exact Or.inr ⟨j,by simpa only [show l+l-(j.val+1) = i.val by dsimp [j]; omega] using hh⟩

/-- Quantitative probability-to-path bridge at an arbitrary half length `l` and
threshold `L`. No lower bound on an endpoint, transition or stationary weight is
assumed. The ambient vertex type need not be finite. -/
theorem incompatible_mass_le (l M : ℕ) (p L : ℝ) (hd : C.diffuse p) (hp : 0 ≤ p) (hL : 0 ≤ L) :
    (∑ x, ∑ z, if ¬ Compatible C (l+l) M x z then C.pi x * C.powK (l+l) x z else 0) ≤
    C.badMass l L + C.badMassRev l L +
      (2 * ((l : ℝ) + l + 1)^2 * p + 2 * (l : ℝ) * M * L * p) := by
  obtain ⟨B,card,test⟩ := C.blockers (l+l) M
  let rep (w : C.Trace) := ¬ Injective (labels C (fun i : Fin (l+l+1) => w i))
  let miss (w : C.Trace) := ¬ Compatible C (l+l) M (w 0) (w (l+l))
  have cover (w : C.Trace) (pos : ∀ j < l+l, 0 < C.K (w j) (w (j+1))) (h : miss w) :
      rep w ∨ C.firstHits l B w ∨ C.lastHits l B w := by
    by_cases inj : Injective (labels C (fun i : Fin (l+l+1) => w i))
    · right
      by_contra neither
      apply h
      apply test
      refine ⟨fun i => w i, rfl, rfl, fun i => C.cross _ _ (pos i i.isLt), inj, ?_⟩
      intro i hi hj b hb
      exact neither (C.interior_hit l B w i hi hj b hb)
    · exact Or.inl inj
  calc
    (∑ x, ∑ z, if ¬ Compatible C (l+l) M x z then C.pi x * C.powK (l+l) x z else 0) =
        C.pathProb (l+l) miss := by
      rw [show C.pathProb (l+l) miss = _ from C.pathProb_two (l+l) (fun x z => ¬ Compatible C (l+l) M x z)]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _
      by_cases h : Compatible C (l+l) M x z <;> simp [h]
    _ ≤ C.pathProb (l+l) (fun w => rep w ∨ C.firstHits l B w ∨ C.lastHits l B w) :=
      C.pathProb_mono_support (l+l) cover
    _ ≤ _ := C.pathProb_union_le (l+l) rep (fun w => C.firstHits l B w ∨ C.lastHits l B w)
    _ ≤ _ := add_le_add (C.pathProb_repeat_le (l+l) hd hp)
      (C.pathProb_union_le (l+l) (C.firstHits l B) (C.lastHits l B))
    _ ≤ _ := add_le_add le_rfl <| add_le_add (C.pathProb_firstHits_le l M hd hp hL B card)
      (C.pathProb_lastHits_le l M hd hp hL B card)
    _ = _ := by push_cast; ring

end FlagWalk.Complex
