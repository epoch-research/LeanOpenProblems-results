import Submission.HeavyPinned
import Submission.HeavyModel
import Submission.CleanFromHeavy

/-! # Bounding the family of clean short paths with heavy endpoint pairs -/

namespace Erdos571.Bounding

open Finset SimpleGraph CleanAbund
open scoped Classical

/-- A clean short path whose endpoints have abundant alternatives is charged to its second
vertex, its first and last endpoints, and the remaining segment. -/
theorem pin_bound {V : Type} [Fintype V] (G : SimpleGraph V) {j B : ℕ}
    (hj : 2 ≤ j) (S : Finset (Fin (j+1) → V))
    (hwalk : ∀ p ∈ S, PathCount.IsWalk G p) (hb : bounded S (j-1) B)
    (C : ℕ) (w : V) :
    ((exceptional S C).filter fun p => p ⟨1,by omega⟩ = w).card ≤
    B * E571.pairCount (fun x y => C < (fiber S x y).card)
      (G.neighborFinset w) (PathCount.reach G w (j-1)) := by
  classical
  let first : Fin (j+1) := ⟨1,by omega⟩
  let A := (exceptional S C).filter (fun p => p first = w)
  let Z := PathCount.reach G w (j-1)
  let X := G.neighborFinset w
  let src (p : Fin (j+1)→V) := p 0
  let dst (p : Fin (j+1)→V) := p (Fin.last j)
  let tail : (Fin (j+1)→V) → (Fin ((j-1)+1)→V) := fun p => CleanAbund.slice p 1 (j-1) (by omega)
  have tlast (p : Fin (j+1)→V) : tail p (Fin.last (j-1)) = dst p := by
    apply congrArg p
    ext
    change 1 + (j-1) = j
    omega
  have propA {p} (h : p ∈ A) : p ∈ S ∧ C < (fiber S (src p) (dst p)).card ∧ p first = w := by
    have HH := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp HH.1).1, (Finset.mem_filter.mp HH.1).2, HH.2⟩
  have hdst : Set.MapsTo dst (A : Set _) ↑Z := by
    intro p hp
    obtain ⟨hs, -, h1⟩ := propA hp
    exact PathCount.mem_reach.mpr ⟨tail p, (hwalk p hs).slice 1 (j-1) (by omega), h1, tlast p⟩
  let Cx (y : V) := X.filter (fun x => C < (fiber S x y).card)
  let Ay (y : V) := A.filter (fun p => dst p = y)
  have hsrc (y : V) : Set.MapsTo src (Ay y : Set _) ↑(Cx y) := by
    intro p hp
    obtain ⟨hA, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hs, hc, h1⟩ := propA hA
    refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset w _).mpr ?_, hd ▸ hc⟩
    rw [← h1]
    exact (hwalk p hs ⟨0,by omega⟩).symm
  have hcnt (x y : V) : ((Ay y).filter (fun p => src p = x)).card ≤ B := by
    apply le_trans _ (hb 1 (j-1) (by omega) (by rfl) w y)
    apply Finset.card_le_card_of_injOn tail
    · intro p hp
      obtain ⟨hay,_⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha,hy⟩ := Finset.mem_filter.mp hay
      obtain ⟨hs,_,h1⟩ := propA ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,hs,rfl⟩, h1, (tlast p).trans hy⟩
    · intro p hp q hq htail
      have hx := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      funext i
      by_cases h : i.val = 0
      · have hi : i = 0 := Fin.ext h
        exact hi ▸ hx
      · let t : Fin ((j-1)+1) := ⟨i.val-1,by omega⟩
        have eq := congrFun htail t
        change p ⟨1 + (i.val-1),_⟩ = q ⟨1 + (i.val-1),_⟩ at eq
        simpa only [show 1 + (i.val-1) = i.val by omega] using eq
  have HH : A.card ≤ B * ∑ y ∈ Z, (Cx y).card := by
    rw [Finset.card_eq_sum_card_fiberwise hdst, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    change (Ay y).card ≤ B * (Cx y).card
    rw [Finset.card_eq_sum_card_fiberwise (hsrc y)]
    simpa only [Nat.nsmul_eq_mul, Nat.mul_comm B] using Finset.sum_le_card_nsmul (Cx y) _ B (fun x _ => hcnt x y)
  convert! HH using 1
  unfold E571.pairCount Cx Z X
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  congr 1
  ext x
  simp

end Erdos571.Bounding

namespace Erdos571.Bounding

open Finset SimpleGraph CleanAbund
open scoped Classical

set_option maxHeartbeats 2000000 in
/-- In hosts excluding the anchored subdivision, the short heavy endpoint fibers account
for an arbitrarily small proportion of the `j`-paths. -/
theorem few_paths {R U I : Type} [Fintype R] [Fintype U] [Fintype I]
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool)
    (hc : ∀ ⦃v w⦄, T.Adj v w → c v ≠ c w) (hI : Nonempty I) (m K : ℕ) (hK : 1 ≤ K) :
    FewExceptional (m+1) K (rootedPower (Anchor.graph T c m) I) := by
  classical
  intro j hj hjk B r
  let t := Fintype.card (PowV R U I) + 1
  let b := Fintype.card (PowV R U I) + 2 + Fintype.card I * Fintype.card T.edgeSet * (m+1)
  let C := K^j * r * B
  let cut := (j+1) * pinnedBudget C t (m+1) b * (B*B)
  refine ⟨cut,4*C*t + 1,?_⟩
  intro V _ _ G decG
  have hdec : decG = (fun x y => Classical.propDecidable (G.Adj x y)) := Subsingleton.elim _ _
  subst decG
  intro _ hfree d hd hdeg S hS hb
  let _ : DecidableRel G.Adj := fun x y => Classical.propDecidable (G.Adj x y)
  let D := K*d
  let rel (x y : V) := cut < (fiber S x y).card
  let X (w : V) := G.neighborFinset w
  let Z (w : V) := PathCount.reach G w (j-1)
  let Q (w : V) := E571.pairCount rel (X w) (Z w)
  have hpos : 0 < D := mul_pos (by omega) (by omega)
  have hs : 4*C*t ≤ D := by
    exact (Nat.le_of_succ_le hd).trans (Nat.le_mul_of_pos_left d (by omega))
  have hmax (v : V) : G.degree v ≤ D := (hdeg v).2
  have hsub : ProperSegBound S B := by
    intro a s h hs hj x y
    exact hb a s h (by omega) x y
  have hbase (x y : V) (hxy : rel x y) : RichPath G j x y (pinnedBudget C t (m+1) b) :=
    rich_of_endFiber_large (fun p hp => hS p hp) hsub x y hxy
  have hq (w : V) : C * Q w < D^j := by
    by_contra! h
    have hpin : D^j ≤ C * E571.pairCount rel (G.neighborFinset w) (PathCount.reach G w (j-1)) := by
      exact h
    obtain ⟨L,hL,hLa,v,M,hvw,hvL,hM,hwM,hvM,hLM,hMa,hrich⟩ :=
      anchored_fat_of_pinned G w rel j (m+1) t C D b hj hjk (Nat.succ_pos _) hpos hs
        hmax hpin (fun x _ y _ => hbase x y)
    have hL' : Fintype.card (PowV R U I) ≤ L.card := by rw [hL]; exact Nat.le_succ _
    have hM' : Fintype.card (PowV R U I) ≤ M.card := by rw [hM]; exact Nat.le_succ _
    obtain ⟨W⟩ := Anchor.model_of_rich T c hc m G w v L M hvw hvL hwM hLM hLa hMa hL' hM' (le_refl b) hrich
    exact hfree (W.contained hI)
  let P := exceptional S cut
  let g (p : Fin (j+1) → V) := p ⟨1,by omega⟩
  have hPw (w : V) : r * (P.filter fun p => g p = w).card ≤ d^j := by
    have hz := pin_bound G hj S (fun p hp => (hS p hp).1) hb cut w
    have hc' : (P.filter fun p => g p = w).card ≤ B * Q w := hz
    apply Nat.le_of_mul_le_mul_left (c := K^j) _ (pow_pos (by omega) _)
    calc K^j * (r * (P.filter fun p => g p = w).card) ≤ K^j * (r * (B * Q w)) := by gcongr
         _ = C * Q w := by dsimp [C]; ac_rfl
         _ ≤ _ := by simpa only [D, Nat.mul_pow] using (hq w).le
  change r * P.card ≤ Fintype.card V * d^j
  rw [Finset.card_eq_sum_card_fiberwise (f:=g) (t:=Finset.univ) (fun p _ => Finset.mem_univ (g p)), Finset.mul_sum]
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset V) _ (d^j) (fun w _ => hPw w)

end Erdos571.Bounding
