import Submission.PathDefs
import Submission.CleanStages

namespace E571
open Finset SimpleGraph
open scoped Classical

namespace Cleaning

/-- With both outer vertices fixed, the middle segment determines the whole
path. Its endpoints are the two specified neighbors. -/
theorem middle_card {W : Type} {G : SimpleGraph W} {P : Family W} {k F : ℕ}
    (hP : Closed G P) (hb : Bounded P (k+1) F) (x y a b : W) :
    ((P (k+3)).filter (fun p => p 0 = x ∧ p (Fin.last (k+3)) = y ∧ p 1 = a ∧
      p ⟨k+2,by omega⟩ = b)).card ≤ F := by
  let mid (p : Vec W (k+3)) := seg p 1 (k+1) (by omega)
  refine (card_le_card_of_injOn mid (t := ends (P (k+1)) a b) ?_ ?_).trans (hb _ le_rfl ..)
  · intro p hp; obtain ⟨hp,_,_,ha,hb'⟩ := mem_filter.mp hp
    refine mem_ends.mpr ⟨hP.sub hp 1 (k+1) (by omega),?_,?_⟩
    · exact (congrArg p (Fin.ext (show 1 = ((1 : Fin (k+4)) : ℕ) by simp))).trans ha
    · exact (congrArg p (Fin.ext (show 1+(k+1) = k+2 by omega))).trans hb'
  · intro p hp q hq he; funext i
    obtain ⟨_,hx,hy,_⟩ := mem_filter.mp hp
    obtain ⟨_,hx',hy',_⟩ := mem_filter.mp hq
    by_cases hi : i = 0
    · subst i; exact hx.trans hx'.symm
    by_cases hj : i = Fin.last (k+3)
    · subst i; exact hy.trans hy'.symm
    have h₀ : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have h₁ : i.val ≠ k+3 := fun e => hj (Fin.ext e)
    exact eq_at_of_seg_eq (a := 1) (r := k+1) (h := by omega) he i (by omega) (by have := i.is_le; omega)

end Cleaning
open Cleaning

/-- From local rich-rectangle forcing to a positive fraction of long simple
paths with bounded pinned fibers, uniformly over almost-regular hosts. -/
theorem cleanPaths_of_richForces (S : Shape) (k K : ℕ) (hK : 1 ≤ K) (h : RichForces S k) :
    CleanPaths S k K := by
  let L := k+3
  let c := 2^L * (k*(L+1)*K^L)
  let A := c+1
  obtain ⟨F,D₀,st⟩ := stages S k h A L (by dsimp [L]; omega) k le_rfl
  let B := A*2^L + F*F + F
  refine ⟨B,max D₀ (2*L),?_⟩
  intro W inst G dec d hd hg hfree
  let D := K*d
  have hdL : 2*L ≤ d := (le_max_right ..).trans hd
  have hdD : d ≤ D := by simpa [D] using Nat.mul_le_mul_right d hK
  have hL : 0 < L := by dsimp [L]; omega
  obtain ⟨P,hP,hb,hct⟩ := st W G D (by omega) (((le_max_left ..).trans hd).trans hdD) (fun w => (hg w).2) hfree
  refine ⟨P L,?_,fun p hp => hP.path hp,?_,?_⟩
  · let N := Fintype.card W * d^L
    have lower : N ≤ 2^L * (paths G L).card := calc
      _ ≤ Fintype.card W * (2*(d-L))^L := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^L * (Fintype.card W * (d-L)^L) := by rw [mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (paths_lower G (fun w => (hg w).1) L)
    have budget : 2^L * (k*(L+1)*(Fintype.card W * D^L)) = c*N := by
      dsimp only [c,N,D]; rw [mul_pow]; ring
    have combined : (c+1)*N ≤ (A*2^L)*(P L).card + c*N := calc
      _ ≤ A*(2^L*(paths G L).card) := Nat.mul_le_mul_left A lower
      _ = 2^L*(A*(paths G L).card) := by ac_rfl
      _ ≤ 2^L*(A*(P L).card + k*(L+1)*(Fintype.card W * D^L)) := Nat.mul_le_mul_left _ hct
      _ = _ := by rw [Nat.mul_add,budget]; ac_rfl
    rw [Nat.add_mul,one_mul] at combined
    have cleaned : N ≤ (A*2^L)*(P L).card := by omega
    exact cleaned.trans (Nat.mul_le_mul_right _ (show A*2^L ≤ B by dsimp [B]; omega))
  · intro x y z i hi hj
    apply le_trans (pinned_card hP hb _ x y z i (by omega) (by omega) ?_) (show F*F ≤ B by dsimp [B]; omega)
    intro p hp; exact mem_filter.mp hp
  · intro x y a b
    exact (middle_card hP hb x y a b).trans (show F ≤ B by dsimp [B]; omega)

end E571
