import Submission.Erdos713.GoodRetention
import Submission.Erdos713.GuardRowLoss
import Submission.Erdos713.PPathPeel

/-! # From the local marginals to a clean kernel of decorated paths -/

namespace E713.PPath

open Finset Fintype
open scoped Classical BigOperators

/-- Error in one fresh gate after at most `k` earlier gates. -/
def stepErr (k B J : ℕ) (emit touch out : ℝ) : ℝ :=
  4 * (1+4*(k:ℝ)) * emit + ((k:ℝ)*B)*touch + ((k:ℝ)*B)*(J*out)

def finishErr (k B J : ℕ) (s : ℝ) : ℝ := s * (4*(k:ℝ) + 1 + ((k:ℝ)*B)*J)

/-- Density of the good-path kernel derived from port-to-cell and light-port-to-mark
marginals, an averaged start-role-light budget, and the total density before cleaning. -/
theorem clean_density {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]
    (k : ℕ) (P : V → V → (V × V × V) → ℝ) (S : V → V → ℝ)
    (marks : V → V → Finset W) (near : W → Finset V) (B J : ℕ)
    (emit touch out s I p : ℝ)
    (hemit : 0 ≤ emit) (htouch : 0 ≤ touch) (hout : 0 ≤ out) (hs : 0 ≤ s)
    (hP : ∀ a b u, 0 ≤ P a b u) (hPr : ∀ a, ∑ g : Peel.Gate V, P a g.1 g.2 ≤ 1)
    (hS : ∀ a b, 0 ≤ S a b) (hSr : ∀ a, ∑ b, S a b ≤ 1) (hSm : ∀ a b, S a b ≤ s)
    (hwidth : ∀ g : Peel.Gate V, (mr marks g).card ≤ B) (hnear : ∀ w, (near w).card ≤ J)
    (hshape : ∀ a (g : Peel.Gate V), 0 < P a g.1 g.2 → Function.Injective (node g) ∧
      ∀ w ∈ mr marks g, g.1 ∉ near w)
    (hcell : ∀ a c z, oneLoss (fun g : Peel.Gate V ↦ P a g.1 g.2) (fun g ↦ node g c = z) ≤ emit)
    (hmark : ∀ a w, a ∉ near w → oneLoss (fun g : Peel.Gate V ↦ P a g.1 g.2)
      (fun g ↦ w ∈ mr marks g) ≤ touch)
    (hvalue : ∀ a z, oneLoss (fun g : Peel.Gate V ↦ P a g.1 g.2) (fun g ↦ g.1 = z) ≤ out)
    (hinit : (𝔼 a, ∑ b : V, ∑ r : Trace k V, if initBlocked marks near a r then
      Peel.wt₀ P a r * S (last a r) b else 0) ≤ I)
    (hd : p ≤ 𝔼 a, 𝔼 b : V, (Fintype.card V : ℝ)* ∑ r : Trace k V, Peel.wt₀ P a r*S (last a r) b) :
    p - k*stepErr k B J emit touch out - finishErr k B J s - I ≤
      𝔼 a, 𝔼 b : V, (Fintype.card V : ℝ)* ∑ r : Trace k V,
        if Good marks near a b r then Peel.wt₀ P a r*S (last a r) b else 0 := by
  classical
  refine retention_mean (μ:=fun a (r : Trace k V) ↦ Peel.wt₀ P a r) (marks:=marks) (near:=near) S
    (Peel.wt₀_nonneg hP) hS hSr ?_ ?_ hinit hd
  · intro a
    rw [← sum_filter]
    refine Peel.guard_loss marks near k P a _ hP hPr (by dsimp [stepErr]; positivity) ?_
    intro i hi r hg hp
    let wt := fun g : Peel.Gate V ↦ P (last a r) g.1 g.2
    have hw (g : Peel.Gate V) : 0 ≤ wt g := hP ..
    have hq := guard_reject_le wt hw hg (fun g h hf hdis ho ↦
      guard_snoc hg (hshape _ _ h).1 hf hdis ho (hshape _ _ h).2) (hcell (last a r))
      (fun w _ hh ↦ hmark _ w hh) (fun w _ ↦ oneLoss_output_near_le near wt hw w hout (hnear w) (hvalue _))
    have hcount₁ : ((insert a (coreSet r)).card:ℝ) ≤ 1+4*(k:ℝ) := by
      have h' := (card_insert_le a (coreSet r)).trans (Nat.succ_le_succ (coreSet_card_le r))
      have h : (insert a (coreSet r)).card ≤ 1+4*k := by omega
      exact_mod_cast h
    have hcount₂ : ((markSet marks r).card:ℝ) ≤ (k:ℝ)*B := by
      exact_mod_cast (markSet_card_le marks r B (fun j ↦ hwidth (r j))).trans (Nat.mul_le_mul_right B hi.le)
    rw [sum_filter]
    calc
      _ = oneLoss wt (fun g ↦ ¬Guard marks near a (Fin.snoc r g)) := by
        unfold oneLoss; apply Finset.sum_congr rfl; intro g _
        by_cases h : Guard marks near a (Fin.snoc r g) <;> simp [h, wt]
      _ ≤ _ := hq.trans (by dsimp [stepErr]; gcongr)
  · intro a
    exact terminal_loss a (Peel.wt₀ P a) S hs (by positivity : 0≤4*(k:ℝ)) (by positivity : 0≤(k:ℝ)*B)
      (by positivity : 0≤(J:ℝ)) hSm (Peel.wt₀_nonneg hP _) (Peel.wt₀_mass_le k P hP hPr a)
      (fun r _ ↦ by exact_mod_cast coreSet_card_le r) (fun r _ ↦ by exact_mod_cast (markSet_card_le marks r B (fun j ↦ hwidth (r j)))) (fun w ↦ by exact_mod_cast hnear w)

end E713.PPath
