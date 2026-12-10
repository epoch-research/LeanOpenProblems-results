import Submission.FoldSparse
import Submission.FoldBlocks

/-! Folded unit-circle star sparsity, conditional only on the literal-static geometric quota. -/
namespace Erdos104.FoldQuota
universe u v
open Finset FoldedShot SnapshotCore

/-- Concrete instantiation of the visited-pair reduction, with no assumed
sign, genericity, cutting, or partition oracle. -/
theorem partitioned : FoldSparse.Partition.{u,v} (max 4000 (FoldCover.bound 2)) := by
  intro X A _ _ F g n k j H hk hden
  let p (r : Fin 3) (i : A r) := pairToVec (F.site r i)
  have hi (r : Fin 3) : Function.Injective (p r) := plane_injective.comp (F.site r).injective
  exact FoldBlocks.partition (fun e => F.mark e 0) (fun e => F.mark e 1) (fun e => F.mark e 2)
    (p 0) g (p 1) (p 2) (hi 1) (hi 2) n k 2 j hk (H.size 0) (H.size 1) (H.size 2) hden
    H.owner_ne H.folded H.left H.right (H.cap 1 2 (by decide)) (H.cap 0 2 (by decide))

/-- Uniform folded-column bound applied directly to the *colored* second
alternative of `Shot.calibrated` (also the folded case of `StablePocket.ready`). -/
theorem colored (HQ : AdditiveStatic.StaticQuota ℝ) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type u} {I : Type v} [Fintype I] (s : Shot E I),
    Fintype.card I ≤ n → ∀ (g : I → ℝ × ℝ) (a : I → Fin 3) (v : Fin 3) (T : Finset E),
    (∀ e∈T, s.foldedFlag g v e ∧ ∀ r, a (s.idx e r) = r) → j*T.card < n^2 :=
  FoldSparse.colored HQ partitioned j

/-- The actual owner-folded relation is sparse even without a disjoint role coloring. -/
theorem uncolored (HQ : AdditiveStatic.StaticQuota ℝ) (j : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type u} {I : Type v} [Fintype I] [Fintype E] (s : Shot E I),
    Fintype.card I ≤ n → ∀ (g : I → ℝ × ℝ) (v : Fin 3) (T : Finset E),
    (∀ e∈T, s.foldedFlag g v e) → j*T.card < n^2 :=
  FoldSparse.uncolored HQ partitioned j

/-- Greedy cleaning, with its entire alternative formally eliminated. -/
theorem clean (HQ : AdditiveStatic.StaticQuota ℝ) {J k : ℕ} (hJ : 0<J) (hk : 0<k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {E : Type u} {I : Type v} [Fintype E] [Fintype I] [DecidableEq I]
    (s : Shot E I), Fintype.card I ≤ n → n^2 ≤ J*Fintype.card E →
    ∃ U : Finset I, Disjoint U (s.bright (n/(16*J*k))) ∧
      n^2 ≤ 2*J*(induced s.cleanRows s.sites U).card ∧
      ∀ i : U, n ≤ 32*J*((s.restrict U (induced s.cleanRows s.sites U) Subset.rfl).star i).card :=
  FoldSparse.clean HQ partitioned hJ hk
end Erdos104.FoldQuota
