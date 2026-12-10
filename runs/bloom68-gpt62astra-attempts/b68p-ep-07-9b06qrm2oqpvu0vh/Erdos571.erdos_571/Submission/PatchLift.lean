import Submission.PatchLiftPaths
import Submission.PatchLiftStars
namespace Apex571
open Finset SimpleGraph PatchLift

theorem patch_lifts {V E : Type} [Fintype V] [Fintype E] (B : Bi V E) (m j C : ℕ)
    (hj : 2 ≤ j) (hk : j ≤ m+1) : ∃ L : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W)
    (c : W → Bool), Proper G c → ∀ D : ℕ, 0 < D → (∀ v, deg G v ≤ D) →
    Patch (Option V) W G j L D C → Nonempty (Lift B m G) := by
  classical
  -- Enough ground labels for both stars, all old path interiors, and a growing prefix.
  let M := 2 * Fintype.card V + 3 + Fintype.card E * m + (m+1)
  refine ⟨M * (1+C), ?_⟩
  intro W _ G _ _ D hD hdeg P
  obtain ⟨H⟩ := support_of_patch G M hj hD hdeg P
  let n := m+1-j
  have hlen : j+n = m+1 := Nat.add_sub_of_le hk
  have hML : M ≤ M * (1+C) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨s⟩ := embed_stars B P H (shore n) (by dsimp [M]; omega)
  let x (e : E) := s.branch (B.left e)
  let y (e : E) := s.branch (B.right e)
  have choosePath (e : E) (T : Finset W) (hst : s.reserved ⊆ T)
      (hT : T.card ≤ s.reserved.card + Fintype.card E * m) :
      ∃ p : Chain W (m+1), Clean G (x e) (y e) T p := by
    have rich : ∀ w ∈ P.far, Rich G j (M * (1+C)) (x e) w := by
      intro w hw
      dsimp only [x]; rw [s.left]
      exact P.rich w hw (some (B.left e))
    have hxy : x e ≠ y e := by
      intro he
      have hc := congrArg B.color (s.branchInj he)
      simp [B.cleft, B.cright] at hc
    have hcap : T.card + n ≤ M := by
      have := s.budget
      dsimp [n, M]; omega
    have h := extend_rich H hML rich n (y e) (s.right e) T hcap (hst (s.branchMem _)) hxy
    rwa [hlen] at h
  obtain ⟨p, hp, pinj⟩ := pack m s.reserved x y choosePath
  have offBranch (v) (ei : E × Fin m) : s.branch v ≠ internal (p ei.1) ei.2 :=
    ne_of_mem_of_not_mem (s.branchMem v) ((hp ei.1).internal_out ei.2)
  refine ⟨{ apex := s.apex, branch := s.branch, path := p, head := fun e => (hp e).head,
            last := fun e => (hp e).last, walk := fun e => (hp e).path.2, apexAdj := s.adj,
            inj := ?_ }⟩
  apply s.apexInj.sumElim (s.branchInj.sumElim pinj offBranch)
  rintro a (v | ei)
  · exact s.separate a v
  · exact ne_of_mem_of_not_mem (s.apexMem a) ((hp ei.1).internal_out ei.2)
end Apex571
