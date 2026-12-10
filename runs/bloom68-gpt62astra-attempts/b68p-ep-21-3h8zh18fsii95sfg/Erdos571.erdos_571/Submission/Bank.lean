import Submission.BankFilter
/-!
# Routing or an abundant bank of simple paths

Starting with all simple paths, impose the multiplicity bounds in increasing
order of segment length. At a fixed position, all heavy endpoint classes are
retained in their entirety for the application of `Heavy`. Unless there is a
routing, this union of classes is too small to destroy more than its budget
of full paths.
-/
namespace TurEx
open Finset SimpleGraph

namespace Bank

/-- After stage `t`, the bounds hold at lengths `1` through `t+1`. Both the
minimum-degree threshold and the multiplicity/density constant are uniform in
the host. -/
private theorem stage (heavy : Heavy) (P : Pat) (h K : ℕ) (hK : 0 < K) (t : ℕ) (ht : t ≤ h) :
    ∃ D B : ℕ, 0 < B ∧ ∀ (W : Type) [Fintype W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
      D ≤ d → Degrees G d K → ¬ Nonempty (Routing P h G) →
      ∃ A : Finset (Word W (h+3)), (∀ p ∈ A, p.ok G) ∧
        Fintype.card W * d^(h+3) ≤ B*A.card ∧
        ∀ s, 0 < s → s ≤ t+1 → BoundedSeg A s B := by
  classical
  let k := h+3
  induction t with
  | zero =>
    refine ⟨2*k,2^k,by positivity,?_⟩
    intro W _ _ G _ d hd deg _
    refine ⟨paths G k,fun _ hp ↦ mem_paths.mp hp,paths_many (fun v ↦ (deg v).1) k hd,?_⟩
    intro s hs hs'
    obtain rfl : s = 1 := by omega
    exact bounded_mono (Subset.rfl) (Nat.succ_le_of_lt (by positivity : 0 < 2^k)) (bounded_one _)
  | succ t ih =>
    obtain ⟨D,B,hB,H⟩ := ih (by omega)
    let j := t+2
    let L := 2*B*lossFactor k j K
    have hj : 2 ≤ j := by dsimp only [j]; omega
    have hjh : j ≤ h+1 := by dsimp only [j]; omega
    have hL : 0 < L := by dsimp [L,lossFactor]; positivity
    obtain ⟨M,D',_,Hheavy⟩ := heavy P h K j B L hK hj hjh hB hL
    refine ⟨max D D',2*B+M,by omega,?_⟩
    intro W _ _ G _ d hd deg hn
    obtain ⟨A,ok,hsize,hbound⟩ := H W G d ((le_max_left ..).trans hd) deg hn
    have small (i : ℕ) (hi : i+j ≤ k) :
        L * (rich (A.image (fun p ↦ seg p i j hi)) M).card ≤ Fintype.card W*d^j := by
      let T := A.image (fun p ↦ seg p i j hi)
      by_contra! hbad
      apply hn
      apply Hheavy W G d ((le_max_right ..).trans hd) deg (rich T M)
      · intro q hq
        obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
        exact ok_segment (ok p hp) hi
      · intro s hs hsj
        exact bounded_inside hi (filter_subset ..) (hbound s hs (by dsimp only [j] at hsj; omega))
      · intro q hq; exact rich_fiber hq
      · exact hbad.le
    obtain ⟨A',hsub,habundant,hj'⟩ := thin hK hB (by dsimp only [k]; omega : j ≤ k)
      (fun v ↦ (deg v).2) A ok hsize small
    refine ⟨A',fun p hp ↦ ok p (hsub hp),habundant.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
    intro s hs hs'
    by_cases he : s = j
    · subst s; exact bounded_mono (Subset.rfl) (by omega) hj'
    · exact bounded_mono hsub (by omega) (hbound s hs (by dsimp only [j] at he; omega))

end Bank

/-- Either the requested routing exists, or there are many simple oriented
`(h+3)`-paths whose short subwords have bounded endpoint multiplicity at every
position. -/
theorem routing_or_bank (heavy : Heavy) (P : Pat) (h K : ℕ) (hK : 0 < K) :
    ∃ D B : ℕ, 0 < B ∧ ∀ (W : Type) [Fintype W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
      D ≤ d → Degrees G d K → Nonempty (Routing P h G) ∨
      ∃ A : Finset (Word W (h+3)), (∀ p ∈ A, p.ok G) ∧
        Fintype.card W * d^(h+3) ≤ B*A.card ∧
        ∀ j, 0 < j → j ≤ h+1 → BoundedSeg A j B := by
  classical
  obtain ⟨D,B,hB,H⟩ := Bank.stage heavy P h K hK h le_rfl
  refine ⟨D,B,hB,?_⟩
  intro W _ _ G _ d hd deg
  by_cases hr : Nonempty (Routing P h G)
  · exact Or.inl hr
  · exact Or.inr (H W G d hd deg hr)

end TurEx
