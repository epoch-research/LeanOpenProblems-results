import Submission.Defs
import Submission.CycleMoments

/-! A collision bound for labelled closed walks in a bipartite graph. -/

namespace Erdos571
namespace CycleEstimate
open SimpleGraph
open Fin.NatCast

variable {X : Type} {G : SimpleGraph X} {k : ℕ}

/-- Follow a labelled cycle from `i` for `q` steps, including both endpoints. -/
private def arc (z : CycSeq G k) (i : CycIdx k) (q : ℕ) : WalkSeq G q :=
  ⟨fun j => z.val (i + (j.val : CycIdx k)), by
    intro j
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, ← add_assoc]
      using z.property (i + (j.val : CycIdx k))⟩

private theorem arc_start (z : CycSeq G k) (i : CycIdx k) (q : ℕ) :
    (arc z i q).val 0 = z.val i := by simp [arc]

private theorem arc_end (z : CycSeq G k) (i : CycIdx k) (q : ℕ) :
    (arc z i q).val (Fin.last q) = z.val (i+(q : CycIdx k)) := rfl

/-- The event of a collision at a prescribed start and displacement. -/
private abbrev Collision (G : SimpleGraph X) (i : CycIdx k) (q : ℕ) :=
  {z : CycSeq G k // z.val (i+(q : CycIdx k)) = z.val i}

private abbrev Based (G : SimpleGraph X) (q : ℕ) (v : X) :=
  {w : WalkSeq G q // w.val 0 = v ∧ w.val (Fin.last q) = v}

/-- Cutting at the collision produces two closed walks based at the same vertex. -/
private def cut (i : CycIdx k) (q r : ℕ) (hs : q+r = 2*(k+1)) :
    Collision G i q → Σ v : X, Based G q v × Based G r v := fun z =>
  ⟨z.val.val i,
    ⟨arc z.val i q, arc_start .., (arc_end ..).trans z.property⟩,
    ⟨arc z.val (i+(q : CycIdx k)) r, (arc_start ..).trans z.property, by
      rw [arc_end, add_assoc, ← Nat.cast_add, hs, Fin.natCast_self, add_zero]⟩⟩

private theorem cut_injective (i : CycIdx k) (q r : ℕ) (hs : q+r = 2*(k+1)) :
    Function.Injective (cut (G := G) i q r hs) := by
  intro z z' h
  let T := Σ v : X, Based G q v × Based G r v
  have h₁ := congrArg (fun p : T => p.2.1.val.val) h
  have h₂ := congrArg (fun p : T => p.2.2.val.val) h
  apply Subtype.ext; apply Subtype.ext; funext m
  let d : CycIdx k := m - i
  have hd : i + (d.val : CycIdx k) = m := by simp [d, add_comm i]
  by_cases hy : d.val ≤ q
  · have he := congrFun h₁ ⟨d.val, by omega⟩
    change z.val.val (i+(d.val : CycIdx k)) = z'.val.val (i+(d.val : CycIdx k)) at he
    simpa only [hd] using he
  · have hr : d.val-q < r+1 := by have := d.isLt; omega
    have he := congrFun h₂ ⟨d.val-q, hr⟩
    have hd' : i + (q : CycIdx k) + ((d.val-q : ℕ) : CycIdx k) = m := by
      rw [add_assoc, ← Nat.cast_add, show q+(d.val-q) = d.val by omega, hd]
    change z.val.val (i+(q : CycIdx k)+((d.val-q : ℕ) : CycIdx k)) =
      z'.val.val (i+(q : CycIdx k)+((d.val-q : ℕ) : CycIdx k)) at he
    simpa only [hd'] using he

variable [Fintype X]
open scoped Classical

private theorem card_collision_le (i : CycIdx k) (q r : ℕ) (hs : q+r = 2*(k+1)) :
    Fintype.card (Collision G i q) ≤ ∑ v, numWalk G q v v * numWalk G r v v := by
  have h := Fintype.card_le_of_injective _ (cut_injective (G := G) i q r hs)
  simpa only [Fintype.card_sigma, Fintype.card_prod, Based, numWalk] using h

private theorem card_even_collision_le (i : CycIdx k) (t : Fin k) [DecidableRel G.Adj] (D : ℕ)
    (hD : ∀ v, G.degree v ≤ D) :
    Fintype.card (Collision G i (2*(t.val+1))) ≤ D * moment G k := by
  let b := k - t.val - 1
  have hab : t.val+b+1 = k := by have := t.isLt; dsimp [b]; omega
  have hsum : 2*(t.val+1) + 2*(b+1) = 2*(k+1) := by omega
  calc
    _ ≤ ∑ v, numWalk G (2*(t.val+1)) v v * numWalk G (2*(b+1)) v v :=
      card_collision_le i _ _ hsum
    _ ≤ ∑ v, D * localMoment G v k := by
      apply Finset.sum_le_sum; intro v _
      have hs := local_split G v t.val b
      rw [hab] at hs
      exact hs.trans (Nat.mul_le_mul_right _ (hD v))
    _ = D * moment G k := by rw [moment_eq_sum_local, Finset.mul_sum]

omit [Fintype X] in
/-- Bipartiteness makes the nonzero displacement of a collision even. -/
private theorem exists_even_collision (hb : G.IsBipartite) (z : CycSeq G k)
    (hz : ¬ Function.Injective z.val) :
    ∃ p : CycIdx k × Fin k, z.val (p.1 + ((2*(p.2.val+1) : ℕ) : CycIdx k)) = z.val p.1 := by
  obtain ⟨i,j,he,hn⟩ := Function.not_injective_iff.mp hz
  let d : CycIdx k := j-i
  have hd : i + (d.val : CycIdx k) = j := by simp [d, add_comm i]
  have hpos : 0 < d.val := by
    by_contra! h
    have h0 : d.val = 0 := by omega
    exact hn (by simpa [h0] using hd)
  let w := arc z i d.val
  have hend : w.val (Fin.last d.val) = w.val 0 := by
    rw [arc_end, arc_start, hd]; exact he.symm
  have hev := two_colorable_iff_forall_loop_even.mp hb _ ((readWalk w).copy rfl hend)
  rw [Walk.length_copy, length_readWalk] at hev
  obtain ⟨a, ha⟩ := hev
  have hlt : d.val < 2*(k+1) := d.isLt
  refine ⟨(i, ⟨a-1, by omega⟩), ?_⟩
  change z.val (i + ((2*((a-1)+1) : ℕ) : CycIdx k)) = z.val i
  rw [show 2*((a-1)+1) = d.val by omega, hd]; exact he.symm

/-- Union bound over the start and even displacement of a repeated vertex. -/
theorem badCycles_le (k : ℕ) (G : SimpleGraph X) [DecidableRel G.Adj] (D : ℕ)
    (hb : G.IsBipartite) (hD : ∀ v, G.degree v ≤ D) :
    badCycles G k ≤ (2*(k+1)*k) * D * moment G k := by
  let Bad := {z : CycSeq G k // ¬ Function.Injective z.val}
  let Events := Σ p : CycIdx k × Fin k, Collision G p.1 (2*(p.2.val+1))
  choose p hp using fun z : Bad => exists_even_collision hb z.val z.property
  let f (z : Bad) : Events := ⟨p z, z.val, hp z⟩
  have hf : Function.Injective f := by
    intro z z' he
    exact Subtype.ext (congrArg (fun c : Events => c.2.val) he)
  calc
    badCycles G k ≤ Fintype.card Events := Fintype.card_le_of_injective f hf
    _ = ∑ p : CycIdx k × Fin k, Fintype.card (Collision G p.1 (2*(p.2.val+1))) :=
      Fintype.card_sigma
    _ ≤ ∑ _p : CycIdx k × Fin k, D * moment G k :=
      Finset.sum_le_sum fun p _ => card_even_collision_le p.1 p.2 D hD
    _ = (2*(k+1)*k) * D * moment G k := by simp [CycIdx, Nat.mul_assoc]

end CycleEstimate

/-- Beyond a fixed multiple of the degree scale, fewer than `1/B` of labelled closed walks
have a repeated cyclic position. The path length is `k+1`. -/
theorem exists_cycle_bound (k : ℕ) (_hk : 1 ≤ k) (B : ℕ) (_hB : 0 < B) :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] (G : SimpleGraph X) [DecidableRel G.Adj] (D : ℕ),
      G.IsBipartite → (∀ v, G.degree v ≤ D) →
      moment G (k+1) > C * Fintype.card X * D^(k+1) → B * badCycles G k < moment G (k+1) := by
  let L := B * (2*(k+1)*k)
  refine ⟨L^(k+1), ?_⟩
  intro X _ G _ D hb hD hm
  have hsmall := CycleEstimate.badCycles_le k G D hb hD
  suffices h : (L*D)*moment G k < moment G (k+1) by
    exact lt_of_le_of_lt (by simpa only [L, Nat.mul_assoc] using Nat.mul_le_mul_left B hsmall) h
  by_contra! h
  classical
  have htop := CycleEstimate.moment_le_of_small_step G (L*D) k h
  rw [mul_pow] at htop
  exact (not_le_of_gt hm) (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using htop)

end Erdos571
