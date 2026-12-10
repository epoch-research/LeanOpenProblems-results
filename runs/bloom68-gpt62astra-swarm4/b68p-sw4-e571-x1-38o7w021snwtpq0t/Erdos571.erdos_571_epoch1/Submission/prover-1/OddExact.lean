import Submission.OddReservoirOffer
import Submission.OddCriticalPaths

/-! # A fresh true star for the exact-length odd move -/
namespace Erdos571.OddAcquire
open Finset SimpleGraph OddKernel OddCritical

/-- From one root rich to every tip, find a single hub outside `W` supporting `t`
**distinct** tips in `Y`. Each incidence is witnessed by a simple `(k+1)`-path
from `a` to that tip with this very hub in its penultimate position. -/
theorem rich_supported_fan {V : Type*} [Fintype V] {G : SimpleGraph V} {k t η amp : ℕ}
    (hk : 0 < k) (a : V) (W Y : Finset V) (nonempty : Y.Nonempty)
    (size : #(gamma G k a) ≤ η * #Y) (room : #W + η * t ≤ amp)
    (rich : ∀ y ∈ Y, SP.Rich G (k+1) amp a y) :
    ∃ b ∈ gamma G k a, b ∉ W ∧ ∃ tips : Fin t ↪ V,
      ∀ i, tips i ∈ Y ∧ ScaffoldAt G k a b (tips i) := by
  classical
  let X := gamma G k a \ W
  let rel := ScaffoldAt G k a
  -- If the fresh penultimates for y were too few, forbid all of them in the next lift.
  have many (y) (hy : y ∈ Y) : η * t < #(X.bipartiteBelow rel y) := by
    let Z := X.bipartiteBelow rel y
    by_contra! few
    obtain ⟨p, hs, he, avoids⟩ := rich y hy (W ∪ Z)
      ((card_union_le ..).trans ((Nat.add_le_add_left few _).trans room))
    let b := p.val (Fin.last k).castSucc
    have scaf : ScaffoldAt G k a b y := ⟨p, hs, he, rfl⟩
    have safe : b ∉ W ∪ Z := avoids (Fin.last k).castSucc hk (Nat.lt_succ_self _)
    have hb : b ∈ X := mem_sdiff.mpr ⟨scaf.reachable, fun h ↦ safe (mem_union_left _ h)⟩
    exact safe (mem_union_right _ ((mem_bipartiteBelow rel).mpr ⟨hb, scaf⟩))
  -- Count tip--penultimate incidences from both sides of the same relation.
  obtain ⟨b, hb, count⟩ : ∃ b ∈ X, t ≤ #(Y.bipartiteAbove rel b) := by
    by_contra! few
    have inc : #Y * (η * t) < #X * t :=
      card_nsmul_lt_card_nsmul_of_lt_of_le' rel nonempty many (fun b hb ↦ (few b hb).le)
    have bound : #X ≤ η * #Y := (card_le_card sdiff_subset).trans size
    exact inc.not_ge ((Nat.mul_le_mul_right t bound).trans_eq (by ring))
  obtain ⟨tips, mem⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin t)
    (by simpa only [Fintype.card_fin] using count : Fintype.card (Fin t) ≤ #(Y.bipartiteAbove rel b))
  exact ⟨b, (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2, tips,
    fun i ↦ (mem_bipartiteAbove rel).mp (mem ⟨i, rfl⟩)⟩

/-- The split-one reservoir supplies an exact star of any positive requested width.
Its hub is a new label, not the potentially old auxiliary hub of a buffer. -/
theorem exact_routes {j r q : ℕ} (hj : 2 ≤ j) : Routes .exactStar .one (j-1) j r q := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  intro t θ η cap ht
  refine ⟨1, cap + η * t, ?_⟩
  intro d amp hd ha V inst G I w v L W S Y R degree hw phase parent en
  have hp (i : Fin t) : parent i ∈ S := by
    change parent i ∈ (S : Set V)
    rw [← en]
    exact ⟨i, rfl⟩
  have deg (x : V) : G.degree x ≤ d := by
    simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] using degree x
  let i₀ : Fin t := ⟨0, ht⟩
  have mass : d^k ≤ η * #Y := R.size
  have nonempty : Y.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hd k).trans_le mass))
  obtain ⟨b, _, fresh, tips, spec⟩ := rich_supported_fan (G := G) (by omega : 0 < k)
    (parent i₀) W Y nonempty ((card_gamma deg k _).trans mass) ((Nat.add_le_add_right hw _).trans ha)
    (fun _ hy ↦ R.rich_to (hp i₀) hy)
  have adj (i : Fin t) : G.Adj b (tips i) := (spec i).2.adjacent
  let lab := Fin.Embedding.cons tips (a := b) (by rintro ⟨i, eq⟩; exact (adj i).ne eq.symm)
  refine ⟨{ lab := lab, fresh := ?_, left := adj, phase := fun i ↦ phase (spec i).1,
            red := fun i ↦ R.rich_to (hp i) (spec i).1 }⟩
  intro z
  cases z using Fin.cases with
  | zero => exact fresh
  | succ i =>
    intro h
    exact disjoint_left.mp R.ends_fresh (spec i).1
      (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h)))

end Erdos571.OddAcquire
