import Submission.Paths

/-!
# Eight-point obstruction in the chart with one distinguished vertex

For each increasing triple we use a proposition for the cup color. The
constraints below rule out the following three kinds of witnesses:
* a three-edge cup;
* a four-edge cap;
* a two-edge cup with the same endpoints as a three-edge cap.

Only a subset of these constraints is needed. No transitivity or geometric
axioms are used in this finite obstruction.
-/

namespace Erdos107.Paths
open UpperGeo

set_option maxHeartbeats 3000000 in
private theorem eight (c : Fin 8 → Fin 8 → Fin 8 → Prop)
    (u : ∀ i j k l, i < j → j < k → k < l → ¬c i j k ∨ ¬c j k l)
    (d : ∀ i j k l r, i < j → j < k → k < l → l < r → c i j k ∨ c j k l ∨ c k l r)
    (w : ∀ i a j k l, i < a → a < l → i < j → j < k → k < l → ¬c i a l ∨ c i j k ∨ c j k l) :
    False := by
  have := u 0 1 2 3 (by decide) (by decide) (by decide)
  have := u 0 1 2 4 (by decide) (by decide) (by decide)
  have := u 0 1 2 5 (by decide) (by decide) (by decide)
  have := u 0 1 3 4 (by decide) (by decide) (by decide)
  have := u 0 1 3 5 (by decide) (by decide) (by decide)
  have := u 0 2 3 4 (by decide) (by decide) (by decide)
  have := u 0 2 3 5 (by decide) (by decide) (by decide)
  have := u 1 2 3 4 (by decide) (by decide) (by decide)
  have := u 1 2 3 5 (by decide) (by decide) (by decide)
  have := u 1 2 4 5 (by decide) (by decide) (by decide)
  have := u 1 2 4 6 (by decide) (by decide) (by decide)
  have := u 1 2 5 6 (by decide) (by decide) (by decide)
  have := u 1 3 4 5 (by decide) (by decide) (by decide)
  have := u 1 3 5 6 (by decide) (by decide) (by decide)
  have := u 2 3 4 5 (by decide) (by decide) (by decide)
  have := u 2 3 4 6 (by decide) (by decide) (by decide)
  have := u 2 3 5 6 (by decide) (by decide) (by decide)
  have := u 2 4 5 6 (by decide) (by decide) (by decide)
  have := u 2 4 5 7 (by decide) (by decide) (by decide)
  have := u 2 4 6 7 (by decide) (by decide) (by decide)
  have := u 2 5 6 7 (by decide) (by decide) (by decide)
  have := u 3 4 5 6 (by decide) (by decide) (by decide)
  have := u 3 4 5 7 (by decide) (by decide) (by decide)
  have := u 3 4 6 7 (by decide) (by decide) (by decide)
  have := u 3 5 6 7 (by decide) (by decide) (by decide)
  have := u 4 5 6 7 (by decide) (by decide) (by decide)
  have := d 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 5 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 3 4 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 3 5 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 3 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 4 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 1 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  have := d 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have := d 0 2 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have := d 0 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have := d 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  have := d 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have := d 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have := d 1 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have := d 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := d 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
  have := w 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 0 2 1 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 0 3 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 0 4 1 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 3 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 4 2 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 3 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 4 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 5 2 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 1 5 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 4 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 5 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 5 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 2 6 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 3 5 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have := w 3 6 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  clear u d w
  grind only

/-- The joint bound `4` on eight points forces a cup with at least three edges. -/
theorem eight_obstruction {R T : Fin 8 → Fin 8 → Fin 8 → Prop}
    (cover : ∀ ⦃i j k⦄, i < j → j < k → R i j k ∨ T i j k)
    (h : Joint R T Finset.univ 4) (hu : Short R Finset.univ 2) : False := by
  apply eight R
  · intro i j k l hij hjk hkl
    by_contra! hR
    have hp : Path R Finset.univ i l 3 :=
      ⟨[j,k], rfl, by simp, by simp [hij, hjk, hkl], hR.1, hR.2, trivial⟩
    exact (by decide : ¬3 ≤ 2) (hu hp)
  · intro i j k l r hij hjk hkl hlr
    by_contra! hR
    have hp : Path T Finset.univ i r 4 :=
      ⟨[j,k,l], rfl, by simp, by simp [hij, hjk, hkl, hlr],
        (cover hij hjk).resolve_left hR.1, (cover hjk hkl).resolve_left hR.2.1,
        (cover hkl hlr).resolve_left hR.2.2, trivial⟩
    exact (by decide : ¬1 + 4 ≤ 4) (h (Path.single hp.ends.1 hp.ends.2.1 hp.ends.2.2) hp)
  · intro i a j k l hia hal hij hjk hkl
    by_contra! hR
    have hp : Path T Finset.univ i l 3 :=
      ⟨[j,k], rfl, by simp, by simp [hij, hjk, hkl],
        (cover hij hjk).resolve_left hR.2.1, (cover hjk hkl).resolve_left hR.2.2, trivial⟩
    have hq : Path R Finset.univ i l 2 :=
      ⟨[a], rfl, by simp, by simp [hia, hal], hR.1, trivial⟩
    exact (by decide : ¬2 + 3 ≤ 4) (h hq hp)

end Erdos107.Paths
