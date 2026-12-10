import Submission.BranchRowsExists
import Submission.BranchCommute
import Submission.BranchPencil
import Submission.BranchCount

/-! # Uniform prime-field splitter for a finite list of integral algebraic radii

A scalar color on a large prime field handles the pencils with the prescribed radii.
Its alphabet uses only `log p/d` (up to a constant factor) bits when a suitable
auxiliary prime `r` can be found.  For the small scalar color used over `ZMod r`,
only its uniform bound on collisions on lines in `Fin d → ZMod r` is needed.
-/

namespace Erdos66.Branch
open Finset

/-- The algebraic-radii splitter. The finite constants `C,T,N` depend on the order and
radius list, but not on the varying primes, number of rows, centers, directions or index
subsets. Finitely many conjugate embedding choices are allowed on either side. -/
theorem splitter_of_scalar (R : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {ι : Type} [Fintype ι] (β : ι → R) :
    ∃ C T N : ℕ, 0 < C ∧ 0 < T ∧ ∀ {p r d E : ℕ} [Fact p.Prime] [Fact r.Prime],
      N < r → r < p → p * C^d < r^d → ∀ (φ : R →+* ZMod p) (ψ : R →+* ZMod r),
      (∃ g : (Fin d → ZMod r) → ZMod r, ∀ X W, W ≠ 0 →
        (univ.filter fun s : ZMod r ↦ g (X + s • W) = g (X - s • W)).card ≤ E) →
      ∃ f : ZMod p → Fin (T^d * r), ∀ (X W : ZMod p), W ≠ 0 → ∀ J : Finset ι,
        (∀ i ∈ J, φ (β i) ≠ 0 ∧ ψ (β i) ≠ 0) → Set.InjOn (fun i ↦ ψ (β i)) ↑J →
        (J.filter fun i ↦ f (X + φ (β i) * W) = f (X - φ (β i) * W)).card ≤ E := by
  classical
  let b := Module.finrank ℤ R
  have hb : 0 < b := Module.finrank_pos
  let e : Module.Basis (Fin b) ℤ R := Module.finBasis ℤ R
  obtain ⟨C, N, hC, hrows⟩ := exists_rows hb e
  let B := ∑ u : ι, ∑ i : Fin b, ∑ l : Fin b, (mulMat e (β u) i l).natAbs
  have hB (u : ι) (i : Fin b) : (∑ l : Fin b, (mulMat e (β u) i l).natAbs) ≤ B := by
    apply le_trans (Finset.single_le_sum (s := univ) (f := fun i : Fin b ↦ ∑ l : Fin b, (mulMat e (β u) i l).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
    exact Finset.single_le_sum (s := univ) (f := fun v : ι ↦ ∑ i : Fin b, ∑ l : Fin b, (mulMat e (β v) i l).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ u)
  let t := 2*(B+1)
  have ht : 0 < t := by dsimp [t]; omega
  have hBt : 2*B < t := by dsimp [t]; omega
  have he : Even t := ⟨B+1, by dsimp [t]; omega⟩
  refine ⟨C, t^b, max N (max 2 t), hC, pow_pos ht _, ?_⟩
  intro p r d E hp hr hlarge hrp hcrit φ ψ hcolor
  have hNr : N < r := lt_of_le_of_lt (le_max_left ..) hlarge
  have htr : t < r := lt_of_le_of_lt (le_trans (le_max_right ..) (le_max_right ..)) hlarge
  have hr2 : 2 < r := lt_of_le_of_lt (le_trans (le_max_left ..) (le_max_right ..)) hlarge
  obtain ⟨S⟩ := hrows hNr hrp hcrit φ ψ
  obtain ⟨g, hg⟩ := hcolor
  let Color := (Fin d → Fin b → Fin t) × ZMod r
  have hcard : Fintype.card Color = (t ^ b) ^ d * r := by simp [Color, ZMod.card]
  let enc : Color ≃ Fin ((t ^ b) ^ d * r) := Fintype.equivFinOfCardEq hcard
  let f (z : ZMod p) := enc (S.bins t ht z, g (S.samples t z))
  refine ⟨f, ?_⟩
  intro X W hW J hnz hinj
  let P (i : ι) := X + φ (β i)*W
  let Q (i : ι) := X - φ (β i)*W
  let H := J.filter (fun i ↦ f (P i) = f (Q i))
  have heq {i : ι} (hi : i ∈ H) :
      (S.bins t ht (P i), g (S.samples t (P i))) =
      (S.bins t ht (Q i), g (S.samples t (Q i))) := enc.injective (mem_filter.mp hi).2
  apply count_colliding_pencils hr2 H (fun i ↦ ψ (β i)) (S.samples t X)
    (fun i ↦ S.samples t (P i)) (fun i ↦ S.samples t (Q i)) g
    (hinj.mono (fun _ hi ↦ (mem_filter.mp hi).1))
  · intro i hi
    obtain ⟨hpi, hri⟩ := hnz i (mem_filter.mp hi).1
    have hb' := congrArg Prod.fst (heq hi)
    exact ⟨hri, sub_ne_zero.mp (S.samples_sub_ne_zero X (φ (β i)*W) t ht htr (hr2.trans hrp)
      (mul_ne_zero hpi hW) hb'), S.samples_midpoint X (φ (β i)*W) t ht he hb',
      congrArg Prod.snd (heq hi)⟩
  · intro i hi j hj
    exact S.samples_commute t B ht hBt (β i) (β j) (hB i) (hB j) X W
      (congrArg Prod.fst (heq hi)) (congrArg Prod.fst (heq hj))
  · exact hg _

end Erdos66.Branch
