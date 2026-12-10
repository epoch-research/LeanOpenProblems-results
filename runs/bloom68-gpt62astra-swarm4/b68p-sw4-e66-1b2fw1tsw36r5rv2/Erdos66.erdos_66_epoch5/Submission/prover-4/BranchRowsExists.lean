import Submission.BranchSep
import Submission.BranchPacking
import Submission.BranchRows

/-! # Existence of separating projection rows -/

namespace Erdos66.Branch

/-- Clear `r ^ d` to convert the packing estimate into the strict union bound. -/
private theorem row_union_bound {p r C m d : ℕ} (hp : 0 < p)
    (hm : m * r ≤ C * p) (hd : p * C ^ d < r ^ d) : p * m ^ d < p ^ d := by
  apply Nat.lt_of_mul_lt_mul_right (a := r ^ d)
  calc
    p * m ^ d * r ^ d = p * (m * r) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ p * (C * p) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm d)
    _ = p * C ^ d * p ^ d := by rw [mul_pow, mul_assoc]
    _ < r ^ d * p ^ d := Nat.mul_lt_mul_of_pos_right hd (pow_pos hp d)
    _ = p ^ d * r ^ d := mul_comm _ _

/-- For sufficiently large primes satisfying the dimension bound, there are rows separating
all nonzero scalars, uniformly in the two ring homomorphisms. -/
theorem exists_rows {R : Type} [CommRing R] [IsDomain R] [CharZero R] {b : ℕ}
    (hb : 0 < b) (e : Module.Basis (Fin b) ℤ R) :
    ∃ C N : ℕ, 0 < C ∧ ∀ {p r d : ℕ} [Fact p.Prime] [Fact r.Prime],
      N < r → r < p → p * C ^ d < r ^ d →
      ∀ (φ : R →+* ZMod p) (ψ : R →+* ZMod r), Nonempty (Rows e φ ψ d) := by
  classical
  obtain ⟨K, N, _, horder⟩ := order_separation hb e
  obtain ⟨C, hC, hpack⟩ := box_packing hb K
  refine ⟨C, N, hC, ?_⟩
  intro p r d hp hr hNr hrp hd φ ψ
  obtain ⟨L, hequiv, hsep⟩ := horder hNr hrp φ ψ
  let Bad (z : ZMod p) : Prop := ∃ h : Fin b → ℤ,
    (∀ i, (h i).natAbs ≤ p) ∧ (∀ i, (h i : ZMod p) = z * φ (e i)) ∧
      L (fun i ↦ (h i : ZMod r)) = 0
  let S := Finset.univ.filter Bad
  have mem_S (z : ZMod p) : z ∈ S ↔ Bad z := by simp [S]
  choose lift hbox hreduce hzero using fun z : S ↦ (mem_S z).mp z.property
  -- A single nonzero basis phase recovers the residue from its chosen lift.
  obtain ⟨k, hk⟩ : ∃ k, φ (e k) ≠ 0 := by
    by_contra! hall
    have h := congrArg φ (e.sum_repr (1 : R))
    simp only [map_sum, zsmul_eq_mul, map_mul, hall, mul_zero, Finset.sum_const_zero,
      map_one, zero_ne_one] at h
  have hinj : Function.Injective lift := by
    intro z w he
    apply Subtype.ext
    apply mul_right_cancel₀ hk
    rw [← hreduce z k, ← hreduce w k, he]
  let emb : S ↪ (Fin b → ℤ) := ⟨lift, hinj⟩
  let A := Finset.univ.map emb
  have hA : A.card * r ≤ C * p := by
    apply hpack hr.out.pos hrp.le A
    · intro h hh i
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hh
      exact hbox z i
    · intro h hh h' hh' hne t ht
      obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hh
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hh'
      apply hsep ((z : ZMod p) - w) (lift z - lift w) t (sub_ne_zero.mpr hne) ht
      · intro i
        simp only [Pi.sub_apply, Int.cast_sub, hreduce, sub_mul]
      · simp only [Pi.sub_apply, Int.cast_sub]
        change L ((fun i ↦ (lift z i : ZMod r)) - (fun i ↦ (lift w i : ZMod r))) = 0
        rw [map_sub, hzero, hzero, sub_self]
  have hS : S.card * r ≤ C * p := by
    simpa only [A, Finset.card_map, Finset.card_univ, Fintype.card_coe] using hA
  obtain ⟨a, ha⟩ := avoiding_multipliers S (row_union_bound hp.out.pos hS hd)
  refine ⟨{ a := a, L := L, equivariance := hequiv, separates := ?_ }⟩
  intro z hz
  obtain ⟨j, hj⟩ := ha z hz
  refine ⟨j, ?_⟩
  intro h hsize hcast hvanish
  exact hj ((mem_S _).mpr ⟨h, hsize, hcast, hvanish⟩)

end Erdos66.Branch
