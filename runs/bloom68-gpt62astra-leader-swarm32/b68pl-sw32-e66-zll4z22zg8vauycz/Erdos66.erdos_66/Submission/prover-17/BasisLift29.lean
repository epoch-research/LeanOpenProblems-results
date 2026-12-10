import Submission.Lift29
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Erdos66.HueLift

/-- Convert free-coordinate lifts to the integral order used by the hue test. The
`hs` assumption is exactly the uniform lower bound on the size of a nonzero
kernel vector obtained from the algebra norm in `ShortKernel25`. -/
theorem exists_basis_lift {R : Type*} [CommRing R] {d C : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) ℤ R)
    (hs : ∀ (p : ℕ) (π : R →+* ZMod p) (x : R) (H : ℕ),
      x ≠ 0 → π x = 0 → (∀ i, (b.repr x i).natAbs ≤ H) → p ≤ C*H^d) :
    ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), (4*(C+1))^d ≤ p → p.Prime →
    ∀ π : R →+* ZMod p, ∃ L : ZMod p → R, (∀ z, π (L z) = z) ∧
      (∀ z i, (b.repr (L z) i).natAbs ≤ K * Nat.nthRoot d p) ∧
      (∀ s t m, L s + L t = m+m → L (π m) = m) := by
  obtain ⟨K,hK,hcore⟩ := exists_prime_lift_of_norm_bound (C := C) hd
  refine ⟨K,hK,fun p hp_min hp π => ?_⟩
  let e := b.equivFun
  let f : Vec d →+ ZMod p := π.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom
  have prep (H : ℕ) (v : Vec d) (hv : v ∈ box d H) (hn : v ≠ 0) (hf : f v = 0) : p ≤ C*H^d := by
    have hn' : e.symm v ≠ 0 := fun h => hn (e.symm.injective <| h.trans e.symm.map_zero.symm)
    refine hs _ π _ H hn' hf (fun i => ?_)
    have hh : b.repr (e.symm v) i = v i := congrFun (show e (e.symm v)=v from e.apply_symm_apply _) i
    rw [hh]
    have H' : ((v i).natAbs : ℤ) ≤ H := by simpa only [Int.natCast_natAbs] using mem_box.mp hv i
    exact_mod_cast H'
  obtain ⟨L,sec,bd,hm⟩ := hcore p hp_min hp f prep
  refine ⟨e.symm ∘ L, sec, fun z i => ?_,fun s t m h => ?_⟩
  · have hh : b.repr (e.symm (L z)) i = L z i := congrFun (e.apply_symm_apply (L z)) i
    change (b.repr (e.symm (L z)) i).natAbs ≤ _
    rw [hh]
    have HH : ((L z i).natAbs : ℤ) ≤ (K * Nat.nthRoot d p : ℕ) := by simpa only [Int.natCast_natAbs] using mem_box.mp (bd z) i
    exact_mod_cast HH
  · have hmid : L s+L t=e m+e m := by simpa [Function.comp_def] using congrArg e h
    have hx := hm s t _ hmid
    change e.symm (L (π m)) = m
    rw [LinearEquiv.symm_apply_eq]
    simpa [f] using hx

end Erdos66.HueLift
