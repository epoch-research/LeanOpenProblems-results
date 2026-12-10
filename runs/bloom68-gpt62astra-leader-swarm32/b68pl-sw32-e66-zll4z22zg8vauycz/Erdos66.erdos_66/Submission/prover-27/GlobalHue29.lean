import Submission.BasisLift29
/-! Constant-size parity/box hue repairing the passage from congruences to equations in the order. -/
namespace Erdos66.HueLift
open Finset Function
noncomputable section

/-- Joint operator-height bound for a finite family of linear maps. -/
theorem exists_op_bound {R : Type*} [AddCommGroup R] {d : ℕ} (b : Module.Basis (Fin d) ℤ R)
    {I : Type*} [Fintype I] (V : I → R →ₗ[ℤ] R) : ∃ T : ℕ, 0 < T ∧ ∀ i H x,
      (∀ j, (b.repr x j).natAbs ≤ H) → ∀ j, (b.repr (V i x) j).natAbs ≤ T*H := by
  classical
  let coef (i : I) (j t : Fin d) := b.repr (V i (b t)) j
  let row (i : I) (j : Fin d) := ∑ t, (coef i j t).natAbs
  let T := 1 + ∑ i, ∑ j, row i j
  refine ⟨T, by dsimp [T]; omega, fun i H x h j => ?_⟩
  have ht₁ : row i j ≤ ∑ j', row i j' := single_le_sum_of_canonicallyOrdered (s := univ) (mem_univ j)
  have ht₂ : (∑ j', row i j') ≤ ∑ t, ∑ j', row t j' := single_le_sum_of_canonicallyOrdered (f := fun t => ∑ j', row t j') (s := univ) (mem_univ i)
  have hT : row i j ≤ T := by dsimp [T]; omega
  have hx : b.repr (V i x) j = ∑ t, b.repr x t * coef i j t := by
    conv_lhs => rw [←b.sum_repr x, map_sum, map_sum, Finsupp.finsetSum_apply]
    simp [coef, Finsupp.smul_apply]
  rw [hx]
  refine (Int.natAbs_sum_le _ _).trans ?_
  simp only [Int.natAbs_mul]
  calc (∑ t, (b.repr x t).natAbs * _) ≤ ∑ t, H * (coef i j t).natAbs := by
          exact sum_le_sum fun t _ => Nat.mul_le_mul_right _ (h t)
       _ = H * row i j := (mul_sum ..).symm
       _ ≤ T * H := by rw [mul_comm T]; gcongr

/-- A finite palette independent of `N` for vectors of height `K*N`. Matching
colors force an integral midpoint and a difference of height at most `N / D`. -/
theorem exists_coarse_hue {Z : Type*} {d K N D : ℕ} (hD : 0<D) (hN : D≤N)
    (v : Z → Vec d) (hv : ∀ z i, (v z i).natAbs ≤ K*N) :
    ∃ H : Z → (Fin d → Fin 2 × Fin (4*K*D+1)), ∀ x y, H x = H y →
      (∀ i, Even (v x i + v y i)) ∧ (∀ i, (v x i - v y i).natAbs ≤ N/D) := by
  let W := N/D
  have hW : 0<W := Nat.div_pos hN hD
  have hNr : N < (W+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self W)
  have hN₂ : N ≤ (2*D)*W := hNr.le.trans <| by
    calc (W+1)*D ≤ (2*W)*D := by gcongr; omega
         _ = _ := by ring
  let val (z : Z) (i : Fin d) := (v z i + K*N : ℤ).toNat
  have val_eq (z : Z) (i : Fin d) : (val z i : ℤ) = v z i + K*N := by
    apply Int.toNat_of_nonneg
    have hh : |v z i| ≤ (K:ℤ)*N := by rw [←Int.natCast_natAbs]; exact_mod_cast hv z i
    have := (abs_le.mp hh).1
    omega
  have val_le (z : Z) (i : Fin d) : val z i ≤ 2*K*N := by
    have hh : |v z i| ≤ (K:ℤ)*N := by rw [←Int.natCast_natAbs]; exact_mod_cast hv z i
    have hle := (abs_le.mp hh).2
    have He : (val z i:ℤ) ≤ 2*(K:ℤ)*N := by rw [val_eq]; nlinarith
    exact_mod_cast He
  have bin_le (z : Z) (i : Fin d) : val z i / W < 4*K*D+1 := by
    apply (Nat.div_lt_iff_lt_mul hW).mpr
    calc val z i ≤ 2*K*N := val_le _ _
         _ ≤ (2*K)*((2*D)*W) := Nat.mul_le_mul_left _ hN₂
         _ < (4*K*D+1)*W := by nlinarith
  let color (z : Z) (i : Fin d) : Fin 2 × Fin (4*K*D+1) :=
    (⟨val z i % 2, Nat.mod_lt _ (by decide)⟩, ⟨val z i / W, bin_le z i⟩)
  refine ⟨color, fun x y h => ⟨fun i => ?_,fun i => ?_⟩⟩
  · have hp : val x i % 2 = val y i % 2 := congrArg (fun q => q.1.val) (congrFun h i)
    have hx := val_eq x i; have hy := val_eq y i
    exact ⟨(v x i + v y i)/2, by omega⟩
  · have hb : val x i / W = val y i / W := congrArg (fun q => q.2.val) (congrFun h i)
    have hx := val_eq x i; have hy := val_eq y i
    have h₁ := Nat.mod_add_div (val x i) W
    have h₂ := Nat.mod_add_div (val y i) W
    rw [hb] at h₁
    have h₃ := Nat.mod_lt (val x i) hW
    have h₄ := Nat.mod_lt (val y i) hW
    omega

/-- Existence of a doubled vector if every coordinate is even. -/
theorem exists_half_coords {R : Type*} [AddCommGroup R] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ R) (x y : R)
    (he : ∀ i, Even (b.repr x i + b.repr y i)) : ∃ m : R, x+y = m+m := by
  choose m hm using he
  refine ⟨b.equivFun.symm m, b.equivFun.injective ?_⟩
  simp only [map_add, LinearEquiv.apply_symm_apply]
  exact funext hm

/-- Equality of two coarse colors on both branches of a quadratic sum lifts
matching oriented middle points and rescaled difference vectors *jointly and
exactly*, not merely modulo the residue characteristic. The palette size `Q`
is constant in the prime. The input `V` consists of denominator-cleared
inverse multipliers from any fixed finite table, possibly including orientations. -/
theorem exists_global_lift_hue {R : Type*} [CommRing R] {d C : ℕ} (hd : 0 < d)
    (b : Module.Basis (Fin d) ℤ R) {I : Type*} [Fintype I] (V : I → R)
    (hs : ∀ (p : ℕ) (π : R →+* ZMod p) (x : R) (H : ℕ),
      x ≠ 0 → π x = 0 → (∀ i, (b.repr x i).natAbs ≤ H) → p ≤ C*H^d) :
    ∃ K Q P : ℕ, 0 < K ∧ 0 < Q ∧ ∀ p ≥ P, p.Prime → (2 : ZMod p) ≠ 0 →
    ∀ π : R →+* ZMod p, ∃ (L : ZMod p → R) (hue : ZMod p → Fin Q),
      (∀ z, π (L z) = z) ∧ (∀ z i, (b.repr (L z) i).natAbs ≤ K * Nat.nthRoot d p) ∧
      ∀ i j a a' v v', hue a = hue a' → hue v = hue v' →
        a+a' = v+v' → π (V i)*(a-a') = π (V j)*(v-v') →
        L a + L a' = L v + L v' ∧ V i * (L a - L a') = V j * (L v - L v') := by
  classical
  obtain ⟨K,hK,core⟩ := exists_basis_lift hd b hs
  obtain ⟨T,hT,hop⟩ := exists_op_bound b (fun i => LinearMap.mulLeft ℤ (V i))
  let D := 4*(C+1)*(T+1)
  have hD : 0 < D := by dsimp [D]; positivity
  let U := Fin d → Fin 2 × Fin (4*K*D+1)
  haveI : Inhabited U := ⟨fun _ => (0, 0)⟩
  refine ⟨K,Fintype.card U, D^d, hK, Fintype.card_pos, fun p hP hp h2 π => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hD' : 4*(C+1) ≤ D := by
    dsimp [D]; nlinarith
  obtain ⟨L,sec,bd,hm⟩ := core p ((Nat.pow_le_pow_left hD' d).trans hP) hp π
  let ν (x : ZMod p) (i : Fin d) := b.repr (L x) i
  let N := Nat.nthRoot d p
  let W := N / D
  have hN : D≤N := (Nat.le_nthRoot_iff hd.ne').mpr hP
  have hW : 0<W := Nat.div_pos hN hD
  obtain ⟨H,hH⟩ := exists_coarse_hue hD hN ν bd
  refine ⟨L,fun x => Fintype.equivFin U (H x),sec,bd,?_⟩
  intro i j a a' v v' ha hv hm' hδ
  obtain ⟨hAx,dA⟩ := hH a a' ((Fintype.equivFin U).injective ha)
  obtain ⟨hVx,dV⟩ := hH v v' ((Fintype.equivFin U).injective hv)
  constructor
  · obtain ⟨m,hpm⟩ := exists_half_coords b (L a) (L a') hAx
    obtain ⟨n,hpn⟩ := exists_half_coords b (L v) (L v') hVx
    have h1 := congrArg π hpm
    have h2' := congrArg π hpn
    simp only [map_add,sec] at h1 h2'
    have eqmn : π m = π n := by
      apply mul_left_cancel₀ h2
      rw [two_mul,two_mul,←h1,←h2',hm']
    rw [hpm,hpn,←hm a a' m hpm,eqmn,hm v v' n hpn]
  · apply sub_eq_zero.mp
    let z := V i * (L a - L a') - V j * (L v - L v')
    have hz : π z = 0 := by simp [z, sec,hδ]
    have opbd (s : I) (x y : ZMod p) (hxy : ∀ r, (ν x r-ν y r).natAbs ≤ W) (r : Fin d) :
        (b.repr (V s * (L x-L y)) r).natAbs ≤ T*W :=
      hop s W (L x-L y) (by simpa [ν,Finsupp.sub_apply] using hxy) r
    by_contra hn
    have le := hs p π z (2*T*W) hn hz (fun r => by
      dsimp [z]; rw [map_sub,Finsupp.sub_apply]
      exact (Int.natAbs_sub_le ..).trans <| by
        have h₁ := opbd i a a' dA r; have h₂ := opbd j v v' dV r
        nlinarith)
    have hNpow : N^d ≤ p := Nat.pow_nthRoot_le_iff.mpr <| Or.inl hd.ne'
    have hC : C < (C+1)^d := by exact (Nat.lt_succ_self _).trans_le <| Nat.le_pow hd
    have hmul : (C+1)*(2*T*W) ≤ N := le_trans (show _ ≤ D*W by
      dsimp [D]; ring_nf; omega) (Nat.mul_div_le _ _)
    have hlt : C*(2*T*W)^d < p := calc
      C*(2*T*W)^d < (C+1)^d*(2*T*W)^d := Nat.mul_lt_mul_of_pos_right hC (by positivity)
      _ ≤ N^d := by rw [←mul_pow]; exact Nat.pow_le_pow_left hmul d
      _ ≤ p := hNpow
    omega

end
end Erdos66.HueLift
