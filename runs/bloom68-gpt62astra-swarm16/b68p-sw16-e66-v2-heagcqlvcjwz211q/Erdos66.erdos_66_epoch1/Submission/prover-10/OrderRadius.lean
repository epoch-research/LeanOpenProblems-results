import Submission.BalancedLift

/-! # Kernel spacing for reductions of a finite free integral order

An element in the kernel of a ring map to `ZMod p` has norm divisible by `p`.
The determinant formula bounds its norm by a constant times the `e`th power
of the coordinate size (`e` is the rank over the integers). The order need not
be integrally closed.
-/

namespace Erdos66.BalancedLift

open Finset Module Matrix

variable {O : Type*} [CommRing O] {e : ℕ}

/-- Reduction in a fixed integer basis. -/
noncomputable def reduce {p : ℕ} (b : Basis (Fin e) ℤ O) (ρ : O →+* ZMod p) :
    Vec e →+ ZMod p := ρ.toAddMonoidHom.comp b.equivFun.symm.toAddMonoidHom

@[simp] lemma reduce_apply {p : ℕ} (b : Basis (Fin e) ℤ O) (ρ : O →+* ZMod p) (v : Vec e) :
    reduce b ρ v = ρ (b.equivFun.symm v) := rfl

/-- The norm divisibility statement is valid for any reduction map, since
`det(x*)·1` belongs to the image of multiplication by `x` (adjugate identity). -/
lemma dvd_norm_of_kernel {p : ℕ} (b : Basis (Fin e) ℤ O) (ρ : O →+* ZMod p)
    {x : O} (hx : ρ x = 0) : (p : ℤ) ∣ Algebra.norm ℤ x := by
  let M := Algebra.leftMulMatrix b x
  let y := b.equivFun.symm (M.adjugate *ᵥ b.equivFun 1)
  have hxy : x * y = M.det • (1 : O) := by
    apply b.equivFun.injective
    have mulV : b.equivFun (x*y) = M *ᵥ b.equivFun y := by
      simpa [Basis.equivFun_apply] using (Algebra.leftMulMatrix_mulVec_repr b x y).symm
    rw [mulV, show b.equivFun y = _ from b.equivFun.apply_symm_apply _]
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,map_smul]
  have hmod := congrArg ρ hxy.symm
  simp only [zsmul_eq_mul, mul_one, map_intCast, map_mul, hx, zero_mul] at hmod
  rw [Algebra.norm_eq_matrix_det b]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod

lemma abs_det_le {M : Matrix (Fin e) (Fin e) ℤ} {H : ℕ} (h : ∀ i j, |M i j| ≤ H) :
    |M.det| ≤ (e.factorial:ℤ) * H^e := by
  classical
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin e), (H : ℤ)^e := by
      refine sum_le_sum fun σ _ ↦ ?_
      have hu : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
      simp only [Int.cast_id,abs_mul,hu,one_mul,Finset.abs_prod]
      simpa using (prod_le_prod (s:=Finset.univ)
        (g:=fun _ : Fin e ↦ (H:ℤ)) (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ h (σ i) i))
    _ = _ := by simp [Fintype.card_perm]

/-- A fixed multiplication table gives a uniform absolute bound for norms. -/
lemma exists_norm_bound (b : Basis (Fin e) ℤ O) :
    ∃ C : ℕ, 0 < C ∧ ∀ (v : Vec e) (B : ℕ), (∀ i, |v i| ≤ B) →
      |Algebra.norm ℤ (b.equivFun.symm v)| ≤ (C:ℤ)*B^e := by
  classical
  let entry (i j k : Fin e) := ((Algebra.leftMulMatrix b (b k)) i j).natAbs
  let T := (∑ i : Fin e, ∑ j : Fin e, ∑ k : Fin e, entry i j k)+1
  have hT (i j k : Fin e) : |(Algebra.leftMulMatrix b (b k)) i j| ≤ (T:ℤ) := by
    rw [←Int.natCast_natAbs,Int.ofNat_le]
    dsimp [T]
    apply le_trans _ (Nat.le_succ _)
    calc
      _ ≤ ∑ c, entry i j c := single_le_sum (fun c _ ↦ Nat.zero_le (entry i j c)) (mem_univ k)
      _ ≤ ∑ d, ∑ c, entry i d c := single_le_sum (fun d _ ↦ Nat.zero_le (∑ c, entry i d c)) (mem_univ j)
      _ ≤ _ := single_le_sum (fun f _ ↦ Nat.zero_le (∑ d, ∑ c, entry f d c)) (mem_univ i)
  let C := e.factorial*(e*T)^e + 1
  refine ⟨C,Nat.zero_lt_succ _,fun v B hv ↦ ?_⟩
  have hentry (i j : Fin e) : |(Algebra.leftMulMatrix b (b.equivFun.symm v)) i j| ≤
      ((e*T*B:ℕ):ℤ) := by
    rw [Basis.equivFun_symm_apply,map_sum,Matrix.sum_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _k : Fin e, (B:ℤ)*T := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [show (Algebra.leftMulMatrix b) (v k • b k) = v k • (Algebra.leftMulMatrix b) (b k) from (Algebra.leftMulMatrix b).toLinearMap.map_smul _ _, Matrix.smul_apply, zsmul_eq_mul, Int.cast_id,abs_mul]
        exact mul_le_mul (hv _) (hT _ _ _) (abs_nonneg _) (Int.natCast_nonneg _)
      _ = _ := by simp; ring
  rw [Algebra.norm_eq_matrix_det b]
  refine (abs_det_le hentry).trans ?_
  simp only [C,Nat.cast_mul,Nat.cast_pow,Nat.cast_succ,mul_pow]
  ring_nf
  linarith [show (0:ℤ) ≤ (B:ℤ)^e by positivity]

/-- Selection of a box width satisfying both separation and density constraints. -/
lemma exists_box_width {p e C : ℕ} (he : 0 < e) (hC : 0 < C) (hp : C < p) :
    ∃ B, 0 < B ∧ C*B^e < p ∧ p ≤ (2*C)*((B+1)^e-1)+1 := by
  have hfit : ∃ j : ℕ, p ≤ C*(j+1)^e := by
    refine ⟨p, ?_⟩
    calc p ≤ (p+1)^e := (Nat.le_succ _).trans (Nat.le_pow he)
         _ ≤ _ := Nat.le_mul_of_pos_left _ hC
  let B := Nat.find hfit
  have hlarge : p ≤ C*(B+1)^e := Nat.find_spec hfit
  have hpos : 0 < B := by
    by_contra! hh
    have hB : B=0 := by omega
    rw [hB] at hlarge
    norm_num at hlarge
    omega
  have hsmall : C*B^e < p := by
    have hfail := Nat.find_min hfit (m:=B-1) (show B-1 < B by omega)
    simpa [Nat.sub_add_cancel hpos] using hfail
  refine ⟨B,hpos,hsmall,hlarge.trans ?_⟩
  have hh : 2 ≤ (B+1)^e := (show 2 ≤ B+1 by omega).trans (Nat.le_pow he)
  calc
    C*(B+1)^e ≤ C*(2*((B+1)^e-1)) := Nat.mul_le_mul_left C (by omega)
    _ ≤ _ := by rw [←Nat.mul_assoc,Nat.mul_comm C 2]; omega

variable [IsDomain O]

/-- Uniform separation, independent of the chosen residue map. -/
lemma exists_kernel_constant (b : Basis (Fin e) ℤ O) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p : ℕ} (ρ : O →+* ZMod p) {B : ℕ}, C*B^e < p →
      ∀ v, reduce b ρ v=0 → (∀ i, |v i| ≤ B) → v=0 := by
  obtain ⟨C,hC,hbound⟩ := exists_norm_bound b
  refine ⟨C,hC,fun {p} ρ {B} hB v hv hvB ↦ ?_⟩
  let x := b.equivFun.symm v
  have hdx := dvd_norm_of_kernel b ρ (x:=x) hv
  have hab := Int.natAbs_dvd_natAbs.mpr hdx
  rw [Int.natAbs_natCast] at hab
  by_contra! hne
  have hxne : x ≠ 0 := fun hx ↦ hne (b.equivFun.symm.injective (hx.trans (map_zero _).symm))
  have hpos : 0 < (Algebra.norm ℤ x).natAbs := by
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis b).mpr hxne))
  have hle := Nat.le_of_dvd hpos hab
  have hc : (p:ℤ) ≤ |Algebra.norm ℤ x| := by
    rw [←Int.natCast_natAbs]; exact_mod_cast hle
  have hd : (C:ℤ)*B^e < p := by exact_mod_cast hB
  exact (not_lt_of_ge (hc.trans (hbound v B hvB))) hd

/-- Uniformly for every sufficiently large prime `p` and every reduction map into
`ZMod p`, the centered lifts have size at most a constant times `p^(1/e)`. -/
theorem exists_order_lifts (he : 0 < e) (b : Basis (Fin e) ℤ O) :
    ∃ C : ℕ, 0 < C ∧ ∀ p > C, ∀ (_hp : Nat.Prime p) (ρ : O →+* ZMod p),
      ∃ B : ℕ, 0 < B ∧ B^e < p ∧
        (∀ v : Vec e, reduce b ρ v=0 → (∀ i, |v i| ≤ B) → v = 0) ∧
        ∃ lift : ZMod p → Vec e, (∀ a, reduce b ρ (lift a)=a) ∧
          (∀ a i, |lift a i| ≤ (2*e*C:ℕ)*B) ∧
          ∀ a d z, lift a + lift d = z+z → lift (reduce b ρ z) = z := by
  obtain ⟨C,hC,hsep⟩ := exists_kernel_constant b
  refine ⟨C,hC,fun p hlt hp ρ ↦ ?_⟩
  obtain ⟨B,hB,hBp,hbig⟩ := exists_box_width he hC hlt
  have hsep' := hsep ρ hBp
  refine ⟨B,hB,(Nat.le_mul_of_pos_left _ hC).trans_lt hBp,hsep', ?_⟩
  obtain ⟨l,h₁,h₂,h₃⟩ := exists_lift hp (reduce b ρ) (exists_injective_box_of_separated _ hsep') hbig
  refine ⟨l,h₁,fun a i ↦ (h₂ a i).trans_eq ?_,h₃⟩
  push_cast; ring

end Erdos66.BalancedLift
