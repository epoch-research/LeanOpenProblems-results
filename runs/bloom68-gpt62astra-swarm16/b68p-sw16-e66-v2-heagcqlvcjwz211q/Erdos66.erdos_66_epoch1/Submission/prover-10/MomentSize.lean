import Submission.MomentNorm

/-! # Size of the moment color on coordinate boxes -/

noncomputable section
namespace Erdos66.Moment
open Finset Module MvPolynomial Matrix

variable {K : Type*} [Field K] [CharZero K]

theorem lin_image_bound {e : ℕ} (b : Basis (Fin e) ℚ K) {ι : Type*} (s : Finset ι) (a : ι → K) :
    ∃ C : ℕ, ∀ B : ℕ, 0 < B → ∃ S : Finset K, S.card ≤ C * B ^ e ∧
    ∀ z : ι → ℤ, (∀ i ∈ s, (z i).natAbs ≤ B) → (∑ i ∈ s, (z i : K) * a i) ∈ S := by
  classical
  let c (i : ι) (j : Fin e) : ℚ := b.repr (a i) j
  let m : ℕ := ∏ i ∈ s, ∏ j : Fin e, (c i j).den
  have hm : 0 < m := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (c i j).den_pos
  have hc i (hi : i ∈ s) j : (c i j).den ∣ m :=
    (Finset.dvd_prod_of_mem (fun j : Fin e => (c i j).den) (mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (c i j).den) hi)
  let w (i : ι) (j : Fin e) : ℤ := (m / (c i j).den : ℕ) * (c i j).num
  have hwm i (hi : i ∈ s) j : (w i j : ℚ) = m * c i j := by
    dsimp only [w]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero (hc i hi j)]
    rw [← (c i j).mul_den_eq_num]
    field_simp
  let L := ∑ i ∈ s, Finset.univ.sup fun j => (w i j).natAbs
  use (2*L+1)^e
  intro B hB
  let G : Finset (Fin e → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(L*B : ℕ) : ℤ) ((L*B : ℕ):ℤ)
  let f (g : Fin e → ℤ) : K := (1/(m:ℚ)) • ∑ j, (g j : ℚ) • b j
  refine ⟨G.image f, card_image_le.trans ?_, ?_⟩
  · have hh : (Finset.Icc (-(L*B:ℕ) : ℤ) ((L*B:ℕ):ℤ)).card = 2*(L*B)+1 := by
      rw [Int.card_Icc]; omega
    rw [show G.card = (2*(L*B)+1)^e by simp only [G, Fintype.card_piFinset, hh, Finset.prod_const, card_univ, Fintype.card_fin], ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  intro z hz
  let g (j : Fin e) : ℤ := ∑ i ∈ s, z i * w i j
  have hg (j) : (g j).natAbs ≤ L * B := calc
    _ ≤ ∑ i ∈ s, (z i * w i j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ i ∈ s, (Finset.univ.sup fun j => (w i j).natAbs) * B := Finset.sum_le_sum fun i hi => by
      rw [Int.natAbs_mul, Nat.mul_comm]; exact Nat.mul_le_mul (Finset.le_sup (f := fun j => (w i j).natAbs) (mem_univ j)) (hz i hi)
    _ = _ := (Finset.sum_mul ..).symm
  refine Finset.mem_image.mpr ⟨g,Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, ?_⟩
  · have hy : |g j| ≤ (L*B:ℕ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hg j
    exact abs_le.mp hy
  · apply b.ext_elem
    intro j
    simp only [f, map_smul, map_sum, Finsupp.smul_apply, Finset.sum_apply', Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    have hmul i : b.repr ((z i : K) * a i) j = (z i : ℚ) * c i j := by
      have hx : (z i : K) * a i = (z i : ℚ) • a i := by simp [Algebra.smul_def]
      rw [hx, map_smul]; rfl
    simp_rw [hmul]
    dsimp [g]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hwm i hi]
    field_simp

theorem poly_image_bound {e D : ℕ} (b : Basis (Fin e) ℚ K) {σ : Type*}
    (P : MvPolynomial σ K) (hP : P.totalDegree ≤ D) :
    ∃ C : ℕ, ∀ B : ℕ, 0 < B → ∃ S : Finset K, S.card ≤ C * B ^ (D * e) ∧
    ∀ z : σ → ℤ, (∀ i, (z i).natAbs ≤ B) → eval (fun i => (z i : K)) P ∈ S := by
  classical
  obtain ⟨C,hC⟩ := lin_image_bound b P.support (fun v => P.coeff v)
  refine ⟨C, fun B hB => ?_⟩
  obtain ⟨S,hS,h⟩ := hC (B^D) (pow_pos hB _)
  refine ⟨S,by simpa only [pow_mul] using hS,?_⟩
  intro z hz
  rw [eval_eq]
  let w (v : σ →₀ ℕ) : ℤ := ∏ i ∈ v.support, z i ^ v i
  have hw v (hv : v ∈ P.support) : (w v).natAbs ≤ B^D := calc
    _ = ∏ i ∈ v.support, (z i).natAbs ^ v i := by
      change Int.natAbsHom _ = _
      rw [map_prod]; simp
    _ ≤ ∏ i ∈ v.support, B ^ v i := Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left (hz i) _
    _ = _ := Finset.prod_pow_eq_pow_sum ..
    _ ≤ B^D := Nat.pow_le_pow_right hB ((le_totalDegree hv).trans hP)
  convert h w hw using 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [w]; push_cast; ring

def formPoly {d : ℕ} {σ : Type*} (T : Fin d → Matrix (Fin d) (Fin d) K) (u : K)
    (Y : Fin d → Fin d → MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ i : Fin d, MvPolynomial.C (u ^ (i:ℕ)) * (linMat (fun l => (T l).map MvPolynomial.C) (Y i)).det

lemma eval_formPoly {d : ℕ} {σ : Type*} (T : Fin d → Matrix (Fin d) (Fin d) K) (u : K)
    (Y : Fin d → Fin d → MvPolynomial σ K) (x : σ → K) :
    eval x (formPoly T u Y) = weightedDet T u (fun i j => eval x (Y i j)) := by
  simp only [formPoly, weightedDet, map_sum, map_mul, eval_C, RingHom.map_det, map_linMat]
  apply Finset.sum_congr rfl
  intro i _
  congr 3
  funext j
  ext v w
  simp [RingHom.mapMatrix_apply]

lemma totalDegree_det_le {σ : Type*} {d : ℕ} (M : Matrix (Fin d) (Fin d) (MvPolynomial σ K))
    (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ d := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro f _
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with hf | hf
  · rw [hf, one_smul]
    exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (g := fun _ => 1) fun i _ => h _ _).trans_eq (by simp))
  · rw [hf, Units.neg_smul, one_smul]
    simpa using (totalDegree_finsetProd Finset.univ (fun i => M (f i) i)).trans
      ((Finset.sum_le_sum (g := fun _ => 1) fun i _ => h _ _).trans_eq (by simp))

lemma totalDegree_formPoly {d : ℕ} {σ : Type*} (T : Fin d → Matrix (Fin d) (Fin d) K) (u : K)
    (Y : Fin d → Fin d → MvPolynomial σ K) (h : ∀ i j, (Y i j).totalDegree ≤ 1) :
    (formPoly T u Y).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le; intro i _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_det_le
  intro j k
  simp only [linMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply totalDegree_finsetSum_le; intro l _
  exact (totalDegree_mul ..).trans (by simpa using h i l)

def oddDeg {m : ℕ} (i : Fin m) := 2*(i:ℕ)+1
instance {m : ℕ} (i : Fin m) : NeZero (oddDeg i) := ⟨by simp [oddDeg]⟩

abbrev BlockIndex (m : ℕ) := (i : Fin m) × Fin (oddDeg i) × Fin (oddDeg i)
abbrev blockCount (m : ℕ) := Fintype.card (BlockIndex m)

lemma blockCount_eq (m : ℕ) : blockCount m = ∑ i : Fin m, (2*(i:ℕ)+1)^2 := by
  rw [blockCount, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_prod]
  trans oddDeg i * oddDeg i
  · congr 1 <;> apply Fintype.card_fin
  · simp [oddDeg, pow_two]

lemma cube_le_blockCount (m : ℕ) : m^3 ≤ blockCount m := by
  rw [blockCount_eq]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

private noncomputable def unpack {m : ℕ} {S : Type*} (z : Fin (blockCount m) → S) (i : Fin m)
    (j k : Fin (oddDeg i)) := z ((Fintype.equivFin (BlockIndex m)) ⟨i,j,k⟩)

structure Color (K : Type*) [Field K] [CharZero K] (m : ℕ) where
  col : (Fin (blockCount m) → K) → K
  mirror_bound (z v : Fin (blockCount m) → K) (hv : v ≠ 0) (S : Finset K)
    (hS : ∀ a ∈ S, col (z+a•v) = col (z-a•v)) : S.card ≤ 2*m
  box_bound {e : ℕ} (b : Basis (Fin e) ℚ K) (f : Fin e → K) :
    ∃ C : ℕ, ∀ B : ℕ, 0 < B → ∃ S : Finset K, S.card ≤ C * B ^ (2*m*e) ∧
    ∀ z : Fin (blockCount m) → Fin e → ℤ, (∀ i j, (z i j).natAbs ≤ B) →
      col (fun i => ∑ j, (z i j : K) * f j) ∈ S

theorem nonempty_color (K : Type*) [Field K] [NumberField K] (m : ℕ) : Nonempty (Color K m) := by
  classical
  choose T u F hf using fun i : Fin m => numberField_exists_form K (oddDeg i)
  have hodd (i : Fin m) : Odd (oddDeg i) := ⟨i.val, rfl⟩
  have hmono : StrictMono (@oddDeg m) := by intro a b hab; simp [oddDeg]; exact hab
  have hbnd (i : Fin m) : oddDeg i ≤ 2*m := by have := i.isLt; dsimp [oddDeg]; omega
  refine ⟨⟨fun z => palette F (unpack z), ?_, ?_⟩⟩
  · intro z v hv S hS
    refine card_mirror_le F hodd hmono hbnd (unpack z) (unpack v) ?_ S hS
    intro h
    apply hv
    funext x
    obtain ⟨⟨i,j,k⟩,rfl⟩ := (Fintype.equivFin (BlockIndex m)).surjective x
    exact congrFun (congrFun (congrFun h i) j) k
  · intro e b f
    let Y (i : Fin (blockCount m)) : MvPolynomial (Fin (blockCount m) × Fin e) K :=
      ∑ j, X (i,j) * C (f j)
    have hY (i) : (Y i).totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le; intro j _
      exact (totalDegree_mul ..).trans (by simp)
    let P := ∑ i : Fin m, formPoly (T i) (u i) (unpack Y i)
    have hP : P.totalDegree ≤ 2*m := totalDegree_finsetSum_le fun i _ =>
      (totalDegree_formPoly _ _ _ (fun j k => hY _)).trans (hbnd i)
    obtain ⟨U,hU⟩ := poly_image_bound b P hP
    refine ⟨U,fun B hB => ?_⟩
    obtain ⟨S,hcard,hS⟩ := hU B hB
    refine ⟨S,hcard,?_⟩
    intro z hz
    have hh := hS (fun p => z p.1 p.2) (fun p => hz _ _)
    simp only [P, map_sum, eval_formPoly, unpack, Y, map_mul, eval_X, eval_C] at hh
    simp only [palette, hf]
    exact hh

end Erdos66.Moment