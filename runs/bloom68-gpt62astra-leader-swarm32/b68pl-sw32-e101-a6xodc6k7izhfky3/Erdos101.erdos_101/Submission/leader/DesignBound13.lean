import Mathlib


namespace Erdos101.DesignBound
open Set Finset
variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq c]


theorem one_sided_balance (w : r → c → ℝ) (hw : ∀ i j, 0 ≤ w i j) (p : r → c)
    (hp : ∀ i, 0 < w i (p i)) (k : ℕ) (hk : 0 < k)
    (hc : ∀ j, k ≤ (Finset.univ.filter (fun i : r => p i = j)).card) :
    ∃ u : c → ℝ, (∀ j, 0 < u j) ∧
      ∀ j, (k:ℝ)/4 ≤ ∑ i, (w i j * u j)/(∑ h, w i h * u h) := by
  classical
  let U := {u : c → ℝ // ∀ j, 0 < u j}
  let D (u : U) (i : r) := ∑ h, w i h * u.1 h
  let b (u : U) (i : r) (j : c) := w i j * u.1 j / D u i
  have wei (u:U) (i:r) (j:c) : 0 ≤ w i j*u.1 j := mul_nonneg (hw ..) (u.2 j).le
  have hh (u:U) (i:r) (j:c) : w i j*u.1 j ≤ D u i := Finset.single_le_sum (fun h _ => wei u i h) (Finset.mem_univ j)
  have hd (u:U) (i:r) : 0 < D u i := (mul_pos (hp i) (u.2 (p i))).trans_le (hh u i (p i))
  have hb (u:U) (i:r) (j:c) : 0 ≤ b u i j := div_nonneg (wei ..) (hd ..).le
  have hbp (u:U) (i:r) : 0 < b u i (p i) := div_pos (mul_pos (hp i) (u.2 (p i))) (hd ..)
  have hbu (u:U) (i:r) (j:c) : b u i j ≤ 1 := (div_le_one (hd ..)).mpr (hh ..)
  let score (u:U) := ∑ i, Real.log (b u i (p i))
  let S := range score
  have s0 : S.Nonempty := ⟨_,mem_range_self (⟨fun _ => 1, fun _ => one_pos⟩ : U)⟩
  have sb : BddAbove S := ⟨0,fun _ ⟨u,hu⟩ => hu ▸ Finset.sum_nonpos (fun i _ => Real.log_nonpos (hb ..) (hbu ..))⟩
  have kpos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨_,⟨u,rfl⟩,hne⟩ := exists_lt_of_lt_csSup s0 (sub_lt_self _ (show 0 < (k:ℝ)/4 by positivity))
  refine ⟨u.1,u.2,fun j => ?_⟩
  change _ ≤ ∑ i, b u i j
  by_contra! hlow
  let cst (h:c) : ℝ := if h=j then 2 else 1
  have hcp (h:c) : 0 < cst h := by simp [cst]; split_ifs <;> norm_num
  let v : U := ⟨fun h => cst h * u.1 h, fun h => mul_pos (hcp h) (u.2 h)⟩
  have dv (i:r) : D v i = D u i * (1+b u i j) := by
    have t (h:c) : w i h*v.1 h = w i h*u.1 h + if h=j then w i h*u.1 h else 0 := by
      dsimp [v,cst]; split_ifs <;> ring
    simp only [D, t, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change D u i + _ = _
    dsimp only [b]
    field_simp [ne_of_gt (hd u i)]
    dsimp only [D]; ring
  have hs (i:r) : Real.log (b v i (p i)) = Real.log (b u i (p i)) +
      (if p i=j then Real.log 2 else 0) - Real.log (1+b u i j) := by
    have heq : b v i (p i) = b u i (p i) * cst (p i) / (1+b u i j) := by
      dsimp only [b, v]; change _ / D v i = _
      rw [dv]; simp only [b, div_eq_mul_inv, mul_inv_rev]; ring
    have hs : 0 < 1+b u i j := by linarith [hb u i j]
    rw [heq, Real.log_div (ne_of_gt (mul_pos (hbp ..) (hcp ..))) hs.ne',
      Real.log_mul (hbp ..).ne' (hcp ..).ne']
    split_ifs <;> simp_all only [cst, ite_true, ite_false, Real.log_one, add_zero]
  have bs : (∑ i, Real.log (1+b u i j)) ≤ ∑ i, b u i j :=
    Finset.sum_le_sum fun i _ => by simpa using Real.log_le_sub_one_of_pos (show 0<1+b u i j by linarith [hb u i j])
  have piv : (∑ i, if p i=j then Real.log 2 else 0) = (Finset.univ.filter (fun i : r => p i = j)).card * Real.log 2 := by
    rw [← Finset.sum_filter]; simp
  have eq : score v = score u + ((Finset.univ.filter (fun i : r => p i = j)).card:ℝ)*Real.log 2 - (∑ i, Real.log (1+b u i j)) := by
    simp only [score, hs, Finset.sum_sub_distrib, Finset.sum_add_distrib, piv]
  have hc' : (k:ℝ) ≤ (Finset.univ.filter (fun i : r => p i = j)).card := by exact_mod_cast hc j
  have loglb : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbonus : (k:ℝ)/2 ≤ ((Finset.univ.filter (fun i : r => p i = j)).card:ℝ)*Real.log 2 := by
    rw [div_eq_mul_inv]
    gcongr; linarith
  have htop' : score v ≤ sSup S := le_csSup sb ⟨v,rfl⟩
  linarith


theorem nullity_sq_bound (M : Matrix c c ℂ) (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hd : ∀ j, a ≤ ‖M j j‖) (ho : ∀ j h, h ≠ j → ‖M j h‖ ≤ b) :
    (Fintype.card c - M.rank : ℕ) * a^2 ≤ ((Fintype.card c : ℝ)*b)^2 := by
  classical
  let e := (EuclideanSpace.equiv c ℂ).toLinearEquiv
  let f := M.mulVecLin.comp e.toLinearMap
  let K := f.ker
  let m := Module.finrank ℂ K
  let v (h : Fin m) : EuclideanSpace ℂ c := (stdOrthonormalBasis ℂ K h : K)
  have hv : Orthonormal ℂ v := by
    change Orthonormal ℂ (K.subtypeₗᵢ ∘ (stdOrthonormalBasis ℂ K))
    exact K.subtypeₗᵢ.orthonormal_comp_iff.mpr (stdOrthonormalBasis ℂ K).orthonormal
  have hf (h:Fin m) : M.mulVec (v h).ofLp = 0 := (stdOrthonormalBasis ℂ K h).2
  have hr := f.finrank_range_add_finrank_ker
  rw [show f.range = M.mulVecLin.range from LinearMap.range_comp_of_range_eq_top _ e.range,
    finrank_euclideanSpace] at hr
  change M.rank + m = _ at hr
  have hm : Fintype.card c - M.rank = m := by omega
  rw [hm]
  let row (j:c) := WithLp.toLp 2 (fun l => if l=j then 0 else star (M j l))
  have inn (j:c) (h:Fin m) : ‖inner ℂ (v h) (row j)‖ = ‖M j j‖ * ‖(v h).ofLp j‖ := by
    have hh := congrFun (hf h) j
    change ∑ l, M j l * (v h).ofLp l = 0 at hh
    have hs (l:c) : M j l * (v h).ofLp l =
        (v h).ofLp l * star ((row j).ofLp l) + if l=j then M j l * (v h).ofLp l else 0 := by
      dsimp [row]; split_ifs <;> simp [mul_comm]
    rw [Finset.sum_congr rfl (fun i _ => hs i), Finset.sum_add_distrib, Finset.sum_ite_eq'] at hh
    simp only [Finset.mem_univ, if_true] at hh
    have hinner : inner ℂ (row j) (v h) = -(M j j * (v h).ofLp j) := eq_neg_of_add_eq_zero_left hh
    rw [norm_inner_symm, hinner, norm_neg, norm_mul]
  have hbess (j:c) : ∑ h, a^2 * ‖(v h).ofLp j‖^2 ≤ (Fintype.card c:ℝ)*b^2 := calc
    _ ≤ ∑ h, ‖inner ℂ (v h) (row j)‖^2 := Finset.sum_le_sum fun h _ => by
      rw [inn,mul_pow]; gcongr; exact hd _
    _ ≤ ‖row j‖^2 := hv.sum_inner_products_le (row j)
    _ = ∑ l, ‖(row j).ofLp l‖^2 := EuclideanSpace.norm_sq_eq _
    _ ≤ ∑ _l : c, b^2 := Finset.sum_le_sum fun l _ => by
      dsimp [row]; split_ifs with he
      · simp [sq_nonneg]
      · change ‖star (M j l)‖ ^ 2 ≤ b ^ 2
        rw [norm_star]; gcongr; exact ho _ _ he
    _ = _ := by simp
  calc
    _ = ∑ h, a^2 * ‖v h‖^2 := by simp [hv.norm_eq_one]
    _ = ∑ j, ∑ h, a^2 * ‖(v h).ofLp j‖^2 := by
      simp_rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _j : c, (Fintype.card c:ℝ)*b^2 := Finset.sum_le_sum (fun j _ => hbess j)
    _ = _ := by simp; ring


theorem assigned_bound (A : Matrix r c ℂ) (p : r → c) (hp : ∀ i, A i (p i) ≠ 0)
    (k t : ℕ) (hk : 0 < k) (hc : ∀ j, k ≤ (Finset.univ.filter fun i => p i=j).card)
    (overlap : ∀ j h, h ≠ j → (Finset.univ.filter fun i => A i j ≠ 0 ∧ A i h ≠ 0).card ≤ t) :
    (Fintype.card c - A.rank : ℕ) * ((k:ℝ)/4)^2 ≤ ((Fintype.card c:ℝ)*t)^2 := by
  classical
  let w : r → c → ℝ := fun i j => ‖A i j‖^2
  have hw (i:r) (j:c) : 0 ≤ w i j := sq_nonneg _
  have hpw (i:r) : 0 < w i (p i) := sq_pos_of_pos (norm_pos_iff.mpr (hp i))
  obtain ⟨u,hu,hbal⟩ := one_sided_balance w hw p hpw k hk hc
  let D (i:r) := ∑ h, w i h * u h
  have dh (i:r) (j:c) : w i j*u j ≤ D i := Finset.single_le_sum (fun h _ => mul_nonneg (hw i h) (hu h).le) (Finset.mem_univ j)
  have hd (i:r) : 0 < D i := (mul_pos (hpw i) (hu _)).trans_le (dh i (p i))
  let B := Matrix.diagonal (fun i => ((Real.sqrt (D i))⁻¹:ℂ)) * A *
    Matrix.diagonal (fun j => (Real.sqrt (u j):ℂ))
  have nb (i:r) (j:c) : ‖B i j‖^2 = w i j * u j / D i := by
    simp only [B, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (hd i).le, Real.sq_sqrt (hu j).le]
    dsimp [w]; ring
  have nb1 (i:r) (j:c) : ‖B i j‖ ≤ 1 := by
    have ht : ‖B i j‖^2 ≤ 1 := (nb ..).trans_le ((div_le_one (hd ..)).mpr (dh ..))
    nlinarith [norm_nonneg (B i j)]
  have bzero (i:r) (j:c) (hh:A i j=0) : B i j=0 := by simp [B,Matrix.mul_diagonal,Matrix.diagonal_mul,hh]
  let M := B.conjTranspose * B
  have diag (j:c) : M j j = (↑(∑ i, ‖B i j‖^2) : ℂ) := by
    simp only [M,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have diag_ge (j:c) : (k:ℝ)/4 ≤ ‖M j j‖ := by
    rw [diag,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simpa only [nb, D] using hbal j
  have off (j h:c) (he:h≠j) : ‖M j h‖ ≤ t := calc
    _ ≤ ∑ i, ‖star (B i j)*B i h‖ := norm_sum_le _ _
    _ ≤ ∑ i, (if A i j ≠ 0 ∧ A i h ≠ 0 then (1:ℝ) else 0) := Finset.sum_le_sum (fun i _ => by
      rw [norm_mul,norm_star]; split_ifs with hc'
      · exact mul_le_one₀ (nb1 ..) (norm_nonneg _) (nb1 ..)
      · push Not at hc'
        by_cases hz : A i j = 0
        · simp [bzero _ _ hz]
        · simp [bzero _ _ (hc' hz)])
    _ = (Finset.univ.filter (fun i => A i j ≠ 0 ∧ A i h ≠ 0)).card := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by exact_mod_cast overlap j h he
  have rank_bound : M.rank ≤ A.rank :=
    (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  apply le_trans ?_ (nullity_sq_bound M ((k:ℝ)/4) t (by positivity) (by positivity) diag_ge off)
  gcongr

private theorem finite_type_point (R : Type*) [CommRing R] [Nontrivial R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] : Nonempty (R →ₐ[ℚ] ℂ) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : (R ⧸ m) →ₐ[ℚ] ℂ).comp (Ideal.Quotient.mkₐ ℚ m)⟩

omit [DecidableEq c] in

theorem complex_support {F : Type*} [Field F] [CharZero F] (A : Matrix r c F) :
    ∃ B : Matrix r c ℂ, B.rank ≤ A.rank ∧ ∀ i j, B i j=0 ↔ A i j=0 := by
  classical
  let K := A.mulVecLin.range
  let b := Module.finBasis F K
  have hcol (j:c) : A.col j ∈ K := by
    have hh := Submodule.subset_span (R:=F) (Set.mem_range_self (f := A.col) j)
    rwa [←Matrix.range_mulVecLin] at hh
  let v (j:c) : K := ⟨A.col j,hcol j⟩
  let I := Fin A.rank
  let U : Matrix r I F := fun i s => (b s:K).1 i
  let V : Matrix I c F := fun s j => (b.repr (v j)) s
  have hfact : U*V = A := by
    ext i j
    change ∑ h:I, U i h * V h j = A i j
    calc
      _ = ∑ s, (b.repr (v j)) s * ((b s:K).1 i) := Finset.sum_congr rfl (fun _ _ => mul_comm ..)
      _ = ((∑ s, (b.repr (v j)) s • b s):K).1 i := by simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
      _ = _ := congrArg (fun y:K => y.1 i) (b.sum_repr (v j))
  let S₁ := (Finset.univ : Finset (r × I)).image (fun z => U z.1 z.2)
  let S₂ := (Finset.univ : Finset (I × c)).image (fun z => V z.1 z.2)
  let S₃ := (Finset.univ : Finset (r × c)).image (fun z => (A z.1 z.2)⁻¹)
  let T := S₁ ∪ S₂ ∪ S₃
  let S := Algebra.adjoin ℚ (↑T : Set F)
  have hft : S.FG := ⟨T,rfl⟩
  have : Algebra.FiniteType ℚ S := S.fg_iff_finiteType.mp hft
  obtain ⟨φ⟩ := finite_type_point S
  let U' : Matrix r I S := fun i s => ⟨U i s,Algebra.subset_adjoin
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,s),Finset.mem_univ _,rfl⟩)) : U i s∈T)⟩
  let V' : Matrix I c S := fun s j => ⟨V s j,Algebra.subset_adjoin
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s,j),Finset.mem_univ _,rfl⟩)) : V s j∈T)⟩
  let W (i:r) (j:c) : S := ⟨(A i j)⁻¹,Algebra.subset_adjoin
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩) : (A i j)⁻¹∈T)⟩
  let B := U'.map φ * V'.map φ
  have hB (i:r) (j:c) : B i j = φ ((U'*V') i j) := by simp [B,Matrix.mul_apply,map_sum,map_mul]
  have hco (i:r) (j:c) : (((U'*V') i j:S):F) = A i j := by
    change S.val (∑ s, U' i s * V' s j) = A i j
    rw [map_sum]
    simp only [map_mul]
    exact congrFun (congrFun hfact i) j
  refine ⟨B,(Matrix.rank_mul_le_right _ _).trans (by simpa [I] using (V'.map φ).rank_le_card_height),fun i j => ?_⟩
  rw [hB]
  constructor
  · intro hz
    by_contra hn
    have he : (U'*V') i j * W i j = 1 := Subtype.ext (by simp [hco,W,hn])
    have he' := congrArg φ he
    simp [hz] at he'
  · intro hz
    have he : (U'*V') i j = 0 := Subtype.ext ((hco ..).trans hz)
    simp [he]

theorem assigned_bound_charZero {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (A : Matrix r c F) (p : r → c) (hp : ∀ i, A i (p i) ≠ 0)
    (k t : ℕ) (hk : 0 < k) (hc : ∀ j, k ≤ (Finset.univ.filter fun i => p i=j).card)
    (overlap : ∀ j h, h ≠ j → (Finset.univ.filter fun i => A i j ≠ 0 ∧ A i h ≠ 0).card ≤ t) :
    (Fintype.card c - A.rank : ℕ) * ((k:ℝ)/4)^2 ≤ ((Fintype.card c:ℝ)*t)^2 := by
  classical
  obtain ⟨B,hB,hs⟩ := complex_support A
  refine le_trans ?_ (assigned_bound B p (fun i hn => hp i ((hs ..).mp hn)) k t hk hc (by simpa only [ne_eq,hs] using overlap))
  gcongr


theorem presentation_bound {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (z : r → c →₀ F) (p : r → c) (hp : ∀ i, z i (p i) ≠ 0)
    (K k t : ℕ) (hk : 0 < k) (hn : Fintype.card c ≤ K*k)
    (hc : ∀ j, k ≤ (Finset.univ.filter fun i => p i=j).card)
    (overlap : ∀ j h, h ≠ j → (Finset.univ.filter fun i => z i j≠0 ∧ z i h≠0).card ≤ t) :
    Module.finrank F ((c →₀ F) ⧸ Submodule.span F (range z)) ≤ (4*t*K)^2 := by
  classical
  let A : Matrix r c F := fun i j => z i j
  have hr := assigned_bound_charZero A p hp k t hk hc overlap
  let e := Finsupp.linearEquivFunOnFinite F F c
  let N := Submodule.span F (range z)
  have hrow : Module.finrank F N = A.rank := calc
    _ = Module.finrank F (N.map e.toLinearMap) := (e.finrank_map_eq N).symm
    _ = Module.finrank F ↥(Submodule.span F (range (e ∘ z))) := by dsimp only [N]; rw [Submodule.map_span, range_comp]; rfl
    _ = A.transpose.rank := A.transpose.rank_eq_finrank_span_cols.symm
    _ = _ := Matrix.rank_transpose A
  have hdim := N.finrank_quotient_add_finrank
  rw [hrow, e.finrank_eq, Module.finrank_fintype_fun_eq_card] at hdim
  have heq : Fintype.card c - A.rank = Module.finrank F ((c→₀F) ⧸ N) := by omega
  rw [heq] at hr
  have hn' : (Fintype.card c:ℝ) ≤ (K:ℝ)*k := by exact_mod_cast hn
  have hright : ((Fintype.card c:ℝ)*t)^2 ≤ ((K:ℝ)*k*t)^2 := by gcongr
  have hgoal : (Module.finrank F ((c→₀F) ⧸ N) : ℝ) * ((k:ℝ)/4)^2 ≤ ((4:ℝ)*t*K)^2 * ((k:ℝ)/4)^2 := by
    refine (hr.trans hright).trans_eq ?_
    ring
  have hkp : 0 < ((k:ℝ)/4)^2 := by positivity
  exact_mod_cast (le_of_mul_le_mul_right hgoal hkp)


theorem ternary_bound {F : Type*} [Field F] [CharZero F] (u v w : r → c) (a b : r → F)
    (distinct : ∀ i, u i ≠ v i ∧ u i ≠ w i) (K k t : ℕ) (hk : 0 < k) (hn : Fintype.card c ≤ K*k)
    (hc : ∀ j, k ≤ (Finset.univ.filter fun i => u i = j).card)
    (overlap : ∀ j h, h ≠ j → (Finset.univ.filter fun i =>
      j ∈ ({u i,v i,w i} : Finset c) ∧ h ∈ ({u i,v i,w i} : Finset c)).card ≤ t) :
    let z : r → c →₀ F := fun i => Finsupp.single (u i) 1 - a i • Finsupp.single (v i) 1 - b i • Finsupp.single (w i) 1
    Module.finrank F ((c→₀F) ⧸ Submodule.span F (range z)) ≤ (4*t*K)^2 := by
  classical
  intro z
  have hz (i:r) (j:c) (hj:z i j ≠ 0) : j∈({u i,v i,w i}:Finset c) := by
    by_contra! hh
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hh
    exact hj (by simp [z,Ne.symm hh.1, Ne.symm hh.2.1, Ne.symm hh.2.2])
  apply presentation_bound z u ?_ K k t hk hn hc ?_
  · intro i; simp [z,Ne.symm (distinct i).1,Ne.symm (distinct i).2]
  · intro j h hj
    refine (Finset.card_le_card ?_).trans (overlap j h hj)
    intro i hi
    obtain ⟨hi,h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,hz _ _ h₁,hz _ _ h₂⟩

end Erdos101.DesignBound
