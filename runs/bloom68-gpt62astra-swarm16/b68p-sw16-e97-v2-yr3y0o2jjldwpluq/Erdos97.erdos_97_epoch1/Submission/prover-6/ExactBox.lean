import FormalConjecturesUtil

/-! A quadratic root certificate using an exact inverse of the Jacobian. -/
namespace E97Exact
open scoped NNReal Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
lemma row_bound (A : Matrix I I ℝ) (v : I → ℝ) {d : ℝ} (hv : ∀ i, |v i| ≤ d) (i : I) :
    |(A *ᵥ v) i| ≤ (∑ j, |A i j|) * d := by
  rw [Finset.sum_mul]; apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum; intro j _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

lemma row_bound' (A : Matrix I I ℝ) {v : I → ℝ} {d a : ℝ} (hd : 0 ≤ d)
    (hA : ∀ i, ∑ j, |A i j| ≤ a) (hv : ∀ i, |v i| ≤ d) (i : I) : |(A *ᵥ v) i| ≤ a * d :=
  (row_bound A v hv i).trans (mul_le_mul_of_nonneg_right (hA i) hd)

lemma root (H L J K : Matrix I I ℝ) (C F : I → ℝ) (e κ α β s : ℝ)
    (he : 0 < e) (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hj : ∀ i j, J i j = 2*((H *ᵥ C) i)*H i j + 6*((L *ᵥ C) i)*L i j)
    (hF : ∀ i, F i = ((H *ᵥ C) i)^2 + 3*((L *ᵥ C) i)^2 - s) (hJK : J*K=1)
    (hH : ∀ i, ∑ j, |H i j| ≤ α) (hL : ∀ i, ∑ j, |L i j| ≤ β)
    (hK : ∀ i, ∑ j, |K i j| ≤ κ) (hb : ∀ i, |(K *ᵥ F) i| ≤ e/2)
    (hsmall : 4*e*κ*(α^2+3*β^2) ≤ 1) :
    ∃ z : I → ℝ, (∀ i, |z i-C i|≤e) ∧ ∀ i, ((H *ᵥ z) i)^2+3*((L *ᵥ z) i)^2=s := by
  let q (x : I → ℝ) (i : I) := ((H *ᵥ x) i)^2+3*((L *ᵥ x) i)^2
  let B := Metric.closedBall (0 : I→ℝ) 1
  have memB (x : I→ℝ) : x∈B ↔ ∀ i, |x i|≤1 := by
    simp only [B, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : 0≤(1:ℝ)), Real.norm_eq_abs]
  have bound {A : Matrix I I ℝ} {a : ℝ} (hA : ∀ i, ∑ j, |A i j|≤a) {x : I→ℝ} (hx:x∈B) (i:I) : |(A *ᵥ x) i|≤a := by
    simpa using row_bound' A (by norm_num : 0≤(1:ℝ)) hA ((memB _).1 hx) i
  have qb {x : I→ℝ} (hx:x∈B) (i:I) : |q x i|≤α^2+3*β^2 := by
    dsimp [q]; rw [abs_of_nonneg (by positivity)];
    have ha:=bound hH hx i; have ha':=bound hL hx i
    nlinarith [sq_abs ((H *ᵥ x) i), sq_abs ((L *ᵥ x) i), mul_nonneg (sub_nonneg.mpr ha) (add_nonneg hα (abs_nonneg ((H *ᵥ x) i))), mul_nonneg (sub_nonneg.mpr ha') (add_nonneg hβ (abs_nonneg ((L *ᵥ x) i)))]
  let f (x : I → ℝ) := -(e⁻¹ • (K *ᵥ F)) - e • (K *ᵥ q x)
  have hmap : Set.MapsTo f B B := by
    intro x hx; apply (memB _).2; intro i
    change |-(e⁻¹*(K *ᵥ F) i)-e*(K *ᵥ q x) i|≤1
    apply (abs_sub ..).trans; rw [abs_neg, abs_mul, abs_mul, abs_of_pos he, abs_of_pos (inv_pos.mpr he)]
    have hb':=mul_le_mul_of_nonneg_left (hb i) (inv_pos.mpr he).le
    have hb0 : e⁻¹*(e/2)=(1:ℝ)/2 := by field_simp
    rw [hb0] at hb'; have hq:=row_bound' K (by positivity : 0≤α^2+3*β^2) hK (qb hx) i
    nlinarith [mul_le_mul_of_nonneg_left hq he.le]
  have hcontr : ContractingWith (1/2:ℝ≥0) (hmap.restrict f B B) := by
    constructor
    · norm_num
    apply LipschitzWith.of_dist_le_mul; intro xx yy
    let x : I→ℝ := xx.val; let y : I→ℝ := yy.val
    let d := dist x y
    have hd : 0≤d := dist_nonneg
    have hsub : ∀ j, |(x-y) j|≤d := fun j => by simpa [d, Real.dist_eq] using (dist_le_pi_dist x y j)
    have hsq {A : Matrix I I ℝ} {a : ℝ} (ha : 0≤a) (hA : ∀ i, ∑ j, |A i j|≤a) (i:I) :
        |((A *ᵥ x) i)^2-((A *ᵥ y) i)^2| ≤ 2*a^2*d := by
      rw [sq_sub_sq, abs_mul]
      have ha1 := bound hA (x:=x) xx.property i; have ha2:=bound hA (x:=y) yy.property i
      have ha3 := row_bound' A hd hA hsub i
      rw [Matrix.mulVec_sub] at ha3
      have ha4 : |(A *ᵥ x) i+(A *ᵥ y) i|≤2*a := (abs_add_le ..).trans (by linarith)
      calc
        _ ≤ (2*a)*(a*d) := mul_le_mul ha4 ha3 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have qdist (i:I) : |(q x-q y) i| ≤ 2*(α^2+3*β^2)*d := by
      dsimp only [Pi.sub_apply, q]
      rw [show ((H *ᵥ x) i)^2 + 3*((L *ᵥ x) i)^2 - (((H *ᵥ y) i)^2 + 3*((L *ᵥ y) i)^2) = (((H *ᵥ x) i)^2-((H *ᵥ y) i)^2)+3*(((L *ᵥ x) i)^2-((L *ᵥ y) i)^2) by ring]
      apply (abs_add_le ..).trans; rw [abs_mul]; norm_num only [show |(3:ℝ)|=3 by norm_num]; linarith [hsq hα hH i,hsq hβ hL i]
    change dist (f x) (f y) ≤ ((1/2:ℝ≥0):ℝ)*d
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply (dist_pi_le_iff (by positivity)).2; intro i
    rw [Real.dist_eq]; change |(-(e⁻¹*(K *ᵥ F) i) - e*(K *ᵥ q x) i)-(-(e⁻¹*(K *ᵥ F) i) - e*(K *ᵥ q y) i)| ≤ _
    rw [show (-(e⁻¹*(K *ᵥ F) i) - e*(K *ᵥ q x) i)-(-(e⁻¹*(K *ᵥ F) i)-e*(K *ᵥ q y) i) = -(e*((K *ᵥ q x) i-(K *ᵥ q y) i)) by ring,abs_neg,abs_mul,abs_of_pos he]
    have hq:= row_bound' K (by positivity : 0≤2*(α^2+3*β^2)*d) hK qdist i
    rw [Matrix.mulVec_sub] at hq
    change |(K *ᵥ q x) i-(K *ᵥ q y) i| ≤ _ at hq
    nlinarith [mul_le_mul_of_nonneg_left hq he.le,mul_le_mul_of_nonneg_right hsmall hd]
  have h0 : (0:I→ℝ)∈B := by apply (memB _).2; simp
  obtain ⟨u,hu,fix,_⟩ := ContractingWith.exists_fixedPoint' (s:=B) Metric.isClosed_closedBall.isComplete hmap hcontr h0 (edist_ne_top _ _)
  have hx : u = f u := fix.symm
  have ju := congrArg J.mulVec hx
  dsimp only [f] at ju
  rw [Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJK, Matrix.one_mulVec, Matrix.one_mulVec] at ju
  refine ⟨C+e•u, ?_, ?_⟩
  · intro i; change |C i + e*u i-C i|≤e
    rw [add_sub_cancel_left,abs_mul,abs_of_pos he]; simpa using mul_le_mul_of_nonneg_left ((memB _).1 hu i) he.le
  · intro i
    have jp : (J *ᵥ u) i = 2*(H *ᵥ C) i*(H *ᵥ u) i + 6*(L *ᵥ C) i*(L *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct,Finset.mul_sum, ← Finset.sum_add_distrib, hj]
      apply Finset.sum_congr rfl; intro j _; ring
    have ji:=congrFun ju i
    change (J *ᵥ u) i = -(e⁻¹*F i) - e * q u i at ji
    rw [jp,hF] at ji; dsimp only [q] at ji; field_simp at ji
    rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]; change ((H *ᵥ C) i+e*(H *ᵥ u) i)^2 + 3*((L *ᵥ C) i+e*(L *ᵥ u) i)^2=s
    nlinarith
end E97Exact
