import Mathlib

/-! # Block-frame balancing by a rank-one variation of a determinant maximum -/
namespace Erdos101.Block30

open Matrix Finset Filter Set
open scoped MatrixOrder Matrix Topology

noncomputable section

variable {M J G D K I : Type*} [Fintype M] [Fintype J] [Fintype G] [Fintype D]
  [Fintype K] [Fintype I] [DecidableEq M] [DecidableEq J] [DecidableEq D] [DecidableEq K]

/-- A rectangular matrix with orthonormal columns. -/
def ON (U : Matrix D M ℝ) := Uᵀ * U = 1

/-- The rank-one stretch in direction `v`. -/
def stretch (s : ℝ) (v : D → ℝ) : Matrix D D ℝ := 1 + s • vecMulVec v v

lemma det_stretch (s : ℝ) (v : D → ℝ) : (stretch s v).det = 1 + s * (v ⬝ᵥ v) := by
  rw [stretch, ← smul_vecMulVec, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul]

lemma gram_stretch (s : ℝ) (v : D → ℝ) :
    (stretch s v)ᵀ * stretch s v = stretch (2*s + s^2*(v ⬝ᵥ v)) v := by
  rw [stretch, transpose_add, transpose_one, transpose_smul, transpose_vecMulVec,
    add_mul, mul_add, one_mul, Matrix.one_mul, mul_add, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    smul_smul, smul_smul, stretch]
  module

lemma gram_stretch_block (U : Matrix D M ℝ) (hU : ON U) (s : ℝ) (v : D → ℝ) :
    (((stretch s v * U)ᵀ * (stretch s v * U)).det) =
      1 + (2*s + s^2*(v ⬝ᵥ v)) * ((Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v)) := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (stretch s v)ᵀ, gram_stretch]
  rw [stretch, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
    show Uᵀ * U = 1 from hU, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec,
    ← mulVec_transpose]
  exact det_stretch _ _

lemma deriv_balance {n : ℕ} {w : ℝ} {b : I → ℝ}
    (hh : ∀ᶠ s : ℝ in 𝓝 0, ((1+s*w)^2)^n ≤ ∏ i, (1 + (2*s + s^2*w) * b i)) :
    ∑ i, b i = n * w := by
  classical
  have hf (i : I) : HasDerivAt (fun s : ℝ => 1 + (2*s + s^2*w)*b i) (2*b i) 0 := by
    convert! (((((hasDerivAt_id' (0:ℝ)).const_mul 2).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const w)).mul_const (b i)).const_add 1) using 1 <;>
      simp <;> ring
  have hP := HasDerivAt.finsetProd (u:=Finset.univ) (fun i _ => hf i)
  have hQ := ((((hasDerivAt_id' (0:ℝ)).mul_const w).const_add 1).pow 2).pow n
  have hder : HasDerivAt
      (fun s : ℝ => (∏ i, (1 + (2*s+s^2*w)*b i)) - ((1+s*w)^2)^n)
      ((∑ i, 2*b i) - (n:ℝ)*2*w) 0 := by
    convert! hP.sub hQ using 1
    · funext x; simp
    · simp; ring
  have hmin : IsLocalMin (fun s : ℝ => (∏ i, (1 + (2*s+s^2*w)*b i)) - ((1+s*w)^2)^n) 0 := by
    filter_upwards [hh] with s hs
    simpa using sub_nonneg.mpr hs
  have := hmin.hasDerivAt_eq_zero hder
  rw [← Finset.mul_sum] at this
  linarith

abbrev Arr (G J M : Type*) := G × J → Matrix (M × J) M ℝ

def combined (U : Arr G J M) (g : G) : Matrix (M×J) (M×J) ℝ :=
  Matrix.of fun r c => U (g,c.2) r c.1

def capacity (U : Arr G J M) : ℝ := ∏ g : G, (combined U g).det^2

lemma continuous_capacity : Continuous (capacity (M:=M) (J:=J) (G:=G)) := by
  unfold capacity
  apply continuous_finsetProd
  intro g _
  apply Continuous.pow
  apply Continuous.matrix_det
  unfold combined
  exact continuous_matrix fun _ _ => by fun_prop

lemma combined_left (T : Matrix (M×J) (M×J) ℝ) (U : Arr G J M) (g : G) :
    combined (fun i => T*U i) g = T*combined U g := by
  ext r c
  rfl

lemma combined_right (U : Arr G J M) (B : G×J → Matrix M M ℝ) (g : G) :
    combined (fun i => U i*B i) g = combined U g * blockDiagonal (fun j => B (g,j)) := by
  classical
  ext r c
  simp [combined, Matrix.mul_apply, blockDiagonal_apply, Fintype.sum_prod_type]

lemma cap_left (T : Matrix (M×J) (M×J) ℝ) (U : Arr G J M) :
    capacity (fun i => T*U i) = (T.det^2)^(Fintype.card G)*capacity U := by
  simp [capacity, combined_left, det_mul, mul_pow, Finset.prod_mul_distrib]

lemma cap_right (U : Arr G J M) (B : G×J → Matrix M M ℝ) :
    capacity (fun i => U i*B i) = capacity U * ∏ i, (B i).det^2 := by
  simp [capacity, combined_right, det_mul, det_blockDiagonal, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow, Fintype.prod_prod_type]

lemma gram_right (U : Matrix D M ℝ) (B : Matrix M M ℝ) (hU : ON U) :
    (((U*B)ᵀ*(U*B)).det) = B.det^2 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, show Uᵀ * U = 1 from hU,
    Matrix.one_mul, det_mul, det_transpose, sq]

/-- Any compact family of arrangements invariant under common GL and right-basis
    orthonormalization admits an isotropic representative if the designated groups are bases. -/
theorem balance {C : Set (Arr G J M)} (hC : IsCompact C)
    (hON : ∀ U ∈ C, ∀ i, ON (U i))
    (hMove : ∀ U ∈ C, ∀ T : Matrix (M×J) (M×J) ℝ, T.det ≠ 0 →
      ∃ W ∈ C, ∃ B : G×J → Matrix M M ℝ, ∀ i, T*U i = W i * B i)
    (hInit : ∃ U ∈ C, 0 < capacity U) :
    ∃ U ∈ C, ∀ v : M×J → ℝ,
      ∑ i, ((U i)ᵀ *ᵥ v) ⬝ᵥ ((U i)ᵀ *ᵥ v) = Fintype.card G * (v ⬝ᵥ v) := by
  classical
  obtain ⟨U₀,hU₀,hp⟩ := hInit
  obtain ⟨U,hU,hmax⟩ := hC.exists_isMaxOn ⟨_,hU₀⟩ continuous_capacity.continuousOn
  have hpos : 0 < capacity U := hp.trans_le (hmax hU₀)
  refine ⟨U,hU,fun v => deriv_balance ?_⟩
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, 1 + s*(v ⬝ᵥ v) ≠ 0 :=
    (show ContinuousAt (fun s : ℝ => 1 + s*(v ⬝ᵥ v)) 0 by fun_prop).eventually_ne (by simp)
  filter_upwards [hnear] with s hs
  obtain ⟨W,hW,B,hBW⟩ := hMove U hU (stretch s v) (by simpa [det_stretch] using hs)
  have hG i : 1+(2*s+s^2*(v ⬝ᵥ v))*(((U i)ᵀ *ᵥ v) ⬝ᵥ ((U i)ᵀ *ᵥ v)) = (B i).det^2 := by
    rw [← gram_stretch_block (U i) (hON U hU i), hBW i, gram_right _ _ (hON W hW i)]
  simp_rw [hG]
  have hid : (((1+s*(v ⬝ᵥ v))^2)^(Fintype.card G)) * capacity U =
      capacity W * ∏ i, (B i).det^2 := by
    rw [← det_stretch, ← cap_left, ← cap_right]
    exact congrArg capacity (funext hBW)
  have hbound : capacity W ≤ capacity U := hmax hW
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [hid, mul_comm (∏ i, (B i).det^2)]
  exact mul_le_mul_of_nonneg_right hbound (Finset.prod_nonneg (fun _ _ => sq_nonneg _))

lemma ON.injective {U : Matrix D M ℝ} (hU : ON U) : Function.Injective U.mulVec := by
  intro x y h
  have heq := congrArg (Uᵀ.mulVec) h
  simpa only [mulVec_mulVec, show Uᵀ * U = 1 from hU, one_mulVec] using heq

/-- Rectangular real QR decomposition, without a triangularity requirement. -/
lemma normalize (A : Matrix D M ℝ) (ha : Function.Injective A.mulVec) :
    ∃ W : Matrix D M ℝ, ∃ B : Matrix M M ℝ, ON W ∧ IsUnit B.det ∧ A = W * B := by
  have hp := Matrix.PosDef.conjTranspose_mul_self A ha
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have hG : Aᵀ*A = Bᵀ*B := by simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hB
  have hBd : IsUnit B.det := by
    have hh := hp.det_pos
    rw [show Aᴴ*A = Bᵀ*B from by simpa [conjTranspose_eq_transpose_of_trivial] using hG,
      det_mul, det_transpose] at hh
    exact isUnit_iff_ne_zero.mpr (fun h => by simp [h] at hh)
  refine ⟨A*B⁻¹,B,?_,hBd,?_⟩
  · unfold ON
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, hG, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hBd, Matrix.mul_one, ← transpose_mul, Matrix.mul_nonsing_inv _ hBd,
      transpose_one]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBd, Matrix.mul_one]

lemma isCompact_ON : IsCompact {U : Matrix D M ℝ | ON U} := by
  let box : Set (Matrix D M ℝ) := {U | ∀ r c, U r c ∈ Set.Icc (-1:ℝ) 1}
  have hc : IsCompact box := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply hc.of_isClosed_subset
  · unfold ON
    exact isClosed_eq (by fun_prop) continuous_const
  · intro U hU r c
    have heq : ∑ a, U a c * U a c = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (show Uᵀ * U = 1 from hU) c) c
    have hle := Finset.single_le_sum (s:=Finset.univ) (f:=fun a => U a c * U a c)
      (fun a _ => mul_self_nonneg (U a c)) (Finset.mem_univ r)
    rw [heq] at hle
    exact ⟨by nlinarith, by nlinarith⟩

variable {E L : Type*} [Fintype E] [Fintype L]

/-- Alternate column bases survive a simultaneous change of ambient frame. -/
lemma normalize_move {U : Matrix D M ℝ} (hU : ON U) {T : Matrix D D ℝ} (hT : T.det ≠ 0) :
    ∃ W : Matrix D M ℝ, ∃ B : Matrix M M ℝ, ON W ∧ IsUnit B.det ∧ T*U = W*B := by
  apply normalize
  simpa only [Function.comp_def, mulVec_mulVec] using
    (mulVec_injective_of_det_ne_zero hT).comp hU.injective

def Holds (V : Matrix D K ℝ) (U : Matrix D M ℝ) := V*Vᵀ*U = U

lemma holds_iff {V : Matrix D K ℝ} (hv : ON V) {U : Matrix D M ℝ} :
    Holds V U ↔ ∃ C : Matrix K M ℝ, U = V*C := by
  constructor
  · intro h; exact ⟨_, (Matrix.mul_assoc V Vᵀ U) ▸ h.symm⟩
  · rintro ⟨C,rfl⟩
    dsimp [Holds]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, show Vᵀ * V = 1 from hv, Matrix.one_mul]

lemma holds_move {V X : Matrix D K ℝ} {U W : Matrix D M ℝ} (hv : ON V) (hx : ON X)
    (h : Holds V U) {T : Matrix D D ℝ} {B : Matrix M M ℝ} {C : Matrix K K ℝ}
    (hb : IsUnit B.det) (hu : T*U = W*B) (hc : T*V = X*C) : Holds X W := by
  obtain ⟨Z,hZ⟩ := (holds_iff hv).1 h
  apply (holds_iff hx).2
  refine ⟨C*Z*B⁻¹, ?_⟩
  calc W = W*B*B⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hb, Matrix.mul_one]
       _ = X*(C*Z*B⁻¹) := by rw [← hu,hZ,← Matrix.mul_assoc T,hc]; simp only [Matrix.mul_assoc]

/-- Compact realization space of the specified containments of `M`-planes in `K`-planes. -/
def config (edge : E → L → I) : Set (I → Matrix D M ℝ) :=
  {U | (∀ i, ON (U i)) ∧ ∃ V : E → Matrix D K ℝ, (∀ e, ON (V e)) ∧
    ∀ e x, Holds (V e) (U (edge e x))}

lemma isCompact_config (edge : E → L → I) : IsCompact (config (M:=M) (K:=K) (D:=D) edge) := by
  let C : Set (I → Matrix D M ℝ) := {U | ∀ i, ON (U i)}
  let B : Set (E → Matrix D K ℝ) := {V | ∀ e, ON (V e)}
  have Cc : IsCompact C := isCompact_pi_infinite fun _ => isCompact_ON
  have Bc : IsCompact B := isCompact_pi_infinite fun _ => isCompact_ON
  let R : Set ((I→Matrix D M ℝ) × (E→Matrix D K ℝ)) :=
    {p | ∀ e x, Holds (p.2 e) (p.1 (edge e x))}
  have hR : IsClosed R := by
    have hi : R = ⋂ e, ⋂ x, {p | Holds (p.2 e) (p.1 (edge e x))} := by ext; simp [R]
    rw [hi]; exact isClosed_iInter fun e => isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)
  have hcompact := ((Cc.prod Bc).inter_right hR).image continuous_fst
  convert! hcompact using 1
  ext U
  simp only [config, Set.mem_setOf_eq, Set.mem_image, Set.mem_inter_iff, Set.mem_prod]
  constructor
  · rintro ⟨hU,V,hV,h⟩; exact ⟨(U,V),⟨⟨hU,hV⟩,h⟩,rfl⟩
  · rintro ⟨⟨_,V⟩,⟨⟨hU,hV⟩,h⟩,rfl⟩; exact ⟨hU,V,hV,h⟩

/-- Exact block balancing while preserving all indicated low-dimensional triple spans. -/
theorem balance_config (edge : E → L → G×J)
    (h : ∃ U ∈ config (D:=M×J) (M:=M) (K:=K) edge, 0 < capacity U) :
    ∃ U ∈ config (D:=M×J) (M:=M) (K:=K) edge, ∀ v : M×J → ℝ,
      ∑ i, ((U i)ᵀ *ᵥ v) ⬝ᵥ ((U i)ᵀ *ᵥ v) = Fintype.card G * (v ⬝ᵥ v) := by
  classical
  apply balance (isCompact_config _) (fun U hU => hU.1) _ h
  rintro U ⟨hU,V,hV,hUV⟩ T hT
  choose W B hW hB hUW using fun i => normalize_move (hU i) hT
  choose X C hX hC hVX using fun e => normalize_move (hV e) hT
  exact ⟨W,⟨hW,X,hX,fun e x => holds_move (hV e) (hX e) (hUV e x) (hB _) (hUW _) (hVX e)⟩,B,hUW⟩

/-- Projector of an orthonormal column frame. -/
def pr (U : Matrix D M ℝ) : Matrix D D ℝ := U*Uᵀ

lemma pr_symm (U : Matrix D M ℝ) : (pr U)ᵀ = pr U := by simp [pr,transpose_mul]

lemma pr_idem {U : Matrix D M ℝ} (hu : ON U) : pr U * pr U = pr U := by
  unfold pr
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, show Uᵀ * U = 1 from hu, Matrix.one_mul]

lemma trace_pr {U : Matrix D M ℝ} (hu : ON U) : (pr U).trace = Fintype.card M := by
  rw [pr,trace_mul_comm,show Uᵀ*U=1 from hu,trace_one]

lemma frob_cs (A B : Matrix D M ℝ) : ((Aᵀ * B).trace)^2 ≤ (Aᵀ*A).trace * (Bᵀ*B).trace := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ)
    (f:=fun x : M×D => A x.2 x.1) (g:=fun x => B x.2 x.1)
  simpa [trace,Matrix.diag,mul_apply,Fintype.sum_prod_type,sq] using h

/-- The overlap, i.e. the trace of the product of the orthogonal projectors. -/
def ov (U : Matrix D M ℝ) (V : Matrix D K ℝ) : ℝ := ((pr U)*(pr V)).trace

lemma ov_eq (U : Matrix D M ℝ) (V : Matrix D K ℝ) : ov U V = ((Uᵀ*V)ᵀ*(Uᵀ*V)).trace := by
  rw [ov,pr,pr, ← Matrix.mul_assoc, trace_mul_comm _ Vᵀ, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

lemma ov_cols (U : Matrix D M ℝ) (V : Matrix D K ℝ) :
    ov U V = ∑ c : K, ((Uᵀ *ᵥ (V.col c)) ⬝ᵥ (Uᵀ *ᵥ (V.col c))) := by
  rw [ov_eq]
  rfl

lemma ov_self {U : Matrix D M ℝ} (hU : ON U) : ov U U = Fintype.card M := by
  rw [ov,pr_idem hU,trace_pr hU]

lemma ov_nonneg (U : Matrix D M ℝ) (V : Matrix D K ℝ) : 0 ≤ ov U V := by
  rw [ov_cols]
  apply Finset.sum_nonneg
  intro _ _
  apply Finset.sum_nonneg
  intro _ _
  exact mul_self_nonneg _

lemma ov_sum {U : I → Matrix D M ℝ} {c : ℝ}
    (hb : ∀ v : D → ℝ, ∑ i, ((U i)ᵀ *ᵥ v) ⬝ᵥ ((U i)ᵀ *ᵥ v) = c*(v ⬝ᵥ v))
    {V : Matrix D K ℝ} (hV : ON V) :
    ∑ i, ov (U i) V = c * Fintype.card K := by
  simp_rw [ov_cols]
  rw [sum_comm]
  simp_rw [hb]
  rw [← Finset.mul_sum]
  congr 1
  change (Vᵀ * V).trace = _
  rw [show Vᵀ*V=1 from hV,trace_one]

/-- The block Welch inequality: all columns of the site frames are in one `K`-plane. -/
theorem welch {U : L → Matrix D M ℝ} (hon : ∀ i, ON (U i))
    {V : Matrix D K ℝ} (hV : ON V) (hh : ∀ i, Holds V (U i)) :
    ((Fintype.card L : ℝ) * Fintype.card M)^2 ≤ (Fintype.card K : ℝ) * ∑ i, ∑ j, ov (U i) (U j) := by
  let A := ∑ i, pr (U i)
  have hA : Aᵀ=A := by simp [A,transpose_sum,pr_symm]
  have hPA : pr V * A = A := by
    unfold A
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold pr
    rw [← Matrix.mul_assoc, show V*Vᵀ*U i = U i from hh i]
  have htr : A.trace = (Fintype.card L : ℝ)*Fintype.card M := by
    simp [A,trace_pr,hon]
  have hc := frob_cs (pr V) A
  rw [pr_symm, hPA, htr, pr_idem hV, trace_pr hV, hA] at hc
  rw [Finset.sum_comm]
  simpa only [A,Matrix.sum_mul,Matrix.mul_sum,trace_sum,ov] using hc

lemma sum_inj_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β) (hf : Function.Injective f)
    (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) : ∑ a, w (f a) ≤ ∑ b, w b := by
  classical
  calc _ = ∑ x ∈ Finset.univ.image f, w x := by rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hw x

/-- A dense triple system over a union of direct block bases must have wide triple spans.
The statement works in a compact realization with column frames and containment witnesses. -/
theorem edge_count (edge : E → Fin 3 → G×J)
    (h : ∃ U ∈ config (D:=M×J) (M:=M) (K:=K) edge, 0 < capacity U)
    (hPair : ∀ i j, i ≠ j → Function.Injective (fun e => (edge e i, edge e j)))
    (hDim : 2 * Fintype.card K ≤ 5 * Fintype.card M) [Nonempty M] :
    Fintype.card E * Fintype.card J ≤ 10 * (Fintype.card (G×J))^2 := by
  classical
  obtain ⟨U,⟨hU,V,hV,hUV⟩,hbal⟩ := balance_config edge h
  let m := (Fintype.card M : ℝ)
  let r := (Fintype.card K : ℝ)
  let n := (Fintype.card (G×J) : ℝ)
  let g := (Fintype.card G : ℝ)
  let s := (Fintype.card E : ℝ)
  have hsum : (∑ y : (G×J)×(G×J), ov (U y.1) (U y.2)) = n * (g*m) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp_rw [ov_sum hbal (hU _)]
    simp [n,g,m]
  have hp (a b : Fin 3) (h : a ≠ b) : ∑ e, ov (U (edge e a)) (U (edge e b)) ≤ n*(g*m) := by
    rw [← hsum]
    exact sum_inj_le _ (hPair a b h) (fun y => ov (U y.1) (U y.2)) (fun _ => ov_nonneg _ _)
  have hW (e : E) := welch (fun i => hU (edge e i)) (hV e) (hUV e)
  have hWe := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => hW e)
  simp only [Fin.sum_univ_three, ov_self (hU _), Fintype.card_fin, Nat.cast_ofNat,
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib] at hWe
  have hwt : s*(3*m)^2 ≤ r*(s*m*3 + 6*(n*(g*m))) := by
    apply hWe.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    dsimp [s,m]
    linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 1 0 (by decide), hp 1 2 (by decide),
      hp 2 0 (by decide), hp 2 1 (by decide)]
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  have hd : 2*r ≤ 5*m := by dsimp [r,m]; exact_mod_cast hDim
  have hnn : 0 ≤ s*m*3 + 6*(n*(g*m)) := by dsimp [s,m,n,g]; positivity
  have hh : s ≤ 10*n*g := by
    have h' := mul_le_mul_of_nonneg_right hd hnn
    by_contra! hfalse
    nlinarith [mul_pos (sq_pos_of_pos hm) (sub_pos.mpr hfalse)]
  have hjn : g * Fintype.card J = n := by simp [n,g]
  have hh' := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ Fintype.card J by positivity)
  rw [mul_assoc (10*n),hjn] at hh'
  have hf : s*(Fintype.card J:ℝ) ≤ 10*n^2 := by nlinarith [hh']
  dsimp [s,n] at hf; exact_mod_cast hf

/-- A single projection is nonsingular for every one of finitely many full column frames. -/
theorem generic_projection (A : G → Matrix D K ℝ) (hA : ∀ g, Function.Injective (A g).mulVec) :
    ∃ T : Matrix K D ℝ, ∀ g, (T*A g).det ≠ 0 := by
  classical
  let X : Matrix K D (MvPolynomial (K×D) ℝ) := Matrix.of fun i j => MvPolynomial.X (i,j)
  let p (g : G) := (X * (A g).map MvPolynomial.C : Matrix K K (MvPolynomial (K×D) ℝ)).det
  have heval (w : K×D → ℝ) (g : G) :
      MvPolynomial.eval w (p g) = ((Matrix.of fun i j => w (i,j)) * A g).det := by
    dsimp only [p]
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    congr 1
    ext i j
    change MvPolynomial.eval w (∑ l : D, MvPolynomial.X (i,l)*MvPolynomial.C (A g l j)) = ∑ l : D, w (i,l)*A g l j
    simp
  have hp (g : G) : p g ≠ 0 := by
    obtain ⟨L,hL⟩ := ((A g).toLin').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hA g))
    have hLA : L.toMatrix' * A g = 1 := by
      simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hL
    intro hh
    have he := heval (fun x => L.toMatrix' x.1 x.2) g
    change _ = (L.toMatrix' * A g).det at he
    simp [hh,hLA] at he
  have hP : ∏ g, p g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hp g
  contrapose! hP
  apply MvPolynomial.funext
  intro w
  obtain ⟨g,h⟩ := hP (Matrix.of fun i j => w (i,j))
  simp only [map_prod,map_zero,heval]
  exact Finset.prod_eq_zero (Finset.mem_univ g) h

open Module LinearMap

lemma extend_dimension (S : Submodule ℝ (D → ℝ)) {r : ℕ} (hs : finrank ℝ S ≤ r) (hr : r ≤ Fintype.card D) :
    ∃ T : Submodule ℝ (D→ℝ), S≤T ∧ finrank ℝ T = r := by
  induction r,hs using Nat.le_induction with
  | base => exact ⟨S,le_rfl,rfl⟩
  | succ r _ ih =>
    obtain ⟨T,hT,hTr⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨v,hv⟩ := T.exists_of_finrank_lt (by rw [hTr,Module.finrank_pi]; omega)
    have hv' : v ∉ T := by simpa using hv 1 one_ne_zero
    exact ⟨T ⊔ Submodule.span ℝ {v},hT.trans le_sup_left,(Submodule.finrank_sup_span_singleton hv').trans (by rw [hTr])⟩

lemma cover_frame (S : Submodule ℝ (D → ℝ)) {r : ℕ} (hs : finrank ℝ S ≤ r) (hr : r ≤ Fintype.card D) :
    ∃ W : Matrix D (Fin r) ℝ, ON W ∧ S ≤ W.mulVecLin.range := by
  classical
  obtain ⟨T,hST,hT⟩ := extend_dimension S hs hr
  let f := (Module.finBasisOfFinrankEq ℝ T hT).equivFun.symm
  let A := (T.subtype ∘ₗ f.toLinearMap).toMatrix'
  have hA : A.mulVecLin = T.subtype ∘ₗ f.toLinearMap := by simp [A,← Matrix.toLin'_apply']
  have hinj : Function.Injective A.mulVec := show Function.Injective A.mulVecLin from
    hA ▸ (T.subtype_injective.comp f.injective)
  obtain ⟨W,B,hW,_,hWB⟩ := normalize A hinj
  refine ⟨W,hW,hST.trans ?_⟩
  have hR : A.mulVecLin.range = T := by rw [hA,LinearMap.range_comp_of_range_eq_top _ f.range]; exact T.range_subtype
  rw [← hR,hWB,mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- Rectangular concatenation of one designated group. -/
def groupMat (A : G×J → Matrix D M ℝ) (g : G) : Matrix D (M×J) ℝ := Matrix.of fun i j => A (g,j.2) i j.1

lemma groupMat_left (A : G×J → Matrix D M ℝ) (T : Matrix K D ℝ) (g : G) :
    groupMat (fun i => T*A i) g = T*groupMat A g := by ext; rfl

lemma slot_injective {A : G×J → Matrix D M ℝ} {g : G}
    (hA : Function.Injective (groupMat A g).mulVec) (j : J) : Function.Injective (A (g,j)).mulVec := by
  apply Matrix.mulVec_injective_iff.mpr
  exact (Matrix.mulVec_injective_iff.mp hA).comp (fun c : M => (c,j)) (fun _ _ h => congrArg Prod.fst h)

lemma holds_of_cols {U : Matrix D M ℝ} {V : Matrix D K ℝ} (hV : ON V)
    (h : ∀ c, U.col c ∈ V.mulVecLin.range) : Holds V U := by
  classical
  choose Z hZ using h
  apply (holds_iff hV).2
  exact ⟨of (fun r c => Z c r),funext fun r => funext fun c => (congrFun (hZ c) r).symm⟩

/-- The combinatorial obstruction in any real linear representation. Each group
    consists of a direct sum of |J| full m-column arrays; each marked triple has
    span dimension at most `r`. A common generic projection and orthonormalization
    convert exactly these hypotheses into the compact block-frame realization. -/
theorem linear_edge_count (edge : E → Fin 3 → G×J) (A : G×J → Matrix D M ℝ)
    (hA : ∀ g, Function.Injective (groupMat A g).mulVec) {r : ℕ}
    (hE : ∀ e, ∃ S : Submodule ℝ (D→ℝ), finrank ℝ S ≤ r ∧ ∀ x c, (A (edge e x)).col c ∈ S)
    (hPair : ∀ i j, i ≠ j → Function.Injective (fun e => (edge e i, edge e j)))
    (hDim : 2*r ≤ 5 * Fintype.card M) [Nonempty M] :
    Fintype.card E * Fintype.card J ≤ 10 * (Fintype.card (G×J))^2 := by
  classical
  by_cases hj : Fintype.card J ≤ 2
  · have he := Fintype.card_le_of_injective _ (hPair 0 1 (by decide))
    simp only [Fintype.card_prod] at *
    nlinarith [Nat.mul_le_mul he hj, sq_nonneg (Fintype.card G * Fintype.card J)]
  have hr : r ≤ Fintype.card (M×J) := by
    rw [Fintype.card_prod]; nlinarith [Nat.mul_le_mul_left (Fintype.card M) (show 3≤Fintype.card J by omega)]
  obtain ⟨T,hT⟩ := generic_projection _ hA
  let Q := fun i => T*A i
  have hQ (g : G) : (groupMat Q g).det ≠ 0 := by simpa [Q,groupMat_left] using hT g
  have hQi (i : G×J) : Function.Injective (Q i).mulVec := slot_injective (mulVec_injective_of_det_ne_zero (hQ i.1)) i.2
  choose U B hU hB hQU using fun i => normalize (Q i) (hQi i)
  have hBasis (g : G) : (combined U g).det ≠ 0 := by
    intro hz
    have hE : groupMat Q g = combined U g * blockDiagonal (fun j => B (g,j)) := by
      change combined Q g = _
      rw [funext hQU, combined_right]
    exact hQ g (by rw [hE,det_mul,hz,zero_mul])
  have hcapa : 0 < capacity U := Finset.prod_pos fun g _ => sq_pos_of_ne_zero (hBasis g)
  choose S hS hES using hE
  choose W hW hSW using fun e => cover_frame ((S e).map T.mulVecLin) ((Submodule.finrank_map_le _ _).trans (hS e)) hr
  refine edge_count (K:=Fin r) edge ⟨U,⟨hU,W,hW,?_⟩,hcapa⟩ hPair (by simpa using hDim)
  intro e x
  have hQW : Holds (W e) (Q (edge e x)) := holds_of_cols (hW _) fun c =>
    hSW e ⟨(A (edge e x)).col c,hES e x c,rfl⟩
  have hu : U (edge e x) = Q (edge e x) * (B (edge e x))⁻¹ := by
    rw [hQU, Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (hB _), Matrix.mul_one]
  obtain ⟨Z,hZ⟩ := (holds_iff (hW e)).1 hQW
  exact (holds_iff (hW e)).2 ⟨Z*(B (edge e x))⁻¹, by rw [hu,hZ,Matrix.mul_assoc]⟩

/-- Span of all bounded-multiplier columns indexed by the listed sites. -/
def siteSpan (A : I → Matrix D M ℝ) (s : Finset I) : Submodule ℝ (D→ℝ) :=
  Submodule.span ℝ (⋃ i ∈ s, Set.range (A i).col)

def Direct (A : I → Matrix D M ℝ) (s : Finset I) :=
  s.card * Fintype.card M = finrank ℝ (siteSpan A s)

lemma span_groupCols {A : I → Matrix D M ℝ} {s : Finset I} (u : J ≃ s) :
    Set.range (fun q : M×J => (A (u q.2)).col q.1) = ⋃ i ∈ s, Set.range (A i).col := by
  ext v
  constructor
  · rintro ⟨q,rfl⟩; exact Set.mem_iUnion.2 ⟨_,Set.mem_iUnion.2 ⟨(u q.2).2,_,rfl⟩⟩
  · intro hv
    obtain ⟨i,hh⟩ := Set.mem_iUnion.1 hv
    obtain ⟨hi,c,he⟩ := Set.mem_iUnion.1 hh
    exact ⟨(c,u.symm ⟨i,hi⟩),by simpa using he⟩

lemma direct_iff (A : I → Matrix D M ℝ) {s : Finset I} (u : J ≃ s) :
    Direct A s ↔ LinearIndependent ℝ (fun q : M×J => (A (u q.2)).col q.1) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,span_groupCols u,Direct,siteSpan]
  have hc := Fintype.card_congr u
  simp only [Fintype.card_coe] at hc
  simp [hc,mul_comm]

lemma direct_sub {A : I → Matrix D M ℝ} {s t : Finset I} (hst : s⊆t) (ht : Direct A t) : Direct A s := by
  classical
  apply (direct_iff _ (Equiv.refl s)).2
  have hli := (direct_iff A (Equiv.refl t)).1 ht
  exact hli.comp (fun q : M×s => (q.1, ⟨q.2.1,hst q.2.2⟩))
    (fun a b h => Prod.ext (congrArg (fun z : M×t => z.1) h) (Subtype.ext (congrArg (fun z : M×t => z.2.1) h)))

lemma capture_of_stall [DecidableEq I] {A : I → Matrix D M ℝ} (ha : ∀ i, Function.Injective (A i).mulVec)
    {s : Finset I} (hs : Direct A s) (i : I) (hstall : ¬ Direct A (insert i s)) :
    ∃ z : M → ℝ, z ≠ 0 ∧ (A i *ᵥ z) ∈ siteSpan A s := by
  classical
  by_contra! hh
  have hiv : i ∉ s := by intro hi; exact hstall (by simpa [hi] using hs)
  have hd : Disjoint (A i).mulVecLin.range (siteSpan A s) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z,rfl⟩ hz
    by_cases h : z=0
    · simp [h]
    · exact False.elim (hh z h hz)
  have hi : finrank ℝ (A i).mulVecLin.range = Fintype.card M := by
    rw [LinearMap.finrank_range_of_inj (ha i), Module.finrank_pi]
  have hS : siteSpan A (insert i s) = (A i).mulVecLin.range ⊔ siteSpan A s := by
    unfold siteSpan; rw [range_mulVecLin, ← Submodule.span_union]; congr 1; ext x; simp
  apply hstall
  have hdime := Submodule.finrank_sup_add_finrank_inf_eq (A i).mulVecLin.range (siteSpan A s)
  rw [hd.eq_bot,finrank_bot,add_zero,hi,← hs] at hdime
  rw [Direct,hS,hdime,Finset.card_insert_of_notMem hiv]; ring

/-- Greedy block packing and the leftover independent sublist. -/
lemma partition_blocks [DecidableEq I] (A : I → Matrix D M ℝ) {k : ℕ} (hk : 0<k) :
    ∃ F : Finset (Finset I), ∃ S : Finset I,
      (∀ t∈F, Direct A t ∧ t.card=k) ∧ (∀ s∈F, ∀ t∈F, s≠t→Disjoint s t) ∧
      S ⊆ (F.biUnion _root_.id)ᶜ ∧ Direct A S ∧ S.card<k ∧
      ∀ i∈(F.biUnion _root_.id)ᶜ, i∉S → ¬ Direct A (insert i S) := by
  classical
  let good (F : Finset (Finset I)) :=
    (∀ t∈F, Direct A t ∧ t.card=k) ∧ ∀ s∈F, ∀ t∈F, s≠t→Disjoint s t
  let fam := Finset.univ.filter good
  have he : ∅ ∈ fam := by simp [fam,good]
  obtain ⟨F,hF,hm⟩ := fam.exists_max_image Finset.card ⟨_,he⟩
  have hFg : good F := (Finset.mem_filter.1 hF).2
  let R := (F.biUnion _root_.id)ᶜ
  have hR (s : Finset I) (hsub : s⊆R) (hs : Direct A s) : s.card<k := by
    by_contra! hk'
    obtain ⟨t,ht,htc⟩ := Finset.exists_subset_card_eq hk'
    have htr := ht.trans hsub
    have hd (u : Finset I) (hu : u ∈ F) : Disjoint t u := by
      rw [Finset.disjoint_left]; intro x hx hu'
      exact (Finset.mem_compl.1 (htr hx)) (Finset.mem_biUnion.2 ⟨u,hu,hu'⟩)
    have htn : t∉F := by
      intro htf
      have hh := hd t htf
      simp only [disjoint_self] at hh; simp [hh] at htc; omega
    have hAdd : insert t F ∈ fam := by
      apply Finset.mem_filter.2; refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | hh
        · exact ⟨direct_sub ht hs,htc⟩
        · exact hFg.1 a hh
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with h1 | h1
        · subst a; exact hd b (Finset.mem_of_mem_insert_of_ne hb hab.symm)
        rcases Finset.mem_insert.1 hb with h2 | h2
        · subst b; exact (hd a h1).symm
        · exact hFg.2 a h1 b h2 hab
    have hc := hm _ hAdd
    rw [Finset.card_insert_of_notMem htn] at hc; omega
  let res := R.powerset.filter (Direct A)
  have hem : ∅ ∈ res := by
    apply Finset.mem_filter.2
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset _),(direct_iff _ (Equiv.refl (∅:Finset I))).2 (linearIndependent_empty_type)⟩
  obtain ⟨S,hS,hSm⟩ := res.exists_max_image Finset.card ⟨_,hem⟩
  obtain ⟨hSR,hSd⟩ := Finset.mem_filter.1 hS
  have hsub : S⊆R := Finset.mem_powerset.1 hSR
  refine ⟨F,S,hFg.1,hFg.2,hsub,hSd,hR S hsub hSd,?_⟩
  intro i hi hiS hD
  have hc := hSm _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hi hsub),hD⟩)
  rw [Finset.card_insert_of_notMem hiS] at hc; omega

/-- The effective subspace-SG step.  There are fewer than `k` common generators
    such that at least `|E|/(6|I|)` site frames have a nonzero vector in their span.
    Applied to the shifted-scalar columns, this vector is a nonzero bounded-height
    multiple of the site lift. -/
theorem residual_capture [DecidableEq I] [Nonempty M] (A : I → Matrix D M ℝ)
    (ha : ∀ i, Function.Injective (A i).mulVec) (edge : E → Fin 3 → I)
    (hPair : ∀ i j, i ≠ j → Function.Injective (fun e => (edge e i, edge e j)))
    {r k : ℕ} (hE : ∀ e, ∃ T : Submodule ℝ (D→ℝ), finrank ℝ T ≤ r ∧ ∀ x c, (A (edge e x)).col c ∈ T)
    (hDim : 2*r ≤ 5*Fintype.card M) (hk : 20*(Fintype.card I)^2 < k*Fintype.card E) :
    ∃ S R : Finset I, S.card < k ∧ Fintype.card E ≤ 6*(Fintype.card I)*R.card ∧
      ∀ i ∈ R, ∃ z : M → ℝ, z≠0 ∧ A i *ᵥ z ∈ siteSpan A S := by
  classical
  have hkpos : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk
  obtain ⟨F,S,hF,hdis, hSsub,hS,hSc,hmax⟩ := partition_blocks A hkpos
  let C := F.biUnion _root_.id
  let R := Cᶜ
  let dec (s : F) : Fin k ≃ s.1 := (s.1.equivFinOfCardEq (hF _ s.2).2).symm
  let lab (v : F×Fin k) : I := (dec v.1 v.2).1
  have hlab : Function.Injective lab := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have he : a=b := by
      by_contra hn
      apply Finset.disjoint_left.1 (hdis _ a.2 _ b.2 (fun hc => hn (Subtype.ext hc))) (dec a x).2
      simpa only [← show (dec a x).val = (dec b y).val from h] using (dec b y).2
    subst b
    have : x=y := (dec a).injective (Subtype.ext h)
    cases this; rfl
  have hsurj {i : I} (hi : i∈C) : ∃ q, lab q=i := by
    obtain ⟨s,hs,h⟩ := Finset.mem_biUnion.1 hi
    refine ⟨(⟨s,hs⟩,(dec ⟨s,hs⟩).symm ⟨i,h⟩),?_⟩
    simp [lab]
  let good := Finset.univ.filter (fun e : E => ∀ t, edge e t ∈ C)
  choose f hf using fun (e : good) (t : Fin 3) => hsurj ((Finset.mem_filter.1 e.2).2 t)
  have hpair' (a b : Fin 3) (hab : a≠b) : Function.Injective (fun e : good => (f e a,f e b)) := by
    intro x y he
    apply Subtype.ext
    apply hPair a b hab
    have e1 : f x a = f y a := congrArg Prod.fst he
    have e2 : f x b = f y b := congrArg Prod.snd he
    exact Prod.ext ((hf x a).symm.trans ((congrArg lab e1).trans (hf y a)))
      ((hf x b).symm.trans ((congrArg lab e2).trans (hf y b)))
  have hA (g : F) : Function.Injective (groupMat (fun v => A (lab v)) g).mulVec :=
    Matrix.mulVec_injective_iff.mpr ((direct_iff A (dec g)).1 (hF _ g.2).1)
  have hbound := linear_edge_count f (fun v => A (lab v)) hA (r:=r) (fun e => by simpa only [hf] using hE e.1) hpair' hDim
  have hcard := Fintype.card_le_of_injective lab hlab
  simp only [Fintype.card_coe,Fintype.card_fin] at hbound
  have hgood : good.card * k ≤ 10*(Fintype.card I)^2 :=
    hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard _))
  have hbad (e : (goodᶜ : Finset E)) : ∃ a : Fin 3, edge e.1 a ∈ R := by
    have hn := Finset.mem_compl.1 e.2
    simpa [good,R] using hn
  choose b hb using hbad
  let fbad (e : (goodᶜ : Finset E)) : Fin 3×R×I := (b e,⟨edge e.1 (b e),hb e⟩,edge e.1 (b e+1))
  have hinjb : Function.Injective fbad := by
    intro x y he
    have hh : b x=b y := congrArg Prod.fst he
    have h1 : edge x.1 (b x)=edge y.1 (b y) := congrArg (fun p : Fin 3×R×I => p.2.1.1) he
    have h2 : edge x.1 (b x+1)=edge y.1 (b y+1) := congrArg (fun p : Fin 3×R×I => p.2.2) he
    rw [← hh] at h1 h2
    have ho (a : Fin 3) : a ≠ a+1 := by fin_cases a <;> decide
    exact Subtype.ext <| hPair (b x) (b x+1) (ho _) (Prod.ext h1 h2)
  have hNb := Fintype.card_le_of_injective fbad hinjb
  simp only [Fintype.card_coe,Finset.card_compl,Fintype.card_prod,Fintype.card_fin] at hNb
  have hgood' : 2*good.card < Fintype.card E := by
    by_contra! ht
    nlinarith [Nat.mul_le_mul_left k ht]
  have hgoodN : good.card ≤ Fintype.card E := Finset.card_le_univ _
  have hloss : Fintype.card E ≤ 6*(Fintype.card I)*R.card := by
    rw [show 6*Fintype.card I*R.card = 2*(3*(R.card*Fintype.card I)) by ring]
    omega
  refine ⟨S,R,hSc,hloss,?_⟩
  intro i hi
  by_cases his : i∈S
  · let c : M := Classical.choice inferInstance
    refine ⟨Pi.single c 1, by simp, ?_⟩
    rw [Matrix.mulVec_single_one]
    apply Submodule.subset_span
    exact Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨his,c,rfl⟩⟩
  · exact capture_of_stall ha hS i (hmax i hi his)

/-- Coordinate-free form for a possibly infinite ambient vector space.  Produces
    explicit coefficient-vector expansions of every captured label with the same
    basis of bounded multipliers on all chosen anchors. -/
theorem residual_maps {V : Type*} [AddCommGroup V] [Module ℝ V] [Nonempty M]
    (A : I → (M → ℝ) →ₗ[ℝ] V) (ha : ∀ i, Function.Injective (A i))
    (edge : E → Fin 3 → I) (hPair : ∀ i j, i ≠ j → Function.Injective (fun e => (edge e i,edge e j)))
    {r k : ℕ} (hr : ∀ e, finrank ℝ (⨆ t, (A (edge e t)).range : Submodule ℝ V) ≤ r)
    (hDim : 2*r ≤ 5*Fintype.card M) (hk : 20*(Fintype.card I)^2 < k*Fintype.card E) :
    ∃ S R : Finset I, S.card<k ∧ Fintype.card E ≤ 6*(Fintype.card I)*R.card ∧
      ∀ i ∈ R, ∃ z : M→ℝ, z≠0 ∧ ∃ w : I→M→ℝ, A i z = ∑ j ∈ S, A j (w j) := by
  classical
  let W : Submodule ℝ V := ⨆ i, (A i).range
  have hw (i : I) (z : M→ℝ) : A i z ∈ W := (le_iSup (fun j => (A j).range) i) ⟨z,rfl⟩
  let b := (Module.finBasis ℝ W).equivFun
  obtain ⟨ret,hRet⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let p := b.toLinearMap ∘ₗ ret
  let q := W.subtype ∘ₗ b.symm.toLinearMap
  have hqp {v : V} (hv : v∈W) : q (p v) = v := by
    have he : ret v = (⟨v,hv⟩ : W) := LinearMap.congr_fun hRet ⟨v,hv⟩
    simp [q,p,he]
  let B := fun i => (p ∘ₗ A i).toMatrix'
  have hB (i : I) : (B i).mulVecLin = p ∘ₗ A i := by simp [B,← toLin'_apply']
  have hBv (i : I) (z : M→ℝ) : B i *ᵥ z = p (A i z) := LinearMap.congr_fun (hB i) z
  have hb (i : I) : Function.Injective (B i).mulVec := by
    intro x y he
    have hq := congrArg q he
    change q (B i *ᵥ x) = q (B i *ᵥ y) at hq
    rw [hBv,hBv,hqp (hw i x),hqp (hw i y)] at hq
    exact ha i hq
  have hc (e : E) : ∃ T : Submodule ℝ _, finrank ℝ T ≤ r ∧ ∀ x c, (B (edge e x)).col c ∈ T := by
    let S := ⨆ t, (A (edge e t)).range
    refine ⟨S.map p,(Submodule.finrank_map_le _ _).trans (hr e),?_⟩
    intro x c
    refine ⟨A (edge e x) (Pi.single c 1),(le_iSup (fun t => (A (edge e t)).range) x) ⟨_,rfl⟩,?_⟩
    rw [← hBv, Matrix.mulVec_single_one]
  obtain ⟨S,R,hS,hR,hCap⟩ := residual_capture B hb edge hPair hc hDim hk
  refine ⟨S,R,hS,hR,?_⟩
  intro i hi
  obtain ⟨z,hz,hRz⟩ := hCap i hi
  rw [siteSpan,Submodule.span_iUnion₂] at hRz
  simp_rw [← Matrix.range_mulVecLin] at hRz
  obtain ⟨v,hv⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hRz
  choose w hw' using fun j => (v j).2
  refine ⟨z,hz,w,?_⟩
  have he : ∑ j ∈ S, B j *ᵥ w j = B i *ᵥ z := by simpa only [← Matrix.mulVecLin_apply, hw'] using hv
  have hq := congrArg q he
  have hqA (j : I) (x : M→ℝ) : q (p (A j x)) = A j x := hqp (hw j x)
  simp only [map_sum,hBv,hqA] at hq
  exact hq.symm

#print axioms residual_capture
#print axioms residual_maps

end
end Erdos101.Block30
