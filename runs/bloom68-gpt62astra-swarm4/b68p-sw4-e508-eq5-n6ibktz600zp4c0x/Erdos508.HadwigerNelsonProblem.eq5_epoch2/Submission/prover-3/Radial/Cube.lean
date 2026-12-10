import Submission.Radial.Defs

/-!
# The finite cube test for the exceptional mask

The block is indexed in the order `true, false` on *both* axes. Thus the positive
entry `t` tests a flip from `false` in the column to `true` in the row.
`eval` is normalized by the number of vertices, **not** by the number of pairs.

## Application interface

* `row_gram`, `abs_sum_weight_inner_le`, `abs_eval_inner_le`: Gram identity and feature bounds.
* `exceptional_iff_coordDiff`, `eval_const`, `eval_mask`: the exceptional differences are zero
  and the positive standard basis vectors; the test of their mask is `1 + m/2*t`.
* `jump_eq_zero_of_eval_bound`: it suffices to bound each test by `rowFactor m t * B`,
  with `B` independent of `m,t`. `abs_eval_limit_le` transfers such a bound to an entrywise limit.
* `levels_eq_of_avg_inner`: given `μ : Radial.IM G` and `X Y : (m : ℕ) → G → Vertex m → E`,
  supply the two uniform norm bounds and the entrywise identity of the average with
  `if Exceptional b c then hit else miss`. The conclusion is `hit = miss`.

The identification of a particular application's kernel with this mask must be supplied
by the caller; no representation or Fourier theorem is assumed here.
-/

noncomputable section
namespace Radial.Cube

open Finset
open scoped InnerProductSpace

abbrev Vertex (m : ℕ) := Fin m → Bool
abbrev Kernel (m : ℕ) := Vertex m → Vertex m → ℝ

@[simp] theorem card_vertex (m : ℕ) : Fintype.card (Vertex m) = 2 ^ m := by
  simp [Vertex, Fintype.card_pi]

/-- Rows (and columns) `true, false`: the matrix `[[1,t],[-t,1]]`. -/
def block (t : ℝ) : Bool → Bool → ℝ
  | true, true => 1
  | true, false => t
  | false, true => -t
  | false, false => 1

/-- Real tensor product of the `m` identical two-by-two blocks. -/
def weight {m : ℕ} (t : ℝ) (b c : Vertex m) : ℝ := ∏ j, block t (b j) (c j)

/-- Weighted test of an arbitrary scalar kernel. -/
def eval {m : ℕ} (t : ℝ) (k : Kernel m) : ℝ :=
  (∑ b, ∑ c, weight t b c * k b c) / (2 : ℝ)^m

/-- The common row norm (equivalently `(1 + t²)^(m/2)` in real powers). -/
def rowFactor (m : ℕ) (t : ℝ) : ℝ := √((1 + t^2)^m)

private theorem block_gram (t : ℝ) (u v : Bool) :
    ∑ x : Bool, block t u x * block t v x = if u = v then 1 + t^2 else 0 := by
  cases u <;> cases v <;> simp [block] <;> ring

/-- Exact row Gram matrix, including the empty cube. -/
theorem row_gram {m : ℕ} (t : ℝ) (b b' : Vertex m) :
    ∑ c, weight t b c * weight t b' c = if b = b' then (1 + t^2)^m else 0 := by
  classical
  calc
    _ = ∏ j, ∑ x : Bool, block t (b j) x * block t (b' j) x := by
      simp only [Fintype.prod_sum, Finset.prod_mul_distrib, weight]
    _ = _ := by simp only [block_gram, Fintype.prod_ite_zero, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, funext_iff]

section Features
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply the transposed tensor matrix to a vector-valued column. -/
def mix (t : ℝ) (X : Vertex m → E) (c : Vertex m) : E := ∑ b, weight t b c • X b

/-- Orthogonality gives the exact Hilbert-valued energy identity. -/
theorem mix_energy (t : ℝ) (X : Vertex m → E) :
    ∑ c, ‖mix t X c‖^2 = (1 + t^2)^m * ∑ b, ‖X b‖^2 := by
  classical
  let f (b b' c : Vertex m) := (weight t b c * weight t b' c) * ⟪X b', X b⟫_ℝ
  calc
    _ = ∑ c, ∑ b, ∑ b', f b b' c := by
      simp only [mix, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, f, mul_assoc]
    _ = ∑ b, ∑ b', ∑ c, f b b' c := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [f, ← Finset.sum_mul, row_gram, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, real_inner_self_eq_norm_sq, Finset.mul_sum]

/-- Unnormalized estimate for arbitrary real Hilbert feature maps. Completeness is not needed. -/
theorem abs_sum_weight_inner_le (t : ℝ) (X Y : Vertex m → E) {K : ℝ}
    (hX : ∀ b, ‖X b‖ ≤ K) (hY : ∀ c, ‖Y c‖ ≤ K) :
    |∑ b, ∑ c, weight t b c * ⟪X b, Y c⟫_ℝ| ≤ (2 : ℝ)^m * rowFactor m t * K^2 := by
  classical
  let N := (2 : ℝ)^m
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hNK : 0 ≤ N*K^2 := mul_nonneg hN (sq_nonneg _)
  have hR : 0 ≤ (1 + t^2)^m := by positivity
  have sqBound (Z : Vertex m → E) (hZ : ∀ i, ‖Z i‖ ≤ K) :
      ∑ i, ‖Z i‖^2 ≤ N*K^2 := calc
    _ ≤ ∑ _i : Vertex m, K^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hZ i) _
    _ = _ := by simp [N]
  calc
    _ = |∑ c, ⟪mix t X c, Y c⟫_ℝ| := by rw [Finset.sum_comm]; simp [mix, sum_inner, real_inner_smul_left]
    _ ≤ ∑ c, |⟪mix t X c, Y c⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, ‖mix t X c‖ * ‖Y c‖ := sum_le_sum fun _ _ => abs_real_inner_le_norm _ _
    _ ≤ √(∑ c, ‖mix t X c‖^2) * √(∑ c, ‖Y c‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √((1 + t^2)^m * (N*K^2)) * √(N*K^2) := by
      rw [mix_energy]
      exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sqBound X hX) hR))
        (Real.sqrt_le_sqrt (sqBound Y hY)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul hR, mul_assoc, Real.mul_self_sqrt hNK]; unfold rowFactor N; ring

/-- Normalized estimate. No sign assumption on `t` or separate nonnegativity assumption on `K`. -/
theorem abs_eval_inner_le (t : ℝ) (X Y : Vertex m → E) {K : ℝ}
    (hX : ∀ b, ‖X b‖ ≤ K) (hY : ∀ c, ‖Y c‖ ≤ K) :
    |eval t (fun b c => ⟪X b, Y c⟫_ℝ)| ≤ rowFactor m t * K^2 := by
  rw [eval, abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ)^m), div_le_iff₀ (by positivity)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using abs_sum_weight_inner_le t X Y hX hY

end Features

section Tests
variable {m : ℕ}

theorem eval_add (t : ℝ) (k l : Kernel m) :
    eval t (fun b c => k b c + l b c) = eval t k + eval t l := by
  simp only [eval, mul_add, sum_add_distrib, add_div]

theorem eval_smul (t r : ℝ) (k : Kernel m) :
    eval t (fun b c => r * k b c) = r * eval t k := by
  simp only [eval, mul_left_comm (weight t _ _) r, ← Finset.mul_sum, mul_div_assoc]

theorem eval_sum {ι : Type*} (s : Finset ι) (t : ℝ) (k : ι → Kernel m) :
    eval t (fun b c => ∑ i ∈ s, k i b c) = ∑ i ∈ s, eval t (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | insert i s hi ih => simp only [sum_insert hi, eval_add, ih]

/-- A product kernel, with possibly different factors at each coordinate. -/
def tensor (k : Fin m → Bool → Bool → ℝ) : Kernel m := fun b c => ∏ j, k j (b j) (c j)

def localEval (t : ℝ) (h : Bool → Bool → ℝ) : ℝ :=
  (∑ u : Bool, ∑ v : Bool, block t u v * h u v) / 2

/-- Product kernels have a product of single-coordinate evaluations. -/
theorem eval_tensor (t : ℝ) (k : Fin m → Bool → Bool → ℝ) :
    eval t (tensor k) = ∏ j, localEval t (k j) := by
  classical
  simp only [eval, weight, tensor, localEval, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, Fintype.prod_sum, prod_mul_distrib]

private theorem localEval_one (t : ℝ) : localEval t (fun _ _ => 1) = 1 := by
  simp [localEval, block]

@[simp] theorem eval_one (m : ℕ) (t : ℝ) : eval (m := m) t (fun _ _ => 1) = 1 := by
  have h : tensor (m := m) (fun _ _ _ => 1) = fun _ _ => 1 := by
    funext b c; simp [tensor]
  simpa only [h, prod_const_one, localEval_one] using eval_tensor (m := m) t (fun _ _ _ => 1)

@[simp] theorem eval_const (m : ℕ) (t r : ℝ) : eval (m := m) t (fun _ _ => r) = r := by
  simpa only [eval_one, mul_one] using eval_smul (m := m) t r (fun _ _ => 1)

/-- Row `b` is obtained from column `c` by changing precisely coordinate `i`, upwards. -/
def FlipAt (i : Fin m) (b c : Vertex m) : Prop :=
  b i = true ∧ c i = false ∧ ∀ j, j ≠ i → b j = c j

instance (i : Fin m) (b c : Vertex m) : Decidable (FlipAt i b c) := by
  unfold FlipAt; infer_instance

/-- The exceptional pairs: zero difference or a single positive basis-vector difference. -/
def Exceptional (b c : Vertex m) : Prop := b = c ∨ ∃ i, FlipAt i b c

instance (b c : Vertex m) : Decidable (Exceptional b c) := by
  unfold Exceptional; infer_instance

theorem flipAt_iff_update (i : Fin m) (b c : Vertex m) :
    FlipAt i b c ↔ c i = false ∧ b = Function.update c i true := by
  constructor
  · rintro ⟨hb, hc, hrest⟩
    refine ⟨hc, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j; simpa using hb
    · simpa [Function.update_of_ne hj] using hrest j hj
  · rintro ⟨hc, rfl⟩
    exact ⟨by simp, hc, fun j hj => Function.update_of_ne hj _ _⟩

/-- Difference in the integer coordinates of the Boolean vertices (`false = 0`, `true = 1`). -/
def coordDiff (b c : Vertex m) (j : Fin m) : ℤ := ((b j).toNat : ℤ) - ((c j).toNat : ℤ)

private theorem diff_zero (b c : Vertex m) (j : Fin m) : coordDiff b c j = 0 ↔ b j = c j := by
  cases hb : b j <;> cases hc : c j <;> norm_num [coordDiff, hb, hc, Bool.toNat]

private theorem diff_one (b c : Vertex m) (j : Fin m) :
    coordDiff b c j = 1 ↔ b j = true ∧ c j = false := by
  cases hb : b j <;> cases hc : c j <;> norm_num [coordDiff, hb, hc, Bool.toNat]

theorem coordDiff_eq_zero_iff (b c : Vertex m) : coordDiff b c = 0 ↔ b = c := by
  simp only [funext_iff, Pi.zero_apply, diff_zero]

theorem flipAt_iff_coordDiff (i : Fin m) (b c : Vertex m) :
    FlipAt i b c ↔ coordDiff b c = Pi.single i 1 := by
  constructor
  · rintro ⟨hb, hc, he⟩; funext j
    by_cases hj : j = i
    · subst j; rw [Pi.single_eq_same]; exact (diff_one b c i).2 ⟨hb, hc⟩
    · rw [Pi.single_eq_of_ne hj]; exact (diff_zero b c j).2 (he j hj)
  · intro h
    have hi := congrFun h i
    rw [Pi.single_eq_same, diff_one] at hi
    refine ⟨hi.1, hi.2, fun j hj => ?_⟩
    have he := congrFun h j
    rwa [Pi.single_eq_of_ne hj, diff_zero] at he

/-- Bridge to the exceptional set `{0, e₁, …, eₘ}` on the free integer coordinates. -/
theorem exceptional_iff_coordDiff (b c : Vertex m) :
    Exceptional b c ↔ coordDiff b c = 0 ∨ ∃ i, coordDiff b c = Pi.single i 1 := by
  simp only [Exceptional, flipAt_iff_coordDiff, coordDiff_eq_zero_iff]

/-- The `{0,1}`-valued indicator, independent of `t`. -/
def mask (b c : Vertex m) : ℝ := if Exceptional b c then 1 else 0

theorem mask_eq_one_iff (b c : Vertex m) : mask b c = 1 ↔ Exceptional b c := by
  classical
  simp [mask]

theorem mask_eq_zero_iff (b c : Vertex m) : mask b c = 0 ↔ ¬ Exceptional b c := by
  classical
  simp [mask]

private theorem FlipAt.ne {i : Fin m} {b c : Vertex m} (h : FlipAt i b c) : b ≠ c := by
  rintro rfl
  exact (by decide : true ≠ false) (h.1.symm.trans h.2.1)

private theorem FlipAt.unique {i j : Fin m} {b c : Vertex m} (hi : FlipAt i b c)
    (hj : FlipAt j b c) : i = j := by
  by_contra h
  exact (by decide : true ≠ false) (hi.1.symm.trans ((hj.2.2 i h).trans hi.2.1))

private def diagBlock (u v : Bool) : ℝ := if u = v then 1 else 0

private def flipBlock (i j : Fin m) (u v : Bool) : ℝ :=
  if (j = i → u = true ∧ v = false) ∧ (j ≠ i → u = v) then 1 else 0

private theorem diag_tensor (b c : Vertex m) :
    tensor (fun _ => diagBlock) b c = if b = c then 1 else 0 := by
  simp only [tensor, diagBlock, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

private theorem flip_tensor (i : Fin m) (b c : Vertex m) :
    tensor (flipBlock i) b c = if FlipAt i b c then 1 else 0 := by
  classical
  have h : (∀ j, (j = i → b j = true ∧ c j = false) ∧ (j ≠ i → b j = c j)) ↔ FlipAt i b c := by
    constructor
    · intro h; exact ⟨((h i).1 rfl).1, ((h i).1 rfl).2, fun j => (h j).2⟩
    · rintro ⟨hb, hc, hrest⟩ j; exact ⟨fun e => e ▸ ⟨hb, hc⟩, hrest j⟩
  simp only [tensor, flipBlock, Fintype.prod_boole, h]

private theorem mask_decomp (b c : Vertex m) :
    mask b c = tensor (fun _ => diagBlock) b c + ∑ i, tensor (flipBlock i) b c := by
  classical
  rw [diag_tensor]
  simp_rw [flip_tensor]
  rw [Fintype.sum_ite_eq_ite_exists (fun i => FlipAt i b c) (fun _ _ => FlipAt.unique)]
  unfold mask
  by_cases hf : ∃ i, FlipAt i b c
  · have he : b ≠ c := hf.elim fun _ h => h.ne
    rw [if_pos (show Exceptional b c from Or.inr hf), if_neg he, if_pos hf, zero_add]
  · rw [if_neg hf, add_zero]
    by_cases he : b = c
    · rw [if_pos (show Exceptional b c from Or.inl he), if_pos he]
    · rw [if_neg (show ¬Exceptional b c from not_or_intro he hf), if_neg he]

private theorem eval_diag (m : ℕ) (t : ℝ) : eval (m := m) t (tensor (fun _ => diagBlock)) = 1 := by
  have h : localEval t diagBlock = 1 := by norm_num [localEval, diagBlock, block]
  simp [eval_tensor, h]

private theorem eval_flip (t : ℝ) (i : Fin m) : eval t (tensor (flipBlock i)) = t/2 := by
  have h (j : Fin m) : localEval t (flipBlock i j) = if j = i then t/2 else 1 := by
    by_cases hj : j = i <;> norm_num [localEval, flipBlock, block, hj]
  simp [eval_tensor, h]

/-- The diagonal contributes `1` and each positive-flip face contributes `t/2`. -/
theorem eval_mask (m : ℕ) (t : ℝ) : eval (m := m) t mask = 1 + (m : ℝ)/2*t := by
  rw [show (mask : Kernel m) = _ from funext fun b => funext fun c => mask_decomp b c,
    eval_add, eval_diag, eval_sum]
  simp only [eval_flip, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The application kernel with background `base` and excess `jump` on the mask. -/
def affineMask (m : ℕ) (base jump : ℝ) : Kernel m := fun b c => base + jump * mask b c

theorem affineMask_apply (base jump : ℝ) (b c : Vertex m) :
    affineMask m base jump b c = if Exceptional b c then base + jump else base := by
  by_cases h : Exceptional b c <;> simp [affineMask, mask, h]

theorem eval_affineMask (m : ℕ) (t base jump : ℝ) :
    eval t (affineMask m base jump) = base + jump * (1 + (m : ℝ)/2*t) := by
  unfold affineMask
  rw [eval_add, eval_const, eval_smul, eval_mask]

end Tests

section Transfer
variable {m : ℕ} {G : Type*}

private theorem bd_const (r : ℝ) : Bd (fun _ : G => r) := ⟨|r|, fun _ => le_rfl⟩

private theorem bd_scale (r : ℝ) {f : G → ℝ} (h : Bd f) : Bd (fun x => r * f x) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨|r| * C, fun x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)⟩

private theorem bd_finsum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ) (h : ∀ i, Bd (f i)) :
    Bd (fun x => ∑ i ∈ s, f i x) := by
  choose C hC using h
  exact ⟨∑ i ∈ s, C i, fun x => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hC i x)⟩

variable [AddCommGroup G]

private theorem avg_finsum (μ : IM G) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ)
    (h : ∀ i, Bd (f i)) : μ.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.avg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using μ.const 0
  | insert i s hi ih => simp only [sum_insert hi]; rw [μ.add _ _ (h i) (bd_finsum s f h), ih]

/-- `eval` commutes with entrywise averaging. Only finite linearity on bounded functions is used. -/
theorem eval_avg (μ : IM G) (t : ℝ) (k : G → Kernel m) (hk : ∀ b c, Bd (fun x => k x b c)) :
    eval t (fun b c => μ.avg (fun x => k x b c)) = μ.avg (fun x => eval t (k x)) := by
  let f (b c : Vertex m) (x : G) := weight t b c * k x b c
  have hf (b c : Vertex m) : Bd (f b c) := bd_scale _ (hk b c)
  have hr (b : Vertex m) := bd_finsum univ (f b) (hf b)
  have row (b : Vertex m) : μ.avg (fun x => ∑ c, f b c x) = ∑ c, weight t b c * μ.avg (fun x => k x b c) := by
    rw [avg_finsum μ univ (f b) (hf b)]
    exact sum_congr rfl fun c _ => μ.smul _ _ (hk b c)
  simp only [eval, div_eq_inv_mul]
  rw [μ.smul _ _ (bd_finsum univ _ hr), avg_finsum μ univ _ hr]
  simp_rw [row]

/-- A pointwise bound on the signed test passes to the entrywise mean with *the same* bound. -/
theorem abs_eval_avg_le (μ : IM G) (t : ℝ) (k : G → Kernel m) (hk : ∀ b c, Bd (fun x => k x b c))
    {C : ℝ} (h : ∀ x, |eval t (k x)| ≤ C) :
    |eval t (fun b c => μ.avg (fun x => k x b c))| ≤ C := by
  have hb : Bd (fun x => eval t (k x)) := ⟨C, h⟩
  rw [eval_avg μ t k hk, abs_le]
  constructor
  · simpa only [μ.const] using μ.mono _ _ (bd_const (-C)) hb (fun x => (abs_le.mp (h x)).1)
  · simpa only [μ.const] using μ.mono _ _ hb (bd_const C) (fun x => (abs_le.mp (h x)).2)

/-- Ready-to-use estimate for a cube of averaged Hilbert coefficients. No exchange of two means. -/
theorem abs_eval_avg_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : IM G) (t : ℝ) (X Y : G → Vertex m → E) {K : ℝ}
    (hX : ∀ x b, ‖X x b‖ ≤ K) (hY : ∀ x c, ‖Y x c‖ ≤ K) :
    |eval t (fun b c => μ.avg (fun x => ⟪X x b, Y x c⟫_ℝ))| ≤ rowFactor m t * K^2 := by
  apply abs_eval_avg_le μ t (fun x b c => ⟪X x b, Y x c⟫_ℝ)
  · intro b c
    exact ⟨K*K, fun x => (abs_real_inner_le_norm _ _).trans (mul_le_mul (hX x b) (hY x c)
      (norm_nonneg _) ((norm_nonneg _).trans (hX x b)))⟩
  · exact fun x => abs_eval_inner_le t (X x) (Y x) (hX x) (hY x)

open Filter Topology

/-- No compactness principle is needed: `eval` is a finite sum of entries. -/
theorem tendsto_eval {α : Type*} {l : Filter α} (t : ℝ) {k : α → Kernel m} {k₀ : Kernel m}
    (h : ∀ b c, Tendsto (fun x => k x b c) l (𝓝 (k₀ b c))) :
    Tendsto (fun x => eval t (k x)) l (𝓝 (eval t k₀)) :=
  (tendsto_finsetSum univ fun b _ => tendsto_finsetSum univ fun c _ =>
    (h b c).const_mul (weight t b c)).div_const _

/-- Transfer to a pointwise limit along any nontrivial filter, including nets. -/
theorem abs_eval_limit_le {α : Type*} {l : Filter α} [l.NeBot] (t : ℝ)
    {k : α → Kernel m} {k₀ : Kernel m} (h : ∀ b c, Tendsto (fun x => k x b c) l (𝓝 (k₀ b c)))
    {C : ℝ} (hC : ∀ᶠ x in l, |eval t (k x)| ≤ C) : |eval t k₀| ≤ C :=
  le_of_tendsto (tendsto_eval t h).abs hC

end Transfer

section Growth

theorem rowFactor_eq_rpow (m : ℕ) (t : ℝ) : rowFactor m t = (1 + t^2)^((m : ℝ)/2) := by
  rw [rowFactor, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
  congr 1; ring

theorem rowFactor_le_sqrt_exp (m : ℕ) (t : ℝ) : rowFactor m t ≤ √(Real.exp ((m : ℝ)*t^2)) := by
  apply Real.sqrt_le_sqrt
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  simpa only [add_comm] using Real.add_one_le_exp (t^2)

/-- Uniform row bound whenever `m*t² ≤ 1`. -/
theorem rowFactor_le_sqrt_e {m : ℕ} {t : ℝ} (h : (m : ℝ)*t^2 ≤ 1) :
    rowFactor m t ≤ √(Real.exp 1) :=
  (rowFactor_le_sqrt_exp _ _).trans (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr h))

theorem rowFactor_inv_sqrt_le {m : ℕ} (hm : 0 < m) :
    rowFactor m (1/√(m : ℝ)) ≤ √(Real.exp 1) := by
  apply rowFactor_le_sqrt_e
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_one_div, div_self hm']

/-- An integer-parametrized subfamily avoids real powers in the growth argument. -/
theorem rowFactor_square_le (n : ℕ) : rowFactor (n^2) (1/(n : ℝ)) ≤ √(Real.exp 1) := by
  apply rowFactor_le_sqrt_e
  by_cases hn : n = 0
  · simp [hn]
  · simp [Nat.cast_pow, one_div, hn]

theorem eval_affineMask_square (n : ℕ) (base jump : ℝ) :
    eval (1/(n : ℝ)) (affineMask (n^2) base jump) = base + jump * (1 + (n : ℝ)/2) := by
  rw [eval_affineMask, Nat.cast_pow]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · field_simp

/-- Already a uniform bound along `m=n²`, `t=1/n`, for `n>0`, forces the excess to vanish. -/
theorem jump_eq_zero_of_bounded_square_tests {base jump B : ℝ}
    (h : ∀ n : ℕ, 0 < n → |eval (1/(n : ℝ)) (affineMask (n^2) base jump)| ≤ B) : jump = 0 := by
  by_contra hd
  have hp := abs_pos.mpr hd
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (2*(B + |base+jump|)/|jump|))
  have hn' : 0 < (n : ℝ) := (le_max_left _ _).trans_lt hn
  have hbig := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hn)
  have ha := h n (Nat.cast_pos.mp hn')
  rw [eval_affineMask_square] at ha
  have bound : |jump| * ((n : ℝ)/2) ≤ B + |base+jump| := calc
    _ = |(base + jump*(1+(n : ℝ)/2)) - (base+jump)| := by
      rw [show (base + jump*(1+(n : ℝ)/2)) - (base+jump) = jump*((n : ℝ)/2) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)/2)]
    _ ≤ _ := (abs_sub _ _).trans (add_le_add_left ha _)
  linarith only [bound, hbig]

/-- General exceptional-mask contradiction: the feature-type bound has no dimension-dependent
constant apart from `rowFactor`, so it can hold for all positive tests only if `jump = 0`. -/
theorem jump_eq_zero_of_eval_bound {base jump B : ℝ}
    (h : ∀ (m : ℕ) (t : ℝ), 0 < t → |eval t (affineMask m base jump)| ≤ rowFactor m t * B) :
    jump = 0 := by
  apply jump_eq_zero_of_bounded_square_tests (B := √(Real.exp 1) * |B|)
  intro n hn
  calc
    _ ≤ _ := h (n^2) (1/(n : ℝ)) (by positivity)
    _ ≤ rowFactor (n^2) (1/(n : ℝ)) * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (rowFactor_square_le n) (abs_nonneg B)

/-- Direct application with entrywise identities supplied by a scalar invariant mean. -/
theorem jump_eq_zero_of_avg_inner {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : IM G) (X Y : (m : ℕ) → G → Vertex m → E) {K base jump : ℝ}
    (hX : ∀ m x b, ‖X m x b‖ ≤ K) (hY : ∀ m x c, ‖Y m x c‖ ≤ K)
    (hk : ∀ m b c, μ.avg (fun x => ⟪X m x b, Y m x c⟫_ℝ) = affineMask m base jump b c) :
    jump = 0 := by
  apply jump_eq_zero_of_eval_bound (B := K^2)
  intro m t _
  rw [← show (fun b c => μ.avg (fun x => ⟪X m x b, Y m x c⟫_ℝ)) = affineMask m base jump from
    funext fun b => funext fun c => hk m b c]
  exact abs_eval_avg_inner_le μ t (X m) (Y m) (hX m) (hY m)

/-- Two-level form of the mean application. In §III take `hit = g(0)` and `miss = c`. -/
theorem levels_eq_of_avg_inner {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (μ : IM G) (X Y : (m : ℕ) → G → Vertex m → E) {K hit miss : ℝ}
    (hX : ∀ m x b, ‖X m x b‖ ≤ K) (hY : ∀ m x c, ‖Y m x c‖ ≤ K)
    (hk : ∀ m b c, μ.avg (fun x => ⟪X m x b, Y m x c⟫_ℝ) = if Exceptional b c then hit else miss) :
    hit = miss := by
  apply sub_eq_zero.mp
  apply jump_eq_zero_of_avg_inner (base := miss) μ X Y hX hY
  intro m b c
  rw [affineMask_apply, add_sub_cancel]
  exact hk m b c

end Growth

end Radial.Cube
