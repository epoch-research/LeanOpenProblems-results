import Submission.ClipPair
import Submission.DenseRoots

/-!
# A finite signed-frame law as a four-linear form

The input `z i` is always in geometric order `(P₁,P₂,P₃,P₄)`. The order of
arguments of `form` is instead `(P₁,P₂,P₄,P₃)`, so that `Clip.oddPair` tests
`(P₁,P₄)` and `Clip.evenPair` tests `(P₂,P₃)`. The only mask in the form is
`DenseRoots.FourDistinct`; `DenseRoots.evenExt` itself discards all zero and
out-of-range roots. The original weights are not renormalized after masking.
-/

namespace Erdos773.FrameForm

open scoped BigOperators
open DenseRoots

noncomputable section

variable {ι : Type*}

/-- Four distinct absolute roots, in the conventional coordinate order. -/
abbrev genuine (z : Fin 4 → ℤ) : Prop := FourDistinct (z 0) (z 1) (z 2) (z 3)

/-- Equivalent functional formulation of the exact same genuine mask. -/
theorem genuine_iff_injective (z : Fin 4 → ℤ) :
    genuine z ↔ Function.Injective (fun j => (z j).natAbs) := by
  simpa only [genuine, FourDistinct, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, (show (2 : Fin 3).succ = 3 by decide)] using
    (List.nodup_ofFn (f := fun j => (z j).natAbs))

/-- Signed evaluation by the zero extension is linear, including at the boundary. -/
private def evalAt (N : ℕ) (u : ℤ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun g := evenExt g u
  map_add' a b := by
    by_cases h : 0 < u.natAbs ∧ u.natAbs ≤ N
    · simp only [evenExt, dif_pos h, Pi.add_apply]
    · simp only [evenExt, dif_neg h, add_zero]
  map_smul' r a := by by_cases h : 0 < u.natAbs ∧ u.natAbs ≤ N <;> simp [evenExt, h]

private def atom (N : ℕ) (z : Fin 4 → ℤ) : Clip.FourForm (Fin N) :=
  (evalAt N (z 0)).smulRight ((evalAt N (z 1)).smulRight
    ((evalAt N (z 3)).smulRight (evalAt N (z 2))))

/-- Finite, weighted four-linear form; no hypotheses on the weights or frames are
required to define or evaluate it. In particular the index type need not be finite. -/
def form (N : ℕ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ) : Clip.FourForm (Fin N) :=
  ∑ i ∈ s, if genuine (z i) then w i • atom N (z i) else 0

/-- The conventional integer slots carry **a,b,d,c**, respectively. -/
theorem form_apply (N : ℕ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ)
    (a b c d : Fin N → ℝ) :
    form N s w z a b c d = ∑ i ∈ s, if genuine (z i) then w i *
      (evenExt a (z i 0) * evenExt b (z i 1) * evenExt d (z i 2) * evenExt c (z i 3))
      else 0 := by
  simp only [form, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : genuine (z i)
  · simp only [if_pos h, atom, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    dsimp only [evalAt, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  · simp [h]

/-- For a law already supported on genuine frames there is no remaining mask. -/
theorem form_apply_of_genuine (N : ℕ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ)
    (hs : ∀ i ∈ s, genuine (z i)) (a b c d : Fin N → ℝ) :
    form N s w z a b c d = ∑ i ∈ s, w i *
      (evenExt a (z i 0) * evenExt b (z i 1) * evenExt d (z i 2) * evenExt c (z i 3)) := by
  rw [form_apply]
  exact Finset.sum_congr rfl fun i hi => if_pos (hs i hi)

/-- A pointwise zero on the genuine samples suffices, even for signed weights. -/
theorem form_zero_of_genuine {N : ℕ} {s : Finset ι} {w : ι → ℝ} {z : ι → Fin 4 → ℤ}
    {a b c d : Fin N → ℝ} (hzero : ∀ i ∈ s, genuine (z i) →
      evenExt a (z i 0) * evenExt b (z i 1) * evenExt d (z i 2) * evenExt c (z i 3) = 0) :
    form N s w z a b c d = 0 := by
  rw [form_apply]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with hd
  · rw [hzero i hi hd, mul_zero]
  · rfl

/-- On any family of equal-norm integer tuples, a dense clean root word has
identically zero diagonal form. No sign, range, or probability hypotheses. -/
theorem form_denseRoots_zero {N : ℕ → ℕ} {R : ℕ → Finset ℕ} (h : IsDenseRoots N R)
    (k : ℕ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ)
    (hnorm : ∀ i ∈ s, z i 0 ^ 2 + z i 1 ^ 2 = z i 2 ^ 2 + z i 3 ^ 2) :
    form (N k) s w z (f N R k) (f N R k) (f N R k) (f N R k) = 0 :=
  form_zero_of_genuine fun i hi hd => h.signed_zero k (hnorm i hi) hd

/-- In particular the actual four Gaussian-product coordinates need no additional
hypotheses; this is `IsDenseRoots.frame_zero` integrated against the original weights. -/
theorem form_frame_zero {N : ℕ → ℕ} {R : ℕ → Finset ℕ} (h : IsDenseRoots N R) (k : ℕ)
    (s : Finset ι) (w : ι → ℝ) (m n t u : ι → ℤ) :
    form (N k) s w (fun i => ![m i * t i + n i * u i, n i * t i - m i * u i,
        m i * t i - n i * u i, n i * t i + m i * u i])
      (f N R k) (f N R k) (f N R k) (f N R k) = 0 :=
  form_zero_of_genuine fun i _ hd => h.frame_zero k (m i) (n i) (t i) (u i) hd

section Marginals

/-- The genuine two-coordinate mass on *absolute roots*, with the original weights.
Coordinates not in the tested pair are not restricted to `[1,N]`. -/
def pairMass (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ) (p q : Fin 4) (x y : ℕ) : ℝ :=
  ∑ i ∈ s with genuine (z i) ∧ (z i p).natAbs = x ∧ (z i q).natAbs = y, w i

/-- The bound is only needed at the represented positive roots `x.val+1` and `y.val+1`. -/
abbrev PairCap (N : ℕ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ)
    (p q : Fin 4) (K : ℝ) : Prop :=
  ∀ x y : Fin N, pairMass s w z p q (x.val + 1) (y.val + 1) ≤ K / (N : ℝ)^2

/-- Transposing a pair transposes its mass table. -/
theorem pairMass_swap (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ) (p q : Fin 4) (x y : ℕ) :
    pairMass s w z q p y x = pairMass s w z p q x y := by
  unfold pairMass
  congr 1
  exact Finset.filter_congr fun _ _ => and_congr_right' and_comm

variable {N : ℕ} {s : Finset ι} {w : ι → ℝ} {z : ι → Fin 4 → ℤ} {p q : Fin 4} {K : ℝ}

theorem pairCap_swap (h : PairCap N s w z p q K) : PairCap N s w z q p K :=
  fun x y => (pairMass_swap s w z p q _ _).le.trans (h y x)

/-- Distinct physical slots have no genuine diagonal mass. -/
theorem pairMass_diag (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ) (hpq : p ≠ q) (x : ℕ) :
    pairMass s w z p q x x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨_, hg, hp, hq⟩ := Finset.mem_filter.mp hi
  exact (hpq ((genuine_iff_injective _).mp hg (hp.trans hq.symm))).elim

/-- An estimate on the original (unmasked) two-coordinate mass also bounds the
mass used here, provided the sampling weights are nonnegative. -/
theorem pairMass_le_unmasked (hw : ∀ i ∈ s, 0 ≤ w i) (z : ι → Fin 4 → ℤ) (p q : Fin 4)
    (x y : ℕ) : pairMass s w z p q x y ≤
      ∑ i ∈ s with (z i p).natAbs = x ∧ (z i q).natAbs = y, w i := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
  intro i hi
  obtain ⟨hi, _, hxy⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi, hxy⟩

/-- It is enough to cap *unmasked* off-diagonal pair probabilities. In particular
this interface does not ask for a divisor-type estimate on a diagonal fiber. -/
theorem pairCap_of_offDiag (hw : ∀ i ∈ s, 0 ≤ w i) (hpq : p ≠ q) (hK : 0 ≤ K)
    (hcap : ∀ x y : Fin N, x ≠ y →
      (∑ i ∈ s with (z i p).natAbs = x.val + 1 ∧ (z i q).natAbs = y.val + 1, w i) ≤
      K / (N : ℝ)^2) : PairCap N s w z p q K := by
  intro x y
  by_cases hxy : x = y
  · subst y
    rw [pairMass_diag s w z hpq]
    exact div_nonneg hK (sq_nonneg _)
  · exact (pairMass_le_unmasked hw z p q _ _).trans (hcap x y hxy)

/-- A signed coordinate either selects exactly one finite index or contributes zero. -/
theorem evenExt_eq_sum (g : Fin N → ℝ) (u : ℤ) :
    evenExt g u = ∑ x : Fin N, if u.natAbs = x.val + 1 then g x else 0 := by
  by_cases h : 0 < u.natAbs ∧ u.natAbs ≤ N
  · let j : Fin N := ⟨u.natAbs - 1, by omega⟩
    have hj : j.val + 1 = u.natAbs := by dsimp [j]; omega
    have hx (x : Fin N) : u.natAbs = x.val + 1 ↔ j = x := by
      rw [← hj, Nat.add_right_cancel_iff, Fin.ext_iff]
    simp only [hx, Finset.sum_ite_eq, Finset.mem_univ, if_true, evenExt, dif_pos h]
    rfl
  · have hx (x : Fin N) : u.natAbs ≠ x.val + 1 := by have := x.isLt; omega
    rw [evenExt, dif_neg h]
    simp only [hx, if_false, Finset.sum_const_zero]

/-- Exact evaluation of the two-coordinate pushforward against any product test.
No sign or normalization hypotheses on `w` or on the two test words. -/
theorem pair_sum_eq (N : ℕ) (s : Finset ι) (w : ι → ℝ) (z : ι → Fin 4 → ℤ)
    (p q : Fin 4) (g h : Fin N → ℝ) :
    (∑ i ∈ s, if genuine (z i) then w i * (evenExt g (z i p) * evenExt h (z i q)) else 0) =
    ∑ x : Fin N, ∑ y : Fin N, pairMass s w z p q (x.val + 1) (y.val + 1) * (g x * h y) := by
  calc
    _ = ∑ i ∈ s, ∑ x : Fin N, ∑ y : Fin N,
        (if genuine (z i) ∧ (z i p).natAbs = x.val + 1 ∧ (z i q).natAbs = y.val + 1
          then w i else 0) * (g x * h y) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hg : genuine (z i)
      · simp only [if_pos hg, evenExt_eq_sum]
        rw [Fintype.sum_mul_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases hx : (z i p).natAbs = x.val + 1 <;>
          by_cases hy : (z i q).natAbs = y.val + 1 <;> simp [hg, hx, hy]
      · simp [hg]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      simp only [pairMass, Finset.sum_filter, Finset.sum_mul]

private theorem evenExt_abs (g : Fin N → ℝ) (u : ℤ) :
    evenExt (fun x => |g x|) u = |evenExt g u| := by
  unfold evenExt
  split <;> simp

/-- Pointwise domination of the two-coordinate law by `K/N²` gives the product of
uniform `L¹` norms, with no loss. This includes `N=0` and multiplicities in the law. -/
theorem pair_l1_le (hcap : PairCap N s w z p q K) (a b : Fin N → ℝ) :
    (∑ i ∈ s, if genuine (z i) then w i * (|evenExt a (z i p)| * |evenExt b (z i q)|) else 0) ≤
    K * Clip.l1 Finset.univ (uniformWeight N) a * Clip.l1 Finset.univ (uniformWeight N) b := by
  calc
    _ = ∑ x : Fin N, ∑ y : Fin N,
        pairMass s w z p q (x.val + 1) (y.val + 1) * (|a x| * |b y|) := by
      simpa only [evenExt_abs] using pair_sum_eq N s w z p q (fun x => |a x|) (fun y => |b y|)
    _ ≤ ∑ x : Fin N, ∑ y : Fin N, (K / (N : ℝ)^2) * (|a x| * |b y|) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (hcap x y) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by
      simp only [Clip.l1, uniformWeight, ← Finset.mul_sum, ← Finset.sum_mul, div_eq_mul_inv,
        ← inv_pow, one_mul]
      ring

private theorem abs_evenExt_le_one {g : Fin N → ℝ} (hg : ∀ x, |g x| ≤ 1) (u : ℤ) :
    |evenExt g u| ≤ 1 := by
  unfold evenExt
  split
  · exact hg _
  · simp

private theorem abs_product_le (x y u v : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |x * y * (u * v)| ≤ |x| * |y| := by
  simp only [abs_mul]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_one₀ hu (abs_nonneg _) hv)

/-- Absolute comparison with a positive majorant `v` of the sampling weights. -/
private theorem abs_form_le_of_majorant {v : ι → ℝ} (hw : ∀ i ∈ s, |w i| ≤ v i)
    (hcap : PairCap N s v z p q K) (a b c d g h : Fin N → ℝ)
    (htest : ∀ i ∈ s, genuine (z i) →
      |evenExt a (z i 0) * evenExt b (z i 1) * evenExt d (z i 2) * evenExt c (z i 3)| ≤
      |evenExt g (z i p)| * |evenExt h (z i q)|) :
    |form N s w z a b c d| ≤
      K * Clip.l1 Finset.univ (uniformWeight N) g * Clip.l1 Finset.univ (uniformWeight N) h := by
  rw [form_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (pair_l1_le hcap g h))
  intro i hi
  by_cases hd : genuine (z i)
  · simp only [if_pos hd, abs_mul (w i)]
    exact mul_le_mul (hw i hi) (htest i hi hd) (abs_nonneg _) ((abs_nonneg _).trans (hw i hi))
  · simp [hd]

/-- The full four-word test with bounded words in physical slots `(2,3)`.
Weights may even be signed if the pair cap is for a majorant of their absolute values. -/
theorem abs_form_le_odd {v : ι → ℝ} (hw : ∀ i ∈ s, |w i| ≤ v i) (hcap : PairCap N s v z 0 3 K)
    (a b c d : Fin N → ℝ) (hb : ∀ x, |b x| ≤ 1) (hd : ∀ x, |d x| ≤ 1) :
    |form N s w z a b c d| ≤
      K * Clip.l1 Finset.univ (uniformWeight N) a * Clip.l1 Finset.univ (uniformWeight N) c := by
  apply abs_form_le_of_majorant hw hcap
  intro i _ _
  simpa only [mul_comm, mul_left_comm, mul_assoc] using abs_product_le
    (evenExt a (z i 0)) (evenExt c (z i 3)) (evenExt b (z i 1)) (evenExt d (z i 2))
    (abs_evenExt_le_one hb _) (abs_evenExt_le_one hd _)

/-- The full four-word test with bounded words in physical slots `(1,4)`. -/
theorem abs_form_le_even {v : ι → ℝ} (hw : ∀ i ∈ s, |w i| ≤ v i) (hcap : PairCap N s v z 1 2 K)
    (a b c d : Fin N → ℝ) (ha : ∀ x, |a x| ≤ 1) (hc : ∀ x, |c x| ≤ 1) :
    |form N s w z a b c d| ≤
      K * Clip.l1 Finset.univ (uniformWeight N) b * Clip.l1 Finset.univ (uniformWeight N) d := by
  apply abs_form_le_of_majorant hw hcap
  intro i _ _
  simpa only [mul_comm, mul_left_comm, mul_assoc] using abs_product_le
    (evenExt b (z i 1)) (evenExt d (z i 2)) (evenExt a (z i 0)) (evenExt c (z i 3))
    (abs_evenExt_le_one ha _) (abs_evenExt_le_one hc _)

/-- Exactly the `Clip.PairBound.marginal` field for the first (odd) replacement.
The free slots are conventional `P₁,P₄`; the fixed word is only assumed 1-bounded. -/
theorem oddPair_marginal (hw : ∀ i ∈ s, 0 ≤ w i) (hcap : PairCap N s w z 0 3 K)
    {b : Fin N → ℝ} (hb : ∀ x, |b x| ≤ 1) (a c : Fin N → ℝ) :
    |Clip.oddPair (form N s w z) b a c| ≤
      K * Clip.l1 Finset.univ (uniformWeight N) a * Clip.l1 Finset.univ (uniformWeight N) c :=
  abs_form_le_odd (fun i hi => (abs_of_nonneg (hw i hi)).le) hcap a b c b hb hb

/-- Exactly the `Clip.PairBound.marginal` field for the second (even) replacement.
A cap supplied for physical `(3,2)` can be used via `pairCap_swap`. -/
theorem evenPair_marginal (hw : ∀ i ∈ s, 0 ≤ w i) (hcap : PairCap N s w z 1 2 K)
    {a : Fin N → ℝ} (ha : ∀ x, |a x| ≤ 1) (b d : Fin N → ℝ) :
    |Clip.evenPair (form N s w z) a b d| ≤
      K * Clip.l1 Finset.univ (uniformWeight N) b * Clip.l1 Finset.univ (uniformWeight N) d :=
  abs_form_le_even (fun i hi => (abs_of_nonneg (hw i hi)).le) hcap a b a d ha ha

end Marginals

end

end Erdos773.FrameForm
