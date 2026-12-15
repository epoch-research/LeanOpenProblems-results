import Submission.Rising

/-!
# Elimination on a product of two finite fibres

For the equations `rise h y 1 = rise d (x+i) 1`, set `x = 1/t^h` and `y = v/t^d`.
In the new coordinates the roots in the fibre over `t = 0` are the `h`-th roots of unity.
We use the tensor product of two rising-factorial bases. Multiplication by each scaled
y-coordinate in this basis has just two nonzero entries per row.
-/

namespace Erdos478
noncomputable section
open Finset Matrix
variable {K α ι : Type*} [Field K]

lemma Act.of_shift [Fintype ι] [DecidableEq ι] {R : K → α → Prop} {e : K → α → ι → K}
    {f : K → α → K} {n : ℕ} (h : ∀ i, ∃ j, ∃ a b : K → K, Deg a n ∧ Deg b n ∧
      ∀ t x, R t x → f t x * e t x i = a t * e t x j - b t * e t x i) : Act R e f n := by
  choose j a b ha hb hs using h
  let M (t : K) := Matrix.of (fun i k =>
    (if k = j i then a i t else 0) - (if k = i then b i t else 0))
  refine ⟨M, ?_, ?_⟩
  · intro i k
    simp only [M, of_apply]
    apply Deg.sub
    · by_cases hk : k = j i
      · simpa only [hk, if_true] using ha i
      · simp only [if_neg hk]; exact (Deg.const _).mono (Nat.zero_le _)
    · by_cases hk : k = i
      · simpa only [hk, if_true] using hb i
      · simp only [if_neg hk]; exact (Deg.const _).mono (Nat.zero_le _)
  · intro t x hx
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, hs i t x hx, mulVec_apply, dotProduct, row_apply,
      M, of_apply, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

variable {h d i j : ℕ}

/-- Scaled ratio equation. -/
def fibre (d h i : ℕ) (t v : K) : Prop :=
  rise h v (t^d) = rise d (1 + (i:K) * t^h) (t^h)

/-- Take two independent points over the same base parameter. -/
def fibres (d h i j : ℕ) (t : K) (x : K × K) : Prop :=
  fibre d h i t x.1 ∧ fibre d h j t x.2

/-- Tensor product of the two vectors of initial factorials. -/
def vec (d h : ℕ) (t : K) (x : K × K) (r : Fin h × Fin h) : K :=
  rise r.1 x.1 (t^d) * rise r.2 x.2 (t^d)

lemma vec_ne_zero (hh : 0 < h) (d : ℕ) (t : K) (x : K × K) : vec d h t x ≠ 0 := by
  intro h0
  have := congrFun h0 (⟨0, hh⟩, ⟨0, hh⟩)
  simp [vec] at this

lemma fibre_shift (hh : 0 < h) (hd : h ≤ d) (i : ℕ) (r : Fin h) :
    ∃ j : Fin h, ∃ a b : K → K, Deg a (d*d) ∧ Deg b (d*d) ∧
    ∀ t v, fibre d h i t v →
      v * rise r v (t^d) = a t * rise j v (t^d) - b t * rise r v (t^d) := by
  let b := fun t : K => (r.val + 1 : K) * t^d
  have hb : Deg b (d*d) := by
    have he : Deg b d := by simpa [b] using (Deg.const (r.val + 1 : K)).mul (Deg.power K d)
    exact he.mono (Nat.le_mul_of_pos_left d (hh.trans_le hd))
  by_cases hr : r.val + 1 < h
  · refine ⟨⟨r.val+1, hr⟩, fun _ => 1, b, (Deg.const _).mono (Nat.zero_le _), hb, ?_⟩
    intro t v _
    simp only [rise_succ, b]
    ring
  · refine ⟨⟨0, hh⟩, fun t => rise d (1 + (i:K)*t^h) (t^h), b,
        (deg_rise d h _).mono (Nat.mul_le_mul_left _ hd), hb, ?_⟩
    intro t v hv
    have h' : h = r.val + 1 := by omega
    unfold fibre at hv
    have hA := congrArg (fun n => rise n v (t^d)) h'
    simp only [← hv, hA, rise_succ]
    simp only [rise_zero, b]
    ring

lemma act_left (hh : 0 < h) (hd : h ≤ d) (i j : ℕ) :
    Act (fibres (K := K) d h i j) (vec d h) (fun _ x => x.1) (d*d) := by
  apply Act.of_shift
  rintro ⟨r,s⟩
  obtain ⟨l,a,b,ha,hb,hs⟩ := fibre_shift (K := K) hh hd i r
  refine ⟨(l,s),a,b,ha,hb,?_⟩
  intro t x hx
  simp only [vec]
  linear_combination rise s.val x.2 (t^d) * hs t x.1 hx.1

lemma act_right (hh : 0 < h) (hd : h ≤ d) (i j : ℕ) :
    Act (fibres (K := K) d h i j) (vec d h) (fun _ x => x.2) (d*d) := by
  apply Act.of_shift
  rintro ⟨r,s⟩
  obtain ⟨l,a,b,ha,hb,hs⟩ := fibre_shift (K := K) hh hd j s
  refine ⟨(r,l),a,b,ha,hb,?_⟩
  intro t x hx
  simp only [vec]
  linear_combination rise r.val x.1 (t^d) * hs t x.2 hx.2

/-- Parametrize the special fibre using powers of a primitive root `ζ`. -/
def branch (ζ : K) (r : Fin h × Fin h) : K × K := (ζ^r.1.val, ζ^r.2.val)

lemma branch_pow {ζ : K} (hz : IsPrimitiveRoot ζ h) (r : Fin h) : (ζ^r.val)^h = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

lemma vec_det {ζ : K} (hz : IsPrimitiveRoot ζ h) (hd : 0 < d) :
    (Matrix.of fun r s : Fin h × Fin h => vec d h 0 (branch ζ s) r).det ≠ 0 := by
  let v : Fin h → K := fun r => ζ^r.val
  have hinj : Function.Injective v := fun r s e => Fin.ext (hz.pow_inj r.isLt s.isLt e)
  have hm : (Matrix.of fun r s : Fin h × Fin h => vec d h 0 (branch ζ s) r) =
      Matrix.kronecker (vandermonde v)ᵀ (vandermonde v)ᵀ := by
    ext ⟨r,s⟩ ⟨a,b⟩
    simp [vec, branch, zero_pow hd.ne', vandermonde_apply, v]
  rw [hm, Matrix.kronecker, det_kronecker, det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hinj))
    (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hinj))

/-- Eliminate `v,w` as long as the expression is nonzero on all branches above zero. -/
lemma fibres_elim {ζ : K} (hz : IsPrimitiveRoot ζ h) (hh : 0 < h) (hd : h ≤ d)
    {f : K → K × K → K} {n : ℕ} (hf : Act (fibres d h i j) (vec d h) f n)
    (hn : ∀ r : Fin h × Fin h, f 0 (branch ζ r) ≠ 0) :
    ∃ S : Finset K, #S ≤ h*h*n ∧ ∀ t x, fibres d h i j t x → f t x = 0 → t ∈ S := by
  have hr : ∀ r : Fin h × Fin h, fibres d h i j (0:K) (branch ζ r) := by
    intro r
    simp [fibres, fibre, branch, zero_pow hh.ne', zero_pow (hh.trans_le hd).ne', branch_pow hz]
  obtain ⟨S, hS, he⟩ := hf.zero_set (branch ζ) hr (vec_det hz (hh.trans_le hd)) hn
  exact ⟨S, by simpa using hS, fun t x hx => he t x hx (vec_ne_zero hh _ _ _)⟩

end
end Erdos478
