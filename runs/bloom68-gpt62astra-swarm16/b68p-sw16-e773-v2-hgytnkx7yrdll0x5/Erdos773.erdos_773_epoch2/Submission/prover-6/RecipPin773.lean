import Mathlib

/-!
# A two-evaluation reciprocal-phase pin

The denominator in the extrapolation step depends only on the *differences* of the
17 nodes. No distinctness of the eight offsets or lower bound on the nodes is needed.
`B` bounds the offsets themselves (take `3*b` if `b` bounds the cube directions).
-/

namespace Erdos773.RecipPin

open Finset Polynomial

/-- Distance at most `e` from an integer, with an explicit integer witness. -/
def NearInt (z e : ℝ) : Prop := ∃ k : ℤ, |z - k| ≤ e

namespace NearInt

variable {u v e t : ℝ}

theorem nonneg (h : NearInt u e) : 0 ≤ e := by
  obtain ⟨k, hk⟩ := h
  exact (abs_nonneg _).trans hk

theorem mono (h : NearInt u e) (het : e ≤ t) : NearInt u t := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.trans het⟩

theorem intMul (h : NearInt u e) (a : ℤ) : NearInt ((a:ℝ)*u) (|(a:ℝ)| * e) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨a*k, ?_⟩
  rw [Int.cast_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

theorem natMul (h : NearInt u e) (n : ℕ) : NearInt ((n:ℝ)*u) ((n:ℝ)*e) := by
  simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using h.intMul n

theorem add (h : NearInt u e) (g : NearInt v t) : NearInt (u+v) (e+t) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := g
  refine ⟨k+l, ?_⟩
  rw [Int.cast_add, show u+v-((k:ℝ)+l) = (u-k)+(v-l) by ring]
  exact (abs_add_le ..).trans (add_le_add hk hl)

theorem neg (h : NearInt u e) : NearInt (-u) e := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by simpa only [Int.cast_neg, neg_sub_neg, abs_sub_comm (k:ℝ) u] using hk⟩

theorem sub (h : NearInt u e) (g : NearInt v t) : NearInt (u-v) (e+t) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

/-- Shift by an arbitrary integer, with no increase in error. -/
theorem add_int (h : NearInt u e) (a : ℤ) : NearInt (u + (a:ℝ)) e := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k+a, by simpa only [Int.cast_add, add_sub_add_right_eq_sub] using hk⟩

end NearInt

/-- Sum of `n` near-integers with a uniform error. -/
theorem nearInt_finSum {n : ℕ} {y : Fin n → ℝ} {e : ℝ} (h : ∀ i, NearInt (y i) e) :
    NearInt (∑ i, y i) (n*e) := by
  choose k hk using h
  refine ⟨∑ i, k i, ?_⟩
  rw [Int.cast_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa using (sum_le_sum (s := univ) (fun i _ => hk i)))

/-! ## The ordered-pair denominator and exact integer extrapolation weights -/

/-- Numerator of the `i`-th Lagrange basis function at `z`. At `z = x i` it
is its signed denominator. -/
def nodeProd (x : Fin 17 → ℕ) (z : ℕ) (i : Fin 17) : ℤ :=
  ∏ j ∈ univ.erase i, ((z:ℤ) - x j)

/-- The same positive clearing denominator is used at both evaluation points. -/
def commonDen (x : Fin 17 → ℕ) : ℕ :=
  ∏ i, ∏ j ∈ univ.erase i, Nat.dist (x i) (x j)

private theorem natAbs_sub_nat (a b : ℕ) : ((a:ℤ)-b).natAbs = Nat.dist a b := by
  unfold Nat.dist
  omega

theorem natAbs_nodeProd (x : Fin 17 → ℕ) (z : ℕ) (i : Fin 17) :
    (nodeProd x z i).natAbs = ∏ j ∈ univ.erase i, Nat.dist z (x j) := by
  calc
    _ = ∏ j ∈ univ.erase i, ((z:ℤ)-x j).natAbs :=
      map_prod Int.natAbsHom _ _
    _ = _ := prod_congr rfl (fun j _ => natAbs_sub_nat ..)

theorem commonDen_pos {x : Fin 17 → ℕ} (hx : Function.Injective x) : 0 < commonDen x :=
  prod_pos fun _ _ => prod_pos fun _ hj =>
    Nat.dist_pos_of_ne (fun h => (mem_erase.mp hj).1 (hx h).symm)

theorem commonDen_le {x : Fin 17 → ℕ} {D : ℕ} (hd : ∀ i j, Nat.dist (x i) (x j) ≤ D) :
    commonDen x ≤ (D+1)^272 := by
  have hrow (i : Fin 17) : (∏ j ∈ univ.erase i, Nat.dist (x i) (x j)) ≤ (D+1)^16 := by
    simpa [card_erase_of_mem] using
      (prod_le_pow_card (univ.erase i) _ (D+1) (fun j _ => (hd i j).trans (Nat.le_succ _)))
  simpa [commonDen, ← pow_mul] using (prod_le_pow_card univ _ ((D+1)^16) (fun i _ => hrow i))

private theorem nodeProd_dvd (x : Fin 17 → ℕ) (i : Fin 17) :
    nodeProd x (x i) i ∣ (commonDen x : ℤ) := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast, natAbs_nodeProd]
  exact dvd_prod_of_mem (fun a => ∏ j ∈ univ.erase a, Nat.dist (x a) (x j)) (mem_univ i)

/-- Integer weight for the identity `E F(z) = ∑ i, wᵢ F(xᵢ)`. -/
def weight (x : Fin 17 → ℕ) (z : ℕ) (i : Fin 17) : ℤ :=
  ((commonDen x : ℤ) / nodeProd x (x i) i) * nodeProd x z i

theorem weight_bound {x : Fin 17 → ℕ} (hx : Function.Injective x) {M z : ℕ}
    (hm : ∀ i, x i ≤ 2*M) (hz : z ≤ 1) (i : Fin 17) :
    (weight x z i).natAbs ≤ commonDen x * (2*M+2)^16 := by
  have hd := congrArg Int.natAbs (Int.ediv_mul_cancel (nodeProd_dvd x i))
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hd
  rw [weight, Int.natAbs_mul]
  apply Nat.mul_le_mul (Nat.le_of_dvd (commonDen_pos hx) ⟨_, hd.symm⟩)
  rw [natAbs_nodeProd]
  simpa [card_erase_of_mem] using (prod_le_pow_card (univ.erase i) _ (2*M+2) (fun j _ =>
    show Nat.dist z (x j) ≤ 2*M+2 by have := hm j; unfold Nat.dist; omega))

private theorem weight_eq_basis {x : Fin 17 → ℕ} (hx : Function.Injective x) (z : ℕ) (i : Fin 17) :
    (weight x z i : ℝ) = (commonDen x : ℝ) *
      (Lagrange.basis univ (fun j => (x j:ℝ)) i).eval (z:ℝ) := by
  let d := nodeProd x (x i) i
  have hd : d ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hx (Int.natCast_inj.mp h)).symm)
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have hcancel : ((((commonDen x:ℤ) / d : ℤ):ℝ) * (d:ℝ)) = (commonDen x : ℝ) := by
    exact_mod_cast Int.ediv_mul_cancel (nodeProd_dvd x i)
  have hb : (Lagrange.basis univ (fun j => (x j:ℝ)) i).eval (z:ℝ) = (nodeProd x z i:ℝ)/(d:ℝ) := by
    simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
      d, nodeProd, Int.cast_prod, Int.cast_sub, Int.cast_natCast, div_eq_inv_mul,
      prod_mul_distrib, prod_inv_distrib]
  rw [hb, ← hcancel]
  change (((((commonDen x:ℤ) / d) * nodeProd x z i : ℤ):ℝ)) = _
  rw [Int.cast_mul, mul_assoc, mul_div_cancel₀ _ hd']

/-- Exact extrapolation identity at any natural argument (including a node). -/
theorem eval_weight_sum {x : Fin 17 → ℕ} (hx : Function.Injective x) {f : ℝ[X]}
    (hf : f.natDegree ≤ 16) (z : ℕ) :
    (commonDen x:ℝ)*f.eval (z:ℝ) = ∑ i, (weight x z i:ℝ)*f.eval (x i:ℝ) := by
  have hinj : Function.Injective (fun i => (x i:ℝ)) := Nat.cast_injective.comp hx
  have hdeg : f.degree < (univ : Finset (Fin 17)).card := by
    exact ((natDegree_le_iff_degree_le).mp hf).trans_lt (by norm_num)
  have he := congrArg (eval (z:ℝ)) (Lagrange.eq_interpolate hinj.injOn hdeg)
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C] at he
  rw [he, mul_sum]
  exact sum_congr rfl (fun i _ => by rw [weight_eq_basis hx]; ring)

/-- Robust extrapolation at either 0 or 1, with an explicit error bound. -/
theorem nearInt_eval_of_17 {x : Fin 17 → ℕ} {M : ℕ} {f : ℝ[X]} {e : ℝ}
    (hx : Function.Injective x) (hm : ∀ i, x i ≤ 2*M) (hf : f.natDegree ≤ 16)
    (h : ∀ i, NearInt (f.eval (x i:ℝ)) e) {z : ℕ} (hz : z ≤ 1) :
    NearInt ((commonDen x:ℝ)*f.eval (z:ℝ)) (17*(commonDen x:ℝ)*(2*(M:ℝ)+2)^16*e) := by
  rw [eval_weight_sum hx hf]
  have hw (i : Fin 17) : |(weight x z i:ℝ)| ≤ (commonDen x:ℝ)*(2*(M:ℝ)+2)^16 := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (weight_bound hx hm hz i)
  have hs := nearInt_finSum (fun i => ((h i).intMul (weight x z i)).mono
    (mul_le_mul_of_nonneg_right (hw i) (h i).nonneg))
  convert hs using 1
  push_cast
  ring

/-- The two specializations have *the same* `commonDen`; this bound involves only
`D, M, e` and applies without any separation of the nodes from the targets. -/
theorem nearInt_zero_one_of_17 {x : Fin 17 → ℕ} {M D : ℕ} {f : ℝ[X]} {e : ℝ}
    (hx : Function.Injective x) (hm : ∀ i, x i ≤ 2*M) (hd : ∀ i j, Nat.dist (x i) (x j) ≤ D)
    (hf : f.natDegree ≤ 16) (h : ∀ i, NearInt (f.eval (x i:ℝ)) e) :
    let T := ((17*(D+1)^272*(2*M+2)^16 : ℕ):ℝ)*e
    NearInt ((commonDen x:ℝ)*f.eval 0) T ∧ NearInt ((commonDen x:ℝ)*f.eval 1) T := by
  have go (z : ℕ) (hz : z ≤ 1) : NearInt ((commonDen x:ℝ)*f.eval (z:ℝ))
      (((17*(D+1)^272*(2*M+2)^16 : ℕ):ℝ)*e) := by
    apply (nearInt_eval_of_17 hx hm hf h hz).mono
    apply mul_le_mul_of_nonneg_right _ (h 0).nonneg
    have hh := Nat.mul_le_mul_right ((2*M+2)^16) (Nat.mul_le_mul_left 17 (commonDen_le hd))
    exact_mod_cast hh
  exact ⟨by simpa only [Nat.cast_zero] using go 0 (by decide),
    by simpa only [Nat.cast_one] using go 1 (by decide)⟩

/-! ## Eight-offset polynomials and their integral values -/

noncomputable def P (s : Fin 8 → ℕ) : ℝ[X] :=
  ∏ i, (X + C (s i:ℝ))^2

noncomputable def Q (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) : ℝ[X] :=
  ∑ i, C (σ i:ℝ) * ∏ j ∈ univ.erase i, (X + C (s j:ℝ))^2

noncomputable def pinPoly (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) (c v : ℝ) : ℝ[X] :=
  P s * C v - Q s σ * C c

def pVal (s : Fin 8 → ℕ) (n : ℕ) : ℕ := ∏ i, (n+s i)^2

def omitVal (s : Fin 8 → ℕ) (n : ℕ) (i : Fin 8) : ℕ :=
  ∏ j ∈ univ.erase i, (n+s j)^2

def qVal (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) (n : ℕ) : ℤ :=
  ∑ i, σ i * (omitVal s n i:ℤ)

theorem eval_P (s : Fin 8 → ℕ) (n : ℕ) : (P s).eval (n:ℝ) = (pVal s n:ℝ) := by
  simp only [P, pVal, eval_prod, eval_pow, eval_add, eval_X, eval_C,
    Nat.cast_prod, Nat.cast_pow, Nat.cast_add]

theorem eval_Q (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) (n : ℕ) : (Q s σ).eval (n:ℝ) = (qVal s σ n:ℝ) := by
  simp only [Q, qVal, eval_finsetSum, eval_mul, eval_prod, eval_pow, eval_add, eval_X, eval_C,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  simp only [omitVal, Nat.cast_prod, Nat.cast_pow, Nat.cast_add]

theorem eval_pinPoly (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) (c v : ℝ) (n : ℕ) :
    (pinPoly s σ c v).eval (n:ℝ) = (pVal s n:ℝ)*v - (qVal s σ n:ℝ)*c := by
  simp only [pinPoly, eval_sub, eval_mul, eval_C, eval_P, eval_Q]

theorem natDegree_P_le (s : Fin 8 → ℕ) : (P s).natDegree ≤ 16 := by
  apply (natDegree_prod_le ..).trans
  simp only [natDegree_pow, natDegree_X_add_C]
  norm_num

theorem natDegree_Q_le (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) : (Q s σ).natDegree ≤ 14 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le ..).trans <| (natDegree_prod_le ..).trans ?_
  simp only [natDegree_pow, natDegree_X_add_C]
  norm_num [card_erase_of_mem]

theorem natDegree_pinPoly_le (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) (c v : ℝ) :
    (pinPoly s σ c v).natDegree ≤ 16 :=
  (natDegree_sub_le ..).trans <| max_le ((natDegree_mul_C_le ..).trans (natDegree_P_le s))
    ((natDegree_mul_C_le ..).trans ((natDegree_Q_le s σ).trans (by decide)))

theorem omitVal_mul_sq (s : Fin 8 → ℕ) (n : ℕ) (i : Fin 8) :
    omitVal s n i * (n+s i)^2 = pVal s n :=
  prod_erase_mul _ _ (mem_univ i)

theorem omitVal_le {s : Fin 8 → ℕ} {B : ℕ} (hb : ∀ i, s i ≤ B) (n : ℕ) (i : Fin 8) :
    omitVal s n i ≤ (n+B)^14 := by
  simpa [omitVal, card_erase_of_mem, ← pow_mul] using
    (prod_le_pow_card (univ.erase i) _ ((n+B)^2) (fun j _ =>
      Nat.pow_le_pow_left (Nat.add_le_add_left (hb j) n) 2))

theorem pVal_zero {s : Fin 8 → ℕ} (h0 : s 0 = 0) : pVal s 0 = 0 :=
  prod_eq_zero (mem_univ 0) (by simp [h0])

theorem pVal_one_pos (s : Fin 8 → ℕ) : 0 < pVal s 1 :=
  prod_pos fun i _ => pow_pos (Nat.add_pos_left (by decide) (s i)) _

theorem pVal_one_le {s : Fin 8 → ℕ} {B : ℕ} (hb : ∀ i, s i ≤ B) : pVal s 1 ≤ (B+1)^16 := by
  simpa [pVal, ← pow_mul] using (prod_le_pow_card univ _ ((B+1)^2) (fun i _ =>
    Nat.pow_le_pow_left (show 1+s i ≤ B+1 by have := hb i; omega) 2))

/-- At zero, only the summand of the empty vertex survives, even with repeated
nonempty offsets. The sign is `σ 0` (equal to `-1` for the usual third difference). -/
theorem qVal_zero {s : Fin 8 → ℕ} (σ : Fin 8 → ℤ) (h0 : s 0 = 0) :
    qVal s σ 0 = σ 0 * (omitVal s 0 0:ℤ) := by
  apply sum_eq_single_of_mem 0 (mem_univ _)
  intro i _ hi
  have h : omitVal s 0 i = 0 := prod_eq_zero (mem_erase.mpr ⟨hi.symm, mem_univ 0⟩) (by simp [h0])
  simp [h]

theorem eval_Q_zero_of_neg {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} (h0 : s 0 = 0) (hσ : σ 0 = -1) :
    (Q s σ).eval 0 = -(∏ j ∈ univ.erase (0 : Fin 8), (s j:ℝ)^2) := by
  simpa [qVal_zero σ h0, hσ, omitVal] using eval_Q s σ 0

theorem qVal_zero_natAbs {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} (h0 : s 0 = 0) (hσ : |σ 0| = 1) :
    (qVal s σ 0).natAbs = omitVal s 0 0 := by
  have h : (σ 0).natAbs = 1 := by exact_mod_cast (Int.natCast_natAbs (σ 0)).trans hσ
  simp only [qVal_zero σ h0, Int.natAbs_mul, h, Int.natAbs_natCast, one_mul]

theorem qVal_zero_pos {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} (h0 : s 0 = 0)
    (hs : ∀ i, i ≠ 0 → 0 < s i) (hσ : |σ 0| = 1) : 0 < (qVal s σ 0).natAbs := by
  rw [qVal_zero_natAbs h0 hσ]
  exact prod_pos fun i hi => pow_pos (by simpa only [zero_add] using hs i (mem_erase.mp hi).1) _

theorem qVal_zero_le {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {B : ℕ} (h0 : s 0 = 0)
    (hb : ∀ i, s i ≤ B) (hσ : |σ 0| = 1) : (qVal s σ 0).natAbs ≤ B^14 := by
  simpa only [qVal_zero_natAbs h0 hσ, zero_add] using omitVal_le hb 0 0

private theorem sign_omit_bound {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {B : ℕ}
    (hb : ∀ i, s i ≤ B) (hσ : ∀ i, |σ i| = 1) (n : ℕ) (i : Fin 8) :
    |σ i * (omitVal s n i:ℤ)| ≤ ((n+B)^14:ℕ) := by
  rw [abs_mul, hσ, one_mul, Nat.abs_cast]
  exact_mod_cast omitVal_le hb n i

theorem qVal_abs_le {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {B : ℕ} (hb : ∀ i, s i ≤ B)
    (hσ : ∀ i, |σ i| = 1) (n : ℕ) : (qVal s σ n).natAbs ≤ 8*(n+B)^14 := by
  have h := (abs_sum_le_sum_abs (fun i => σ i * (omitVal s n i:ℤ)) univ).trans
    (sum_le_sum (fun i _ => sign_omit_bound hb hσ n i))
  change (qVal s σ n).natAbs ≤ _
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  simpa only [qVal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    using h

/-! ## From the vertex relations to the near-integer polynomial -/

/-- The exact circle congruence used below can equivalently be given by an integer shift. -/
theorem nearInt_zero_iff (a b : ℝ) : NearInt (a-b) 0 ↔ ∃ k : ℤ, a = b + k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by have he := abs_eq_zero.mp (le_antisymm hk (abs_nonneg _)); linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩

/-- Clear the eight vertex relations without division. The cube value is only
specified modulo one. `u i` is the phase at the vertex `n+s i`. -/
theorem nearInt_pinPoly_eval {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {B n : ℕ} {c v ε : ℝ}
    {u : Fin 8 → ℝ} (hb : ∀ i, s i ≤ B) (hσ : ∀ i, |σ i| = 1)
    (hv : ∀ i, NearInt (((n+s i:ℕ):ℝ)^2*u i - c) ε)
    (hc : NearInt ((∑ i, (σ i:ℝ)*u i) - v) 0) :
    NearInt ((pinPoly s σ c v).eval (n:ℝ)) (((8*(n+B)^14:ℕ):ℝ)*ε) := by
  let w := fun i => σ i * (omitVal s n i:ℤ)
  have hh (i : Fin 8) : NearInt ((w i:ℝ)*(((n+s i:ℕ):ℝ)^2*u i - c)) ((((n+B)^14:ℕ):ℝ)*ε) := by
    apply ((hv i).intMul (w i)).mono
    apply mul_le_mul_of_nonneg_right _ (hv i).nonneg
    exact_mod_cast sign_omit_bound hb hσ n i
  have he : (∑ i, (w i:ℝ)*(((n+s i:ℕ):ℝ)^2*u i - c)) =
      (pVal s n:ℝ)*(∑ i, (σ i:ℝ)*u i) - (qVal s σ n:ℝ)*c := by
    simp only [w, qVal, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sum, sum_mul,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hpr : (omitVal s n i:ℝ)*((n+s i:ℕ):ℝ)^2 = (pVal s n:ℝ) := by
      exact_mod_cast omitVal_mul_sq s n i
    rw [← hpr]
    ring
  have ht := (nearInt_finSum hh).sub (hc.natMul (pVal s n))
  rw [he] at ht
  convert ht using 1
  · rw [eval_pinPoly]; ring
  · push_cast; ring

/-! ## Simultaneous pin for the two phases -/

/-- Elementary elimination of two evaluated relations. No division of a circle
phase, nor any coprimality, is used. -/
theorem pin_of_eval_pair {E p : ℕ} {q r : ℤ} {c v t : ℝ}
    (h0 : NearInt ((E:ℝ)*(-((q:ℝ)*c))) t)
    (h1 : NearInt ((E:ℝ)*((p:ℝ)*v-(r:ℝ)*c)) t) :
    NearInt (((E*q.natAbs*p:ℕ):ℝ)*c) ((p:ℝ)*t) ∧
    NearInt (((E*q.natAbs*p:ℕ):ℝ)*v) (((q.natAbs+r.natAbs:ℕ):ℝ)*t) := by
  have hc : NearInt ((q.natAbs:ℝ)*((E:ℝ)*c)) t := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    rcases le_total 0 (q:ℝ) with h | h
    · rw [abs_of_nonneg h]
      convert h0.neg using 1; ring
    · rw [abs_of_nonpos h]
      convert h0 using 1; ring
  constructor
  · convert hc.natMul p using 1
    rw [Nat.cast_mul, Nat.cast_mul]; ring
  · convert (h1.natMul q.natAbs).add (hc.intMul r) using 1
    · rw [Nat.cast_mul, Nat.cast_mul]; ring
    · rw [Nat.cast_add, Nat.cast_natAbs r, Int.cast_abs]; ring

/-- `d₀ = E |Q(0)| P(1)`, a natural number independent of `C,v,ε,U`. -/
def pinDen (x : Fin 17 → ℕ) (s : Fin 8 → ℕ) (σ : Fin 8 → ℤ) : ℕ :=
  commonDen x * (qVal s σ 0).natAbs * pVal s 1

def pinDenBound (D B : ℕ) : ℕ := (D+1)^272 * B^14 * (B+1)^16

theorem pinDen_bounds {x : Fin 17 → ℕ} {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {D B : ℕ}
    (hx : Function.Injective x) (hd : ∀ i j, Nat.dist (x i) (x j) ≤ D)
    (h0 : s 0 = 0) (hs : ∀ i, i ≠ 0 → 0 < s i) (hb : ∀ i, s i ≤ B) (hσ : |σ 0| = 1) :
    1 ≤ pinDen x s σ ∧ pinDen x s σ ≤ pinDenBound D B :=
  ⟨Nat.mul_pos (Nat.mul_pos (commonDen_pos hx) (qVal_zero_pos h0 hs hσ)) (pVal_one_pos s),
   Nat.mul_le_mul (Nat.mul_le_mul (commonDen_le hd) (qVal_zero_le h0 hb hσ)) (pVal_one_le hb)⟩

/-- Uniform bound for either of the loss factors in `pin_of_eval_pair`. -/
def pinAmp (B : ℕ) : ℕ := (B+1)^16 + B^14 + 8*(B+1)^14

/-- The cost of the interpolation and of clearing the vertex relations, with
the dependence `(M+1)^30` removed. -/
def extrapLoss (D B : ℕ) : ℕ := 136*(D+1)^272*2^16*(B+2)^14

def pinLoss (D B : ℕ) : ℕ := pinAmp B * extrapLoss D B

private theorem extrapLoss_bound (D B M : ℕ) :
    (17*(D+1)^272*(2*M+2)^16)*(8*(2*M+B)^14) ≤ extrapLoss D B*(M+1)^30 := by
  have shuffle (a b d k m t p : ℕ) :
      (a*d*(k*m))*(b*(t*p)) = (a*b*d*k*t)*(m*p) := by ac_rfl
  have h : 2*M+B ≤ (B+2)*(M+1) := by nlinarith [Nat.zero_le (B*M)]
  calc
    _ ≤ (17*(D+1)^272*(2*M+2)^16)*(8*((B+2)*(M+1))^14) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
    _ = _ := by
      rw [show 2*M+2 = 2*(M+1) by ring, mul_pow 2 (M+1) 16, mul_pow (B+2) (M+1) 14, extrapLoss,
        show (136:ℕ) = 17*8 by decide, show (M+1)^30 = (M+1)^16*(M+1)^14 from pow_add (M+1) 16 14]
      exact shuffle 17 8 _ _ _ _ _

/-- **Reciprocal-phase interpolation pin.** Seventeen distinct bases of diameter
at most `D` suffice. The eight offsets need not be distinct. `hvertex` is the
quadratic near-integer condition and `hcube` is *exact congruence modulo one*,
not equality in `ℝ` (see `nearInt_zero_iff`). Both conclusions use the very same
positive `pinDen`, bounded independently of `M`. -/
theorem reciprocal_pin {x : Fin 17 → ℕ} {s : Fin 8 → ℕ} {σ : Fin 8 → ℤ} {M D B : ℕ}
    {U : ℕ → ℝ} {c v ε : ℝ} (hx : Function.Injective x) (hm : ∀ t, x t ≤ 2*M)
    (hd : ∀ t u, Nat.dist (x t) (x u) ≤ D)
    (h0 : s 0 = 0) (hs : ∀ i, i ≠ 0 → 0 < s i) (hb : ∀ i, s i ≤ B) (hσ : ∀ i, |σ i| = 1)
    (hvertex : ∀ t i, NearInt (((x t+s i:ℕ):ℝ)^2*U (x t+s i) - c) ε)
    (hcube : ∀ t, NearInt ((∑ i, (σ i:ℝ)*U (x t+s i)) - v) 0) :
    1 ≤ pinDen x s σ ∧ pinDen x s σ ≤ pinDenBound D B ∧
    NearInt ((pinDen x s σ:ℝ)*c) (((pinLoss D B*(M+1)^30:ℕ):ℝ)*ε) ∧
    NearInt ((pinDen x s σ:ℝ)*v) (((pinLoss D B*(M+1)^30:ℕ):ℝ)*ε) := by
  have hε := (hvertex 0 0).nonneg
  have hn (t : Fin 17) : NearInt ((pinPoly s σ c v).eval (x t:ℝ)) (((8*(2*M+B)^14:ℕ):ℝ)*ε) := by
    apply (nearInt_pinPoly_eval hb hσ (hvertex t) (hcube t)).mono
    apply mul_le_mul_of_nonneg_right _ hε
    exact Nat.cast_le.mpr <| Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hm t) B) _)
  obtain ⟨hz, ho⟩ := nearInt_zero_one_of_17 hx hm hd (natDegree_pinPoly_le s σ c v) hn
  let L := extrapLoss D B*(M+1)^30
  have hscale : ((17*(D+1)^272*(2*M+2)^16:ℕ):ℝ)*(((8*(2*M+B)^14:ℕ):ℝ)*ε) ≤ (L:ℝ)*ε := by
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (extrapLoss_bound D B M)) hε
  have hz' := hz.mono hscale
  have ho' := ho.mono hscale
  have he0 : (pinPoly s σ c v).eval 0 = -((qVal s σ 0:ℝ)*c) := by
    simpa only [Nat.cast_zero, pVal_zero h0, zero_mul, zero_sub] using eval_pinPoly s σ c v 0
  have he1 : (pinPoly s σ c v).eval 1 = (pVal s 1:ℝ)*v-(qVal s σ 1:ℝ)*c := by
    simpa only [Nat.cast_one] using eval_pinPoly s σ c v 1
  rw [he0] at hz'
  rw [he1] at ho'
  obtain ⟨hC, hV⟩ := pin_of_eval_pair hz' ho'
  have hbound (a : ℕ) (ha : a ≤ pinAmp B) :
      (a:ℝ)*((L:ℝ)*ε) ≤ ((pinLoss D B*(M+1)^30:ℕ):ℝ)*ε := by
    rw [← mul_assoc, ← Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ hε
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_right L ha).trans_eq (mul_assoc (pinAmp B) (extrapLoss D B) ((M+1)^30)).symm)
  have hp := pVal_one_le hb
  have hq := qVal_zero_le h0 hb (hσ 0)
  have hr : (qVal s σ 1).natAbs ≤ 8*(B+1)^14 := by simpa only [Nat.add_comm 1 B] using qVal_abs_le hb hσ 1
  obtain ⟨hpos, hle⟩ := pinDen_bounds hx hd h0 hs hb (hσ 0)
  exact ⟨hpos, hle, hC.mono (hbound _ (by unfold pinAmp; omega)),
    hV.mono (hbound _ (by unfold pinAmp; omega))⟩

end Erdos773.RecipPin
