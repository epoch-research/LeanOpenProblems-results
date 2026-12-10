import Submission.LowerBasis

namespace Erdos571.Aux
open Function Finset Matrix
open scoped BigOperators Classical
noncomputable section

/-- Excluding half of the parameter space does not destroy a superconstant
mean of pairwise-independent zero-one counts. -/
lemma exists_dense {C E : Type*} [Fintype C] [Fintype E] [Nonempty C]
    (s : Finset C) (x : C → E → ℝ) (p : ℝ)
    (hs : (Fintype.card C : ℝ) ≤ 2 * s.card)
    (hmu : 8 < Fintype.card E * p)
    (h1 : ∀ e, ∑ c, x c e = Fintype.card C * p)
    (h2 : ∀ e f, ∑ c, x c e * x c f = Fintype.card C * (if e = f then p else p^2)) :
    ∃ c ∈ s, Fintype.card E * p / 2 ≤ ∑ e, x c e := by
  classical
  let N := (Fintype.card C : ℝ)
  let u := (Fintype.card E : ℝ) * p
  have hu : 8 < u := hmu
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hc (e f : E) : ∑ c, (x c e - p) * (x c f - p) ≤ if e = f then N*p else 0 := by
    simp_rw [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, h1, h2]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    by_cases he : e = f
    · simp [he, N]; nlinarith [mul_nonneg hN.le (sq_nonneg p)]
    · simp [he]; ring_nf; rfl
  have ht (e : E) : ∑ c, ∑ f, (x c e - p) * (x c f - p) ≤ N*p := calc
    ∑ c, ∑ f, (x c e - p) * (x c f - p) = ∑ f, ∑ c, (x c e - p) * (x c f - p) := sum_comm
    _ ≤ ∑ f, if e = f then N*p else 0 := sum_le_sum fun f _ => hc e f
    _ = N*p := by simp
  have hvar : ∑ c, ((∑ e, x c e) - u)^2 ≤ N*u := calc
    _ = ∑ c, (∑ e, (x c e - p)) * (∑ e, (x c e - p)) := by simp [sum_sub_distrib, u, sq]
    _ = ∑ c, ∑ e, ∑ f, (x c e - p)*(x c f - p) := by simp_rw [sum_mul, mul_sum]
    _ = ∑ e, ∑ c, ∑ f, (x c e - p)*(x c f - p) := sum_comm
    _ ≤ ∑ _e : E, N*p := sum_le_sum fun e _ => ht e
    _ = N*u := by simp [u]; ring
  by_contra! h
  have hv2 : (s.card : ℝ) * (u/2)^2 ≤ N*u := calc
    _ = ∑ _c ∈ s, (u/2)^2 := by simp
    _ ≤ ∑ c ∈ s, ((∑ e, x c e) - u)^2 := by
      refine sum_le_sum fun c hc => ?_
      have H : ∑ e, x c e < u/2 := h c hc
      have hpos : 0 < u/2 := by linarith
      nlinarith [sq_lt_sq' (a := ∑ e, x c e - u) (b := u/2)]
    _ ≤ ∑ c, ((∑ e, x c e) - u)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => sq_nonneg _
    _ ≤ N*u := hvar
  change N ≤ _ at hs
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (u/2)),
    mul_pos hN (mul_pos (by linarith : 0 < u) (by linarith : 0 < u - 8))]

lemma card_ker_mul_card {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Fintype V] [Fintype W] (L : V →ₗ[K] W) (h : Surjective L) :
    #{x : V | L x = 0} * Fintype.card W = Fintype.card V := by
  classical
  have hx := L.ker.card_eq_card_quotient_mul_card
  rw [Nat.card_congr (L.quotKerEquivOfSurjective h).toEquiv] at hx
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, LinearMap.mem_ker] using hx.symm

variable {I X A K : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype A] [Field K]

abbrev Coeff (A I X K : Type*) := (A × Feat I X) → K

def featureSum (c : Coeff A I X K) (a : A) (x : X → K) : K :=
  ∑ m, features x m * c (a,m)

def passes (c : Coeff A I X K) (x : X → K) := ∀ a, featureSum c a x = 0

variable {E : Type*} [Fintype E] [DecidableEq E]

def rowBlock (y : E → X → K) : (Coeff A I X K) →ₗ[K] (A → E → K) where
  toFun c a e := featureSum c a (y e)
  map_add' c d := by ext a e; simp [featureSum, mul_add, sum_add_distrib]
  map_smul' r c := by ext a e; simp [featureSum, ← mul_sum, mul_left_comm]

omit [Fintype A] in
lemma rowBlock_surj (y : E → X → K) (hy : Injective y) (g : E ↪ I) :
    Surjective (rowBlock (A := A) (I := I) y) := by
  classical
  intro w
  choose v hv using fun a => features_surj y hy g (w a)
  exact ⟨fun (a,m) => v a m, funext fun a => hv a⟩

lemma card_joint [Fintype K] [DecidableEq X] [DecidableEq A] (y : E → X → K) (hy : Injective y) (g : E ↪ I) :
    ((#{c : Coeff A I X K | ∀ e, passes c (y e)} : ℕ) : ℝ) =
      Fintype.card (Coeff A I X K) * ((Fintype.card K : ℝ)^Fintype.card A)⁻¹ ^ Fintype.card E := by
  classical
  have hz (c : Coeff A I X K) : rowBlock y c = 0 ↔ ∀ e, passes c (y e) := by
    simp [rowBlock, passes, funext_iff, forall_comm (α := A) (β := E)]
  have hn := card_ker_mul_card (rowBlock (A := A) (I := I) y) (rowBlock_surj y hy g)
  simp only [hz, Fintype.card_fun] at hn
  have hK : (Fintype.card K : ℝ) ≠ 0 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hK))]
  exact_mod_cast (by simpa only [Fintype.card_fun, ← pow_mul, mul_comm (Fintype.card E) (Fintype.card A)] using hn : _)

/-- Many passing point labels while avoiding a prescribed exceptional set. -/
lemma exists_many_passes [Fintype K] [DecidableEq X] [DecidableEq A] (hslots : 2 ≤ Fintype.card I)
    (s : Finset (Coeff A I X K)) (hs : Fintype.card (Coeff A I X K) ≤ 2 * s.card)
    (hmu : 8 < (Fintype.card (X → K) : ℝ) * ((Fintype.card K : ℝ)^Fintype.card A)⁻¹) :
    ∃ c ∈ s, Fintype.card (X → K) * ((Fintype.card K : ℝ)^Fintype.card A)⁻¹ / 2 ≤
      (#{x : X → K | passes c x} : ℝ) := by
  classical
  let p := ((Fintype.card K : ℝ)^Fintype.card A)⁻¹
  let ind (c : Coeff A I X K) (x : X → K) : ℝ := if passes c x then 1 else 0
  obtain ⟨j⟩ : Nonempty (Bool ↪ I) := Function.Embedding.nonempty_of_card_le (by simpa using hslots)
  have h1 (x : X → K) : ∑ c, ind c x = Fintype.card (Coeff A I X K) * p := by
    simp only [ind, sum_boole]
    let g : Unit ↪ I := ⟨fun _ => j true, Function.injective_of_subsingleton _⟩
    have H := card_joint (A := A) (fun _ : Unit => x) (Function.injective_of_subsingleton _) g
    simpa [p] using H
  have h2 (x y : X → K) : ∑ c, ind c x * ind c y = Fintype.card (Coeff A I X K) * (if x = y then p else p^2) := by
    by_cases h : x = y
    · subst y
      rw [if_pos rfl, ← h1 x]
      exact sum_congr rfl fun c _ => by by_cases h' : passes c x <;> simp [ind, h']
    rw [if_neg h]
    let u (b : Bool) : X → K := if b then y else x
    have hu : Injective u := by rintro (_|_) (_|_) he <;> simp_all [u]
    have H := card_joint (A := A) u hu j
    have he (c : Coeff A I X K) : ind c x * ind c y = if ∀ b, passes c (u b) then (1:ℝ) else 0 := by
      by_cases hx : passes c x <;> by_cases hy : passes c y <;> simp [ind, u, Bool.forall_bool, hx, hy]
    simp only [he, sum_boole]; simpa [p] using H
  obtain ⟨c,hc,H⟩ := exists_dense s ind p (by exact_mod_cast hs) hmu h1 (fun x y => by
    by_cases he : x = y <;> simpa [he] using h2 x y)
  exact ⟨c,hc, by simpa [ind] using H⟩

open MvPolynomial in
lemma generic_half {F J K : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype J] [Fintype K] [DecidableEq J] {P : MvPolynomial J F} (hP : P ≠ 0)
    (hK : 2 * P.totalDegree ≤ Fintype.card K) :
    Fintype.card (J → K) ≤ 2 * #{c : J → K | (aeval c) P ≠ 0} := by
  classical
  let e := Fintype.equivFin J
  let P' := (rename e) (map (algebraMap F K) P)
  have hP0 : P' ≠ 0 := (map_ne_zero_iff (rename e) (rename_injective e e.injective)).mpr <|
    (map_ne_zero_iff (map (algebraMap F K)) (map_injective _ (algebraMap F K).injective)).mpr hP
  have hdeg : P'.totalDegree ≤ P.totalDegree := calc
    P'.totalDegree ≤ (map (algebraMap F K) P).totalDegree := totalDegree_rename_le ..
    _ = _ := by simp [totalDegree, support_map_of_injective _ (algebraMap F K).injective]
  have H := schwartz_zippel_totalDegree hP0 (univ : Finset K)
  simp only [Fintype.piFinset_univ, card_univ] at H
  have eq : #{c : Fin (Fintype.card J) → K | eval c P' = 0} = #{c : J → K | aeval c P = 0} := by
    apply Finset.card_equiv (e.symm.arrowCongr (Equiv.refl K))
    intro i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, P', eval_rename, eval_map, aeval_def]
    rfl
  rw [eq, div_le_div_iff₀ (by positivity) (by positivity)] at H
  have hnat : #{c : J → K | aeval c P = 0} * Fintype.card K ≤
      P'.totalDegree * Fintype.card K ^ Fintype.card J := by exact_mod_cast H
  have hnat' : 2 * #{c : J → K | aeval c P = 0} ≤ Fintype.card K ^ Fintype.card J := by
    by_contra! h
    have hpos : 0 < Fintype.card K := Fintype.card_pos
    nlinarith [Nat.mul_le_mul_right (Fintype.card K ^ Fintype.card J) (hdeg.trans_eq rfl),
      Nat.mul_lt_mul_of_pos_right h hpos, Nat.mul_le_mul_right (Fintype.card K ^ Fintype.card J) hK]
  have hc := Finset.card_filter_add_card_filter_not (s := univ) (fun c : J → K => aeval c P = 0)
  simp only [card_univ, Fintype.card_fun] at hc ⊢
  have H : #{a : J → K | ¬ (aeval a) P = 0} = #{a : J → K | (aeval a) P ≠ 0} := by congr
  omega

end
end Erdos571.Aux
