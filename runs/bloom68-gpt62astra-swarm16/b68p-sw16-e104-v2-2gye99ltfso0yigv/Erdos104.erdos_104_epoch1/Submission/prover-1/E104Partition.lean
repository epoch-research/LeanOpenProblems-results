import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! E104Partition. -/

noncomputable section

open MvPolynomial
open scoped BigOperators
attribute [local instance low] Classical.propDecidable

namespace E104Partition

def Bisects {J : Type*} (s : Finset J) (f : J → ℝ) : Prop :=
  2 * (s.filter (fun j => 0 < f j)).card ≤ s.card ∧
  2 * (s.filter (fun j => f j < 0)).card ≤ s.card

abbrev Bisector : Prop :=
  ∀ {I V J : Type} [Fintype I] [Fintype V] [Fintype J],
    Fintype.card I < Fintype.card V → ∀ (s : I → Finset J) (v : J → V → ℝ),
      ∃ a : V → ℝ, a ≠ 0 ∧ ∀ i, Bisects (s i) (fun j => ∑ k, a k * v j k)

theorem bisects_map_iff {J K : Type*} (e : J ↪ K) (s : Finset J) (f : K → ℝ) :
    Bisects (s.map e) f ↔ Bisects s (fun j => f (e j)) := by
  simp [Bisects, Finset.filter_map]

theorem Bisector.on_finsets (bisect : Bisector) {I V J : Type*} [Fintype I] [Fintype V]
    (hdim : Fintype.card I < Fintype.card V) (s : I → Finset J) (v : J → V → ℝ) :
    ∃ a : V → ℝ, a ≠ 0 ∧ ∀ i, Bisects (s i) (fun j => ∑ k, a k * v j k) := by
  let U := Finset.univ.biUnion s
  let e : Fin U.card ↪ J := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let S (i : I) := Finset.univ.filter (fun d => e d ∈ s i)
  have hS (i : I) : (S i).map e = s i := by
    ext j
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro hj
      have hU : j ∈ U := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
      let d := U.equivFin ⟨j, hU⟩
      have hd : e d = j := by simp [e, d]
      exact ⟨d, hd ▸ hj, hd⟩
  let eI := Fintype.equivFin I
  let eV := Fintype.equivFin V
  obtain ⟨a, ha, H⟩ := bisect (I := Fin (Fintype.card I)) (V := Fin (Fintype.card V))
    (by simpa using hdim) (fun i => S (eI.symm i)) (fun d k => v (e d) (eV.symm k))
  refine ⟨fun k => a (eV k), fun hz => ha ?_, ?_⟩
  · funext k
    simpa only [Equiv.apply_symm_apply, Pi.zero_apply] using congrFun hz (eV.symm k)
  · intro i
    rw [← hS i, bisects_map_iff]
    have he (d) : ∑ k, a (eV k) * v (e d) k = ∑ k, a k * v (e d) (eV.symm k) := by
      simpa only [Equiv.symm_apply_apply] using eV.sum_comp (fun k => a k * v (e d) (eV.symm k))
    simpa only [he, Equiv.symm_apply_apply] using H (eI i)

section Tensor

variable {σ : Type*} [Fintype σ] {t : ℕ}

def boxExponent (e : σ → Fin t) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i).val)

@[simp] theorem boxExponent_apply (e : σ → Fin t) (i : σ) :
    boxExponent e i = (e i).val := rfl

theorem boxExponent_injective : Function.Injective (boxExponent (σ := σ) (t := t)) := by
  intro e f h
  funext i
  exact Fin.ext (congrArg (fun d : σ →₀ ℕ => d i) h)

def tensorPolynomial (a : (σ → Fin t) → ℝ) : MvPolynomial σ ℝ :=
  ∑ e, monomial (boxExponent e) (a e)

@[simp] theorem coeff_tensorPolynomial (a : (σ → Fin t) → ℝ) (e : σ → Fin t) :
    coeff (boxExponent e) (tensorPolynomial a) = a e := by
  simp [tensorPolynomial, coeff_sum, boxExponent_injective.eq_iff]

theorem tensorPolynomial_ne_zero {a : (σ → Fin t) → ℝ} (ha : a ≠ 0) :
    tensorPolynomial a ≠ 0 := by
  intro h
  apply ha
  funext e
  rw [← coeff_tensorPolynomial a e, h, coeff_zero]
  rfl

theorem eval_tensorPolynomial (a : (σ → Fin t) → ℝ) (x : σ → ℝ) :
    eval x (tensorPolynomial a) = ∑ e, a e * ∏ i, x i ^ (e i).val := by
  simp only [tensorPolynomial, map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  rfl

theorem degreeOf_tensorPolynomial (a : (σ → Fin t) → ℝ) (i : σ) :
    (tensorPolynomial a).degreeOf i ≤ t - 1 := by
  apply (degreeOf_sum_le i _ _).trans (Finset.sup_le ?_)
  intro e _
  by_cases he : a e = 0
  · simp [he]
  · rw [degreeOf_monomial_eq _ _ he, boxExponent_apply]
    exact Nat.le_pred_of_lt (e i).isLt

theorem totalDegree_tensorPolynomial (a : (σ → Fin t) → ℝ) :
    (tensorPolynomial a).totalDegree ≤ Fintype.card σ * (t - 1) := by
  apply totalDegree_finsetSum_le
  intro e _
  refine (totalDegree_monomial_le (boxExponent e) (a e)).trans ?_
  change ((Finsupp.equivFunOnFinite.symm _).sum fun _ n => n) ≤ _
  rw [Finsupp.equivFunOnFinite_symm_sum]
  calc
    ∑ i, (e i).val ≤ ∑ _i : σ, (t - 1) := Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (e i).isLt
    _ = _ := by simp

end Tensor

theorem exists_tensor_bisector (bisect : Bisector) {I J σ : Type*} [Fintype I]
    [Fintype σ] {t : ℕ} (hdim : Fintype.card I < t ^ Fintype.card σ)
    (s : I → Finset J) (x : J → σ → ℝ) :
    ∃ a : (σ → Fin t) → ℝ, a ≠ 0 ∧
      ∀ i, Bisects (s i) (fun j => eval (x j) (tensorPolynomial a)) := by
  have hd : Fintype.card I < Fintype.card (σ → Fin t) := by simpa using hdim
  simpa only [eval_tensorPolynomial] using
    (Bisector.on_finsets bisect hd s (fun j (e : σ → Fin t) => ∏ i, x j i ^ (e i).val))

theorem exists_polynomial_bisector (bisect : Bisector) {I J σ : Type*} [Fintype I]
    [Fintype σ] {t : ℕ} (hdim : Fintype.card I < t ^ Fintype.card σ)
    (s : I → Finset J) (x : J → σ → ℝ) :
    ∃ p : MvPolynomial σ ℝ, p ≠ 0 ∧ p.totalDegree ≤ Fintype.card σ * (t - 1) ∧
      (∀ i, p.degreeOf i ≤ t - 1) ∧ ∀ i, Bisects (s i) (fun j => eval (x j) p) := by
  obtain ⟨a, ha, h⟩ := exists_tensor_bisector bisect hdim s x
  exact ⟨tensorPolynomial a, tensorPolynomial_ne_zero ha, totalDegree_tensorPolynomial a,
    degreeOf_tensorPolynomial a, h⟩

def StrictSign : Bool → ℝ → Prop
  | true, z => 0 < z
  | false, z => z < 0

theorem Bisects.card_sign_le {J : Type*} {s : Finset J} {f : J → ℝ} (h : Bisects s f)
    (b : Bool) : 2 * (s.filter (fun j => StrictSign b (f j))).card ≤ s.card := by
  cases b
  · exact h.2
  · exact h.1

def bucket {J σ ι : Type*} (s : Finset J) (x : J → σ → ℝ) (P : ι → MvPolynomial σ ℝ)
    (ε : ι → Bool) : Finset J :=
  s.filter fun j => ∀ i, StrictSign (ε i) (eval (x j) (P i))

@[simp] theorem mem_bucket {J σ ι : Type*} {s : Finset J} {x : J → σ → ℝ}
    {P : ι → MvPolynomial σ ℝ} {ε : ι → Bool} {j : J} :
    j ∈ bucket s x P ε ↔ j ∈ s ∧ ∀ i, StrictSign (ε i) (eval (x j) (P i)) := Finset.mem_filter

theorem bucket_snoc {J σ : Type*} {b : ℕ} (s : Finset J) (x : J → σ → ℝ)
    (P : Fin b → MvPolynomial σ ℝ) (q : MvPolynomial σ ℝ) (ε : Fin (b + 1) → Bool) :
    bucket s x (Fin.snoc P q) ε = (bucket s x P (Fin.init ε)).filter
      (fun j => StrictSign (ε (Fin.last b)) (eval (x j) q)) := by
  ext j
  simp [Fin.forall_fin_succ', Fin.init, and_assoc]

def testPrefix {α : Type*} {b : ℕ} (P : Fin b → α) (j : Fin b) : Fin j.val → α :=
  fun i => P (i.castLE j.isLt.le)

@[simp] theorem testPrefix_snoc_castSucc {α : Type*} {b : ℕ} (P : Fin b → α) (q : α) (j : Fin b) :
    testPrefix (Fin.snoc P q) j.castSucc = testPrefix P j := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ : Fin (b + 1) => α) q P (i.castLE j.isLt.le)

@[simp] theorem testPrefix_snoc_last {α : Type*} {b : ℕ} (P : Fin b → α) (q : α) :
    testPrefix (Fin.snoc P q) (Fin.last b) = P := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ : Fin (b + 1) => α) q P i

def Splits {I J σ : Type*} {b : ℕ} (s : I → Finset J) (x : J → σ → ℝ)
    (P : Fin b → MvPolynomial σ ℝ) : Prop :=
  ∀ (j : Fin b) (u : I) (ε : Fin j.val → Bool),
    Bisects (bucket (s u) x (testPrefix P j) ε) (fun v => eval (x v) (P j))

theorem splits_snoc_iff {I J σ : Type*} {b : ℕ} {s : I → Finset J} {x : J → σ → ℝ}
    {P : Fin b → MvPolynomial σ ℝ} {q : MvPolynomial σ ℝ} :
    Splits s x (Fin.snoc P q) ↔ Splits s x P ∧
      ∀ (u : I) (ε : Fin b → Bool), Bisects (bucket (s u) x P ε) (fun v => eval (x v) q) := by
  simp [Splits, Fin.forall_fin_succ']

theorem Splits.card_bound {I J σ : Type*} {b : ℕ} {s : I → Finset J} {x : J → σ → ℝ}
    {P : Fin b → MvPolynomial σ ℝ} (H : Splits s x P) (u : I) (ε : Fin b → Bool) :
    2 ^ b * (bucket (s u) x P ε).card ≤ (s u).card := by
  induction b with
  | zero => simp [bucket]
  | succ b ih =>
    rw [← Fin.snoc_init_self P] at H ⊢
    obtain ⟨h0, hq⟩ := splits_snoc_iff.mp H
    rw [bucket_snoc, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ((hq u (Fin.init ε)).card_sign_le (ε (Fin.last b)))).trans
      (ih h0 (Fin.init ε))

theorem exists_partition_schedule (bisect : Bisector) {I J σ : Type*} [Fintype I] [Fintype σ]
    (s : I → Finset J) (x : J → σ → ℝ) (b : ℕ) (t : ℕ → ℕ)
    (hdim : ∀ j < b, Fintype.card I * 2 ^ j < t j ^ Fintype.card σ) :
    ∃ P : Fin b → MvPolynomial σ ℝ,
      (∀ j, P j ≠ 0 ∧ (P j).totalDegree ≤ Fintype.card σ * (t j.val - 1) ∧
        ∀ i, (P j).degreeOf i ≤ t j.val - 1) ∧ Splits s x P := by
  induction b with
  | zero => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ b ih =>
    obtain ⟨P, hP, hsplit⟩ := ih (fun j hj => hdim j (Nat.lt_succ_of_lt hj))
    let S (u : I × (Fin b → Bool)) := bucket (s u.1) x P u.2
    have hd : Fintype.card (I × (Fin b → Bool)) < t b ^ Fintype.card σ := by
      simpa using hdim b b.lt_succ_self
    obtain ⟨q, hq, hdeg, hbox, hbal⟩ := exists_polynomial_bisector bisect hd S x
    refine ⟨Fin.snoc P q, ?_, splits_snoc_iff.mpr ⟨hsplit, fun u ε => hbal (u, ε)⟩⟩
    rw [Fin.forall_fin_succ']
    simpa using And.intro hP (And.intro hq (And.intro hdeg hbox))

def tensorWidth (k j : ℕ) : ℕ := 2 ^ (j / k + 1)

theorem tensorWidth_enough {k : ℕ} (hk : 0 < k) (j : ℕ) :
    2 ^ j < tensorWidth k j ^ k := by
  rw [tensorWidth, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _))

def degreeBudget (k b : ℕ) : ℕ := ∑ j ∈ Finset.range b, k * (tensorWidth k j - 1)

theorem degreeBudget_blocks {k : ℕ} (hk : 0 < k) (a : ℕ) :
    degreeBudget k (k * a) = k ^ 2 * (2 * (2 ^ a - 1) - a) := by
  unfold degreeBudget
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have block : ∑ j ∈ Finset.range k, k * (tensorWidth k (k * a + j) - 1) =
        k ^ 2 * (2 ^ (a + 1) - 1) := calc
      _ = ∑ _j ∈ Finset.range k, k * (2 ^ (a + 1) - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [tensorWidth, Nat.mul_add_div hk, Nat.div_eq_of_lt (Finset.mem_range.mp hj)]
      _ = _ := by simp [pow_two, Nat.mul_assoc]
    rw [block, ← Nat.mul_add]
    apply congrArg (k ^ 2 * ·)
    have h : a < 2 ^ a := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem degreeBudget_le_blocks {k b a : ℕ} (hk : 0 < k) (hb : b ≤ k * a) :
    degreeBudget k b ≤ 2 * k ^ 2 * (2 ^ a - 1) := calc
  _ ≤ degreeBudget k (k * a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hb) (by intros; exact Nat.zero_le _)
  _ = k ^ 2 * (2 * (2 ^ a - 1) - a) := degreeBudget_blocks hk a
  _ ≤ k ^ 2 * (2 * (2 ^ a - 1)) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  _ = _ := by ring

theorem degreeBudget_le {k : ℕ} (hk : 0 < k) (b : ℕ) :
    degreeBudget k b ≤ 4 * k ^ 2 * 2 ^ (b / k) := calc
  _ ≤ 2 * k ^ 2 * (2 ^ (b / k + 1) - 1) := degreeBudget_le_blocks hk (Nat.lt_mul_div_succ b hk).le
  _ ≤ 2 * k ^ 2 * 2 ^ (b / k + 1) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  _ = _ := by rw [pow_succ]; ring

theorem degreeBudget_pow_le {k : ℕ} (hk : 0 < k) (b : ℕ) :
    degreeBudget k b ^ k ≤ (4 * k ^ 2) ^ k * 2 ^ b := calc
  _ ≤ (4 * k ^ 2 * 2 ^ (b / k)) ^ k := Nat.pow_le_pow_left (degreeBudget_le hk b) k
  _ = (4 * k ^ 2) ^ k * 2 ^ (b / k * k) := by rw [mul_pow, ← pow_mul]
  _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self b k))

theorem exists_partition_budget (bisect : Bisector) {J : Type*} {k : ℕ} (hk : 0 < k) (b : ℕ)
    (s : Finset J) (x : J → Fin k → ℝ) :
    ∃ P : Fin b → MvPolynomial (Fin k) ℝ, (∀ j, P j ≠ 0) ∧
      (∑ j, (P j).totalDegree) ≤ degreeBudget k b ∧
      ∀ ε, 2 ^ b * (bucket s x P ε).card ≤ s.card := by
  obtain ⟨P, hP, hs⟩ := exists_partition_schedule bisect (fun _ : Unit => s) x b (tensorWidth k)
    (fun j _ => by simpa using tensorWidth_enough hk j)
  refine ⟨P, fun j => (hP j).1, ?_, hs.card_bound ()⟩
  calc
    _ ≤ ∑ j : Fin b, k * (tensorWidth k j.val - 1) :=
      Finset.sum_le_sum fun j _ => by simpa using (hP j).2.1
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => k * (tensorWidth k j - 1)) b

theorem exists_partition_power (bisect : Bisector) {J : Type*} {k : ℕ} (hk : 0 < k) (b : ℕ)
    (s : Finset J) (x : J → Fin k → ℝ) :
    ∃ P : Fin b → MvPolynomial (Fin k) ℝ, (∀ j, P j ≠ 0) ∧
      (∑ j, (P j).totalDegree) ≤ 4 * k ^ 2 * 2 ^ (b / k) ∧
      ∀ ε, 2 ^ b * (bucket s x P ε).card ≤ s.card := by
  obtain ⟨P, hn, hd, h⟩ := exists_partition_budget bisect hk b s x
  exact ⟨P, hn, hd.trans (degreeBudget_le hk b), h⟩

theorem exists_partition_blocks (bisect : Bisector) {J : Type*} {k : ℕ} (hk : 0 < k) (a : ℕ)
    (s : Finset J) (x : J → Fin k → ℝ) :
    ∃ P : Fin (k * a) → MvPolynomial (Fin k) ℝ, (∀ j, P j ≠ 0) ∧
      (∑ j, (P j).totalDegree) ≤ 2 * k ^ 2 * (2 ^ a - 1) ∧
      ∀ ε, (2 ^ a) ^ k * (bucket s x P ε).card ≤ s.card := by
  obtain ⟨P, hn, hd, h⟩ := exists_partition_budget bisect hk (k * a) s x
  refine ⟨P, hn, hd.trans (degreeBudget_le_blocks hk le_rfl), fun ε => ?_⟩
  rw [← pow_mul, Nat.mul_comm a k]
  exact h ε

private theorem pow_clog_sub_one_le (r : ℕ) : 2 ^ Nat.clog 2 r - 1 ≤ 2 * (r - 1) := by
  cases h : Nat.clog 2 r with
  | zero => simp
  | succ a =>
    have hh := Nat.pow_lt_of_lt_clog (show a < Nat.clog 2 r by omega)
    rw [pow_succ]
    omega

theorem exists_partition_scale (bisect : Bisector) {J : Type*} {k : ℕ} (hk : 0 < k) (r : ℕ)
    (s : Finset J) (x : J → Fin k → ℝ) :
    ∃ P : Fin (k * Nat.clog 2 r) → MvPolynomial (Fin k) ℝ, (∀ j, P j ≠ 0) ∧
      (∑ j, (P j).totalDegree) ≤ 4 * k ^ 2 * (r - 1) ∧
      ∀ ε, r ^ k * (bucket s x P ε).card ≤ s.card := by
  obtain ⟨P, hn, hd, h⟩ := exists_partition_blocks bisect hk (Nat.clog 2 r) s x
  refine ⟨P, hn, ?_, fun ε => ?_⟩
  · calc
      _ ≤ 2 * k ^ 2 * (2 ^ Nat.clog 2 r - 1) := hd
      _ ≤ 2 * k ^ 2 * (2 * (r - 1)) := Nat.mul_le_mul_left _ (pow_clog_sub_one_le r)
      _ = _ := by ring
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) r) k)).trans
      (h ε)

theorem factorCount_scale_le (k r : ℕ) : k * Nat.clog 2 r ≤ k * (r - 1) := by
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  cases r with
  | zero => simp
  | succ n => simpa using (Nat.lt_two_pow_self (n := n))

section SignFibers

variable {J K σ ι : Type*}

def signedBit (b : Bool) : SignType := if b then 1 else -1

theorem strictSign_iff_sign (b : Bool) (z : ℝ) :
    StrictSign b z ↔ SignType.sign z = signedBit b := by
  cases b
  · exact sign_eq_neg_one_iff.symm
  · exact sign_eq_one_iff.symm

theorem bucket_eq_sign_fiber (s : Finset J) (x : J → σ → ℝ) (P : ι → MvPolynomial σ ℝ)
    (ε : ι → Bool) : bucket s x P ε = s.filter
      (fun j => (fun i => SignType.sign (eval (x j) (P i))) = fun i => signedBit (ε i)) := by
  ext j
  simp only [mem_bucket, Finset.mem_filter, strictSign_iff_sign, funext_iff]

theorem exists_bucket_eq_sign_fiber (s : Finset J) (x : J → σ → ℝ) (P : ι → MvPolynomial σ ℝ)
    (τ : ι → SignType) (hτ : ∀ i, τ i ≠ 0) : ∃ ε, bucket s x P ε =
      s.filter (fun j => (fun i => SignType.sign (eval (x j) (P i))) = τ) := by
  have he (i : ι) : ∃ b, signedBit b = τ i := by
    rcases SignType.trichotomy (τ i) with hn | hz | hp
    · exact ⟨false, hn.symm⟩
    · exact (hτ i hz).elim
    · exact ⟨true, hp.symm⟩
  choose ε hε using he
  exact ⟨ε, by rw [bucket_eq_sign_fiber, funext hε]⟩

theorem exists_eval_mul_neg {s : Finset J} {t : Finset K} {x : J → σ → ℝ} {y : K → σ → ℝ}
    {P : ι → MvPolynomial σ ℝ} {v : J} {w : K} {ε η : ι → Bool} (hne : ε ≠ η)
    (hv : v ∈ bucket s x P ε) (hw : w ∈ bucket t y P η) :
    ∃ i, eval (x v) (P i) * eval (y w) (P i) < 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hv' := (mem_bucket.mp hv).2 i
  have hw' := (mem_bucket.mp hw).2 i
  refine ⟨i, ?_⟩
  generalize ε i = b at hi hv'
  generalize η i = c at hi hw'
  cases b <;> cases c
  · exact (hi rfl).elim
  · exact mul_neg_of_neg_of_pos hv' hw'
  · exact mul_neg_of_pos_of_neg hv' hw'
  · exact (hi rfl).elim

theorem bucket_disjoint {s : Finset J} {x : J → σ → ℝ} {P : ι → MvPolynomial σ ℝ}
    {ε η : ι → Bool} (hne : ε ≠ η) : Disjoint (bucket s x P ε) (bucket s x P η) := by
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  obtain ⟨i, hi⟩ := exists_eval_mul_neg hne hj hj'
  exact (mul_self_nonneg _).not_gt hi

variable [Fintype ι]

theorem card_realized_buckets_le (s : Finset J) (x : J → σ → ℝ) (P : ι → MvPolynomial σ ℝ) :
    (Finset.univ.filter (fun ε : ι → Bool => (bucket s x P ε).Nonempty)).card ≤
      (s.image (fun j i => SignType.sign (eval (x j) (P i)))).card := by
  apply Finset.card_le_card_of_injOn (fun ε i => signedBit (ε i))
  · intro ε hε
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hε).2
    obtain ⟨hs, h⟩ := mem_bucket.mp hj
    exact Finset.mem_image.mpr ⟨j, hs, funext fun i => (strictSign_iff_sign ..).mp (h i)⟩
  · intro ε _ η _ he
    have hinj : Function.Injective signedBit := by decide
    exact funext fun i => hinj (congrFun he i)

theorem product_wall {P : ι → MvPolynomial σ ℝ} (hn : ∀ i, P i ≠ 0) :
    (∏ i, P i) ≠ 0 ∧ (∏ i, P i).totalDegree ≤ ∑ i, (P i).totalDegree :=
  ⟨Finset.prod_ne_zero_iff.mpr fun i _ => hn i, totalDegree_finsetProd _ _⟩

theorem eval_wall_ne_zero_iff (P : ι → MvPolynomial σ ℝ) (z : σ → ℝ) :
    eval z (∏ i, P i) ≠ 0 ↔ ∀ i, eval z (P i) ≠ 0 := by
  simp only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies]

private theorem strictSign_iff_bit (b : Bool) (z : ℝ) :
    StrictSign b z ↔ z ≠ 0 ∧ decide (0 < z) = b := by
  cases b
  · simp only [StrictSign, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => ⟨h.ne, h.le⟩, fun ⟨h, h'⟩ => lt_of_le_of_ne h' h⟩
  · simp only [StrictSign, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.ne', h⟩, And.right⟩

theorem mem_bucket_iff_off_wall {s : Finset J} {x : J → σ → ℝ} {P : ι → MvPolynomial σ ℝ}
    {ε : ι → Bool} {j : J} : j ∈ bucket s x P ε ↔ j ∈ s ∧ eval (x j) (∏ i, P i) ≠ 0 ∧
      (fun i => decide (0 < eval (x j) (P i))) = ε := by
  simp only [mem_bucket, strictSign_iff_bit, forall_and, eval_wall_ne_zero_iff, funext_iff]

theorem existsUnique_bucket_iff (s : Finset J) (x : J → σ → ℝ) (P : ι → MvPolynomial σ ℝ) (j : J) :
    (∃! ε, j ∈ bucket s x P ε) ↔ j ∈ s ∧ eval (x j) (∏ i, P i) ≠ 0 := by
  constructor
  · rintro ⟨ε, hj, _⟩
    obtain ⟨h, hn, _⟩ := mem_bucket_iff_off_wall.mp hj
    exact ⟨h, hn⟩
  · rintro ⟨h, hn⟩
    exact ⟨_, mem_bucket_iff_off_wall.mpr ⟨h, hn, rfl⟩,
      fun _ hε => (mem_bucket_iff_off_wall.mp hε).2.2.symm⟩

theorem signs_on_preconnected (P : ι → MvPolynomial σ ℝ) {C : Set (σ → ℝ)}
    (hc : IsPreconnected C) (hn : ∀ z ∈ C, eval z (∏ i, P i) ≠ 0) :
    ∃ ε : ι → Bool, ∀ z ∈ C, ∀ i, StrictSign (ε i) (eval z (P i)) := by
  have he (i : ι) : ∃ b, ∀ z ∈ C, StrictSign b (eval z (P i)) := by
    obtain hp | hm := hc.mapsTo_Ioi_or_Iio (P i).continuous_eval.continuousOn
      (fun z hz => (eval_wall_ne_zero_iff P z).mp (hn z hz) i)
    · exact ⟨true, hp⟩
    · exact ⟨false, hm⟩
  choose ε hε using he
  exact ⟨ε, fun z hz i => hε i z hz⟩

end SignFibers

theorem exists_partition_signs (bisect : Bisector) {J : Type*} {k : ℕ} (hk : 0 < k) (r : ℕ)
    (s : Finset J) (x : J → Fin k → ℝ) :
    ∃ P : Fin (k * Nat.clog 2 r) → MvPolynomial (Fin k) ℝ, (∀ j, P j ≠ 0) ∧
      (∑ j, (P j).totalDegree) ≤ 4 * k ^ 2 * (r - 1) ∧
      ∀ τ : Fin (k * Nat.clog 2 r) → SignType, (∀ i, τ i ≠ 0) →
        r ^ k * (s.filter (fun j => (fun i => SignType.sign (eval (x j) (P i))) = τ)).card ≤ s.card := by
  obtain ⟨P, hn, hd, hb⟩ := exists_partition_scale bisect hk r s x
  refine ⟨P, hn, hd, fun τ hτ => ?_⟩
  obtain ⟨ε, he⟩ := exists_bucket_eq_sign_fiber s x P τ hτ
  calc
    _ = r ^ k * (bucket s x P ε).card := congrArg (fun t : Finset J => r ^ k * t.card)
      ((Finset.filter_congr_decidable _ _ _).symm.trans he.symm)
    _ ≤ _ := hb ε

theorem exists_partition_wall (bisect : Bisector) {J : Type*} {k : ℕ} (hk : 0 < k) (r : ℕ)
    (s : Finset J) (x : J → Fin k → ℝ) :
    ∃ F : MvPolynomial (Fin k) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 4 * k ^ 2 * (r - 1) ∧
      ∀ C : Set (Fin k → ℝ), IsPreconnected C → (∀ z ∈ C, eval z F ≠ 0) →
        r ^ k * (s.filter (fun j => x j ∈ C)).card ≤ s.card := by
  obtain ⟨P, hn, hd, hb⟩ := exists_partition_scale bisect hk r s x
  obtain ⟨hn', hd'⟩ := product_wall hn
  refine ⟨∏ i, P i, hn', hd'.trans hd, fun C hc hC => ?_⟩
  obtain ⟨ε, he⟩ := signs_on_preconnected P hc hC
  apply le_trans _ (hb ε)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hs, hCj⟩ := Finset.mem_filter.mp hj
  exact mem_bucket.mpr ⟨hs, he _ hCj⟩

end E104Partition
