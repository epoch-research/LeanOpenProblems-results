import FormalConjecturesUtil

/-!
# Sampling two disjoint vertex banks

A vertex independently receives one of three labels of weights `q, q, 1 - 2 * q`.
All expectations below are finite real sums. The product-of-sums identity gives
an exponential moment bound; summing the upper and lower tail tests then gives a
single labeling passing all of them.

`exists_banks` specializes this estimate to any fixed polynomial number of tests.
`exists_banks_with_links` also retains internal edges of every thick link, by
applying the vertex estimates to the two families of incidence fibers.
-/

open Finset Filter
open scoped BigOperators Topology

namespace EG184.Sampling

universe u v

noncomputable section

variable {V : Type*} [Fintype V]

private def mass (q : ℝ) (j : Fin 3) : ℝ := if j = 2 then 1 - 2 * q else q

private lemma mass_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (j : Fin 3) :
    0 ≤ mass q j := by unfold mass; split <;> linarith

private lemma sum_mass (q : ℝ) : ∑ j, mass q j = 1 := by
  simp +decide [Fin.sum_univ_three, mass]; ring

private def weight (q : ℝ) (f : V → Fin 3) : ℝ := ∏ x, mass q (f x)

private lemma weight_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (f : V → Fin 3) :
    0 ≤ weight q f := prod_nonneg fun _ _ => mass_nonneg hq hq' _

open Classical in
private lemma sum_weight (q : ℝ) : ∑ f : V → Fin 3, weight q f = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]; simp [sum_mass]

open Classical in
private def avg (q : ℝ) (Z : (V → Fin 3) → ℝ) : ℝ := ∑ f, weight q f * Z f

private lemma avg_add (q : ℝ) (X Y : (V → Fin 3) → ℝ) :
    avg q (fun f => X f + Y f) = avg q X + avg q Y := by simp [avg, mul_add, sum_add_distrib]

private lemma avg_sum {ι : Type*} (q : ℝ) (s : Finset ι) (Z : ι → (V → Fin 3) → ℝ) :
    avg q (fun f => ∑ i ∈ s, Z i f) = ∑ i ∈ s, avg q (Z i) := by
  simp only [avg, mul_sum]; exact sum_comm

private def hits (f : V → Fin 3) (j : Fin 3) (S : Finset V) : ℕ :=
  (S.filter fun x => f x = j).card

open Classical in
private lemma tilt_prod (f : V → Fin 3) (j : Fin 3) (S : Finset V) (t : ℝ) :
    Real.exp (t * hits f j S) =
      ∏ x, if x ∈ S then (if f x = j then Real.exp t else 1) else 1 := by
  rw [prod_ite_mem_eq, ← prod_filter, prod_const, mul_comm, Real.exp_nat_mul]; rfl

/-- The finite exponential moment (including a constant shift). -/
private lemma avg_exp_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (j : Fin 3) (hj : j ≠ 2)
    (S : Finset V) (t c : ℝ) :
    avg q (fun f => Real.exp (c + t * hits f j S)) ≤
      Real.exp (c + S.card * (q * (Real.exp t - 1))) := by
  classical
  let g (x : V) (k : Fin 3) : ℝ :=
    if x ∈ S then (if k = j then Real.exp t else 1) else 1
  have single (x : V) : (∑ k, mass q k * g x k) =
      if x ∈ S then 1 + q * (Real.exp t - 1) else 1 := by
    by_cases hx : x ∈ S
    · have hk (k : Fin 3) : mass q k * g x k = mass q k +
          (if k = j then q * (Real.exp t - 1) else 0) := by
        by_cases h : k = j
        · subst k; simp [g, hx, mass, hj]; ring
        · simp [g, hx, h]
      simp only [hk, sum_add_distrib, sum_mass, hx, if_true]; simp
    · simp [g, hx, sum_mass]
  have fac : avg q (fun f => Real.exp (t * hits f j S)) =
      (1 + q * (Real.exp t - 1)) ^ S.card := by
    calc
      _ = ∑ f : V → Fin 3, ∏ x, (mass q (f x) * g x (f x)) := by
        simp only [avg, weight, tilt_prod, g, prod_mul_distrib]
      _ = ∏ x, ∑ k, mass q k * g x k := (Fintype.prod_sum (fun x k => mass q k * g x k)).symm
      _ = _ := by simp_rw [single]; rw [prod_ite_mem_eq, prod_const]
  have hbase : 0 ≤ 1 + q * (Real.exp t - 1) := by
    nlinarith [mul_nonneg hq (Real.exp_nonneg t)]
  have hb : 1 + q * (Real.exp t - 1) ≤ Real.exp (q * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (q * (Real.exp t - 1))]
  calc
    _ = Real.exp c * avg q (fun f => Real.exp (t * hits f j S)) := by
      simp only [avg, Real.exp_add, mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ Real.exp c * (Real.exp (q * (Real.exp t - 1))) ^ S.card := by
      rw [fac]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hb _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

private def score (q N : ℝ) (T : Finset (Finset V)) (j : Fin 3) (f : V → Fin 3) : ℝ :=
  Real.exp (-3 * q * N + hits f j univ) + ∑ S ∈ T, Real.exp (q / 2 * S.card - hits f j S)

private lemma score_nonneg (q N : ℝ) (T : Finset (Finset V)) (j : Fin 3) (f : V → Fin 3) :
    0 ≤ score q N T j f := add_nonneg (Real.exp_nonneg _) (sum_nonneg fun _ _ => Real.exp_nonneg _)

private lemma avg_score_le {q N m : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hn : (Fintype.card V : ℝ) ≤ N) (T : Finset (Finset V)) (hm : ∀ S ∈ T, m ≤ S.card)
    (j : Fin 3) (hj : j ≠ 2) :
    avg q (score q N T j) ≤ Real.exp (-q * N) + T.card * Real.exp (-q * m / 10) := by
  unfold score
  rw [avg_add, avg_sum]
  apply add_le_add
  · calc
      _ ≤ Real.exp (-3 * q * N + Fintype.card V * (q * (Real.exp 1 - 1))) := by
        simpa using avg_exp_le hq hq' j hj (univ : Finset V) 1 (-3 * q * N)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h₁ : q * (Real.exp 1 - 1) ≤ q * 2 := by
          apply mul_le_mul_of_nonneg_left _ hq; linarith [Real.exp_one_lt_three]
        have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
        have h₃ := mul_le_mul_of_nonneg_right hn (show 0 ≤ q * 2 by positivity)
        linarith
  · calc
      _ ≤ ∑ _S ∈ T, Real.exp (-q * m / 10) := by
        apply sum_le_sum
        intro S hS
        calc
          _ ≤ Real.exp (q / 2 * S.card + S.card * (q * (Real.exp (-1) - 1))) := by
            simpa only [neg_one_mul, sub_eq_add_neg] using avg_exp_le hq hq' j hj S (-1) (q / 2 * S.card)
          _ ≤ _ := by
            apply Real.exp_le_exp.mpr
            calc
              _ = q * S.card * (Real.exp (-1) - 1 / 2) := by ring
              _ ≤ q * S.card * (-1 / 10) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith [Real.exp_neg_one_lt_d9]
              _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (hm S hS) hq]
      _ = _ := by simp

private lemma exists_lt_one {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (Z : (V → Fin 3) → ℝ)
    (h : avg q Z < 1) : ∃ f, Z f < 1 := by
  classical
  by_contra! hall
  have hh := sum_le_sum (s := univ) fun f _ =>
    le_mul_of_one_le_right (weight_nonneg hq hq' f) (hall f)
  rw [sum_weight] at hh
  exact h.not_ge hh

/-- A bank with an absolute size cap, which samples every sufficiently large test set
at half the labeling rate. Small members of the test family need not be filtered out. -/
structure IsBank (q cap minSize : ℝ) (F : Finset (Finset V)) (B : Finset V) : Prop where
  size_le : (B.card : ℝ) ≤ cap
  sample [DecidableEq V] : ∀ S ∈ F, minSize ≤ (S.card : ℝ) → q / 2 * S.card ≤ (S ∩ B).card

/-- Nonasymptotic two-bank sampling. The last hypothesis is the total upper bound
on the expected sum of the exponential tail tests for both labels. -/
theorem exists_banks_of_tail {q N m : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hn : (Fintype.card V : ℝ) ≤ N) (F : Finset (Finset V))
    (htail : 2 * (Real.exp (-q * N) + F.card * Real.exp (-q * m / 10)) < 1) :
    ∃ B₀ B₁ : Finset V, Disjoint B₀ B₁ ∧
      IsBank q (3 * q * N) m F B₀ ∧ IsBank q (3 * q * N) m F B₁ := by
  classical
  let T := F.filter fun S => m ≤ (S.card : ℝ)
  have hT : (T.card : ℝ) ≤ F.card := by exact_mod_cast card_filter_le _ _
  have hb (j : Fin 3) (hj : j ≠ 2) :
      avg q (score q N T j) ≤ Real.exp (-q * N) + F.card * Real.exp (-q * m / 10) := by
    apply (avg_score_le hq hq' hn T (fun S hS => (mem_filter.mp hS).2) j hj).trans
    gcongr
  obtain ⟨f, hf⟩ := exists_lt_one hq hq' (fun f => score q N T 0 f + score q N T 1 f) (by
    rw [avg_add]; linarith [hb 0 (by decide), hb 1 (by decide)])
  let B (j : Fin 3) := univ.filter fun x => f x = j
  have good (j : Fin 3) (h : score q N T j f < 1) : IsBank q (3 * q * N) m F (B j) := by
    unfold score at h
    have hsum := sum_nonneg (s := T) fun S _ => Real.exp_nonneg (q / 2 * S.card - hits f j S)
    constructor
    · have hh : Real.exp (-3 * q * N + hits f j univ) < 1 := by linarith
      have := Real.exp_lt_one_iff.mp hh
      change (hits f j univ : ℝ) ≤ _
      linarith
    · intro _ S hS hm
      have hST : S ∈ T := mem_filter.mpr ⟨hS, hm⟩
      have hh := single_le_sum (fun s (_ : s ∈ T) => Real.exp_nonneg (q / 2 * s.card - hits f j s)) hST
      have he : Real.exp (q / 2 * S.card - hits f j S) < 1 := by
        linarith [Real.exp_nonneg (-3 * q * N + hits f j univ)]
      have := Real.exp_lt_one_iff.mp he
      have hEq : S ∩ B j = S.filter (fun x => f x = j) := by ext; simp [B]
      rw [hEq]; change _ ≤ (hits f j S : ℝ); linarith
  refine ⟨B 0, B 1, disjoint_left.mpr ?_, good 0 ?_, good 1 ?_⟩
  · intro x hx hy
    have : (0 : Fin 3) = 1 := ((mem_filter.mp hx).2).symm.trans (mem_filter.mp hy).2
    exact (by decide : (0 : Fin 3) ≠ 1) this
  · linarith [score_nonneg q N T 1 f]
  · linarith [score_nonneg q N T 0 f]

/-- Marginal probability of each of the two bank labels. -/
abbrev rate (n : ℕ) : ℝ := (n : ℝ) ^ (-0.01 : ℝ)

/-- The size cap and minimum test size at the vertex scale `n`. -/
abbrev VertexBank (n : ℕ) (F : Finset (Finset V)) (B : Finset V) : Prop :=
  IsBank (rate n) (3 * (n : ℝ) ^ (0.99 : ℝ)) ((n : ℝ) ^ (0.05 : ℝ)) F B

private lemma nat_rpow_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

private lemma poly_tail_tendsto (C : ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => C * (n : ℝ) ^ d * Real.exp (-(n : ℝ) ^ (0.04 : ℝ) / 10)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := C)).mul
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (25 * (d : ℝ)) (1 / 10) (by norm_num)).comp
      (nat_rpow_tendsto (by norm_num : (0 : ℝ) < 0.04)))
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg n), show (0.04 : ℝ) * (25 * d) = d by ring, Real.rpow_natCast]
  ring_nf

/-- Universal vertex-bank sampling for any fixed polynomial family size, in particular
`C * n ^ 4`. The cutoff is uniform in the vertex type and in the predetermined tests. -/
theorem exists_banks (C : ℝ) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {V : Type u} [Fintype V], Fintype.card V ≤ n →
      ∀ F : Finset (Finset V), (F.card : ℝ) ≤ C * (n : ℝ) ^ d →
      ∃ B₀ B₁ : Finset V, Disjoint B₀ B₁ ∧ VertexBank n F B₀ ∧ VertexBank n F B₁ := by
  have hq : Tendsto rate atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.01)).comp tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (nat_rpow_tendsto (by norm_num : (0 : ℝ) < 0.99))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, hq.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2),
    hu.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    (poly_tail_tendsto C d).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn hq' hu' hl'
  intro V _ hv F hF
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hqn : rate n * n = (n : ℝ) ^ (0.99 : ℝ) := by
    rw [show (0.99 : ℝ) = -0.01 + 1 by norm_num, Real.rpow_add hn0, Real.rpow_one]
  have hqm : rate n * (n : ℝ) ^ (0.05 : ℝ) = (n : ℝ) ^ (0.04 : ℝ) := by
    rw [show (0.04 : ℝ) = -0.01 + 0.05 by norm_num, Real.rpow_add hn0]
  have hh := exists_banks_of_tail (m := (n : ℝ) ^ (0.05 : ℝ)) (N := (n : ℝ))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) hq'.le (by exact_mod_cast hv) F (by
      rw [neg_mul, hqn, neg_mul, hqm]
      change Real.exp (-(n : ℝ) ^ (0.99 : ℝ)) < 1 / 4 at hu'
      linarith [mul_le_mul_of_nonneg_right hF (Real.exp_nonneg (-(n : ℝ) ^ (0.04 : ℝ) / 10))])
  simpa only [mul_assoc, hqn, VertexBank] using hh

/- Sampling thick links

Orient each cluster pair once and take `R x y` to mean that `(x,y)` is an edge
of that oriented link. Thus internal-to-bank edges are counted **once**, not
as two darts. No independence between edge events is used. We test the rows and
columns of the relation and allow an additive error for each small fiber.
-/

open Classical in
/-- Number of pairs in the relation with first endpoint in `X` and second in `Y`. -/
def linkEdges (R : V → V → Prop) (X Y : Finset V) : ℕ := ∑ x ∈ X, (Y.bipartiteAbove R x).card

omit [Fintype V] in
private lemma linkEdges_swap (R : V → V → Prop) (X Y : Finset V) :
    linkEdges R X Y = linkEdges (Function.swap R) Y X := by
  classical
  exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

open Classical in
/-- All row and column neighborhoods, chosen before sampling. -/
def linkTests (R : V → V → Prop) : Finset (Finset V) :=
  (univ.image fun x => univ.bipartiteAbove R x) ∪ (univ.image fun y => univ.bipartiteBelow R y)

theorem card_linkTests_le (R : V → V → Prop) : (linkTests R).card ≤ 2 * Fintype.card V := by
  classical
  have h (f : V → Finset V) : (univ.image f).card ≤ Fintype.card V := card_image_le.trans (by simp)
  unfold linkTests
  exact (card_union_le _ _).trans ((Nat.add_le_add (h _) (h _)).trans_eq (two_mul _).symm)

omit [Fintype V] in
theorem IsBank.mono {q cap m : ℝ} {F F' : Finset (Finset V)} {B : Finset V}
    (h : IsBank q cap m F B) (hF : F' ⊆ F) : IsBank q cap m F' B :=
  ⟨h.size_le, fun S hS => h.sample S (hF hS)⟩

omit [Fintype V] in
open Classical in
private lemma sample_add_error {q cap m : ℝ} {F : Finset (Finset V)} {B : Finset V}
    (h : IsBank q cap m F B) (hq : q ≤ 2) (hm : 0 ≤ m) {S : Finset V} (hS : S ∈ F) :
    q / 2 * (S.card : ℝ) ≤ (S ∩ B).card + m := by
  by_cases hlarge : m ≤ (S.card : ℝ)
  · linarith [h.sample S hS hlarge]
  · have := mul_le_mul_of_nonneg_right (show q / 2 ≤ 1 by linarith) (Nat.cast_nonneg (α := ℝ) S.card)
    linarith [Nat.cast_nonneg (α := ℝ) (S ∩ B).card]

open Classical in
private lemma sample_right {q cap m : ℝ} {F : Finset (Finset V)} {B : Finset V}
    (h : IsBank q cap m F B) (hq : q ≤ 2) (hm : 0 ≤ m) (R : V → V → Prop) (X : Finset V)
    (hR : ∀ x, univ.bipartiteAbove R x ∈ F) :
    q / 2 * linkEdges R X univ ≤ (linkEdges R X B : ℝ) + X.card * m := by
  calc
    _ = ∑ x ∈ X, q / 2 * (↑(univ.bipartiteAbove R x).card : ℝ) := by
      simp only [linkEdges, Nat.cast_sum, mul_sum]
    _ ≤ ∑ x ∈ X, ((B.bipartiteAbove R x).card + m) := by
      apply sum_le_sum
      intro x _
      have he : univ.bipartiteAbove R x ∩ B = B.bipartiteAbove R x := by ext; simp [and_comm]
      simpa only [he] using sample_add_error h hq hm (hR x)
    _ = _ := by simp [linkEdges, sum_add_distrib]

/-- Deterministic two-sided incidence count from the vertex sampling inequalities.
The loss `2*|V|*m` accounts for fibers below the minimum test size. -/
theorem IsBank.link_bound {q cap m : ℝ} {F : Finset (Finset V)} {B : Finset V}
    (h : IsBank q cap m F B) (hq : 0 ≤ q) (hq' : q ≤ 2) (hm : 0 ≤ m)
    (R : V → V → Prop) (hR : linkTests R ⊆ F) :
    (q / 2) ^ 2 * linkEdges R univ univ ≤ (linkEdges R B B : ℝ) + 2 * Fintype.card V * m := by
  classical
  have row (x : V) : univ.bipartiteAbove R x ∈ F :=
    hR (mem_union_left _ (mem_image_of_mem _ (mem_univ x)))
  have col (y : V) : univ.bipartiteAbove (Function.swap R) y ∈ F :=
    hR (mem_union_right _ (mem_image_of_mem (fun z => univ.bipartiteBelow R z) (mem_univ y)))
  have ha : q / 2 * linkEdges R univ univ ≤ (linkEdges R B univ : ℝ) + Fintype.card V * m := by
    rw [linkEdges_swap R univ univ, linkEdges_swap R B univ]
    simpa only [card_univ] using sample_right h hq' hm (Function.swap R) univ col
  have hb := sample_right h hq' hm R B row
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ q / 2 by positivity)
  have he₁ := mul_le_mul_of_nonneg_right (show q / 2 ≤ 1 by linarith)
    (show 0 ≤ (Fintype.card V : ℝ) * m by positivity)
  have he₂ := mul_le_mul_of_nonneg_right (show (B.card : ℝ) ≤ Fintype.card V by exact_mod_cast B.card_le_univ) hm
  linarith

private lemma thick_budget : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
    (n : ℝ) ^ (1.1 : ℝ) + 2 * n * (n : ℝ) ^ (0.05 : ℝ) ≤ (rate n / 2) ^ 2 * (n : ℝ) ^ (1.25 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1,
    (nat_rpow_tendsto (by norm_num : (0 : ℝ) < 0.13)).eventually_ge_atTop 12] with n hn hgap
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have he₁ : (n : ℝ) * (n : ℝ) ^ (0.05 : ℝ) = (n : ℝ) ^ (1.05 : ℝ) := by
    rw [show (1.05 : ℝ) = 1 + 0.05 by norm_num, Real.rpow_add hn₀, Real.rpow_one]
  have he₂ : (rate n / 2) ^ 2 * (n : ℝ) ^ (1.25 : ℝ) = (n : ℝ) ^ (0.13 : ℝ) * (n : ℝ) ^ (1.1 : ℝ) / 4 := by
    calc
      _ = ((n : ℝ) ^ (-0.01 : ℝ) * ((n : ℝ) ^ (-0.01 : ℝ) * (n : ℝ) ^ (1.25 : ℝ))) / 4 := by unfold rate; ring
      _ = _ := by simp only [← Real.rpow_add hn₀]; norm_num
  refine ⟨hn, ?_⟩
  rw [mul_assoc, he₁, he₂]
  linarith [Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num : (1.05 : ℝ) ≤ 1.1),
    mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hn₀.le 1.1)]

/-- Simultaneous vertex and link sampling. Both the tests `F` and the indexed
relations `R i` are fixed before the banks are chosen. For a link between
disjoint clusters `A, D` take `R i x y := x ∈ A ∧ y ∈ D ∧ G.Adj x y`.
Both input family sizes may be as large as `C * n ^ d` (`d = 4` suffices for the
stated polynomial bound). The output link counts use both endpoints in the same bank. -/
theorem exists_banks_with_links (C : ℝ) (d : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {V : Type u} [Fintype V], Fintype.card V ≤ n →
      ∀ (F : Finset (Finset V)) {ι : Type v} (L : Finset ι) (R : ι → V → V → Prop),
      (F.card : ℝ) ≤ C * (n : ℝ) ^ d → (L.card : ℝ) ≤ C * (n : ℝ) ^ d →
      ∃ B₀ B₁ : Finset V, Disjoint B₀ B₁ ∧ VertexBank n F B₀ ∧ VertexBank n F B₁ ∧
        ∀ i ∈ L, (n : ℝ) ^ (1.25 : ℝ) ≤ linkEdges (R i) univ univ →
          (n : ℝ) ^ (1.1 : ℝ) ≤ linkEdges (R i) B₀ B₀ ∧ (n : ℝ) ^ (1.1 : ℝ) ≤ linkEdges (R i) B₁ B₁ := by
  classical
  obtain ⟨N, hN⟩ := exists_banks.{u} (3 * C) (d + 1)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N, thick_budget] with n hn hbudget
  intro V _ hv F ι L R hF hL
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hbudget.1
  let T := F ∪ L.biUnion (fun i => linkTests (R i))
  have hcard : T.card ≤ F.card + L.card * (2 * n) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ i ∈ L, (linkTests (R i)).card := card_biUnion_le
      _ ≤ ∑ _i ∈ L, 2 * n := sum_le_sum fun i _ => (card_linkTests_le (R i)).trans (by gcongr)
      _ = _ := by simp
  have hpoly : (T.card : ℝ) ≤ (3 * C) * (n : ℝ) ^ (d + 1) := by
    have h₀ := (Nat.cast_nonneg (α := ℝ) F.card).trans hF
    calc
      _ ≤ F.card + (L.card : ℝ) * (2 * n) := by exact_mod_cast hcard
      _ ≤ C * (n : ℝ) ^ d + (C * (n : ℝ) ^ d) * (2 * n) := by gcongr
      _ ≤ C * (n : ℝ) ^ d * n + (C * (n : ℝ) ^ d) * (2 * n) :=
        add_le_add (le_mul_of_one_le_right h₀ hn₁) le_rfl
      _ = _ := by rw [pow_succ]; ring
  obtain ⟨B₀, B₁, hdis, h₀, h₁⟩ := hN n hn hv T hpoly
  refine ⟨B₀, B₁, hdis, h₀.mono subset_union_left, h₁.mono subset_union_left, ?_⟩
  intro i hi hthick
  have hT : linkTests (R i) ⊆ T := (subset_biUnion_of_mem (fun k => linkTests (R k)) hi).trans subset_union_right
  have enough (B : Finset V) (hB : VertexBank n T B) : (n : ℝ) ^ (1.1 : ℝ) ≤ linkEdges (R i) B B := by
    have hq : rate n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
    have hbound := hB.link_bound (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hq.trans (by norm_num))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (R i) hT
    have hE := mul_le_mul_of_nonneg_left hthick (sq_nonneg (rate n / 2))
    have herr := mul_le_mul_of_nonneg_right (show (Fintype.card V : ℝ) ≤ n by exact_mod_cast hv)
      (Real.rpow_nonneg (Nat.cast_nonneg n) (0.05 : ℝ))
    linarith only [hbudget.2, hbound, hE, herr]
  exact ⟨enough B₀ h₀, enough B₁ h₁⟩

end
end EG184.Sampling
