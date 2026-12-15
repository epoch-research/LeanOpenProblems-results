import Submission.CollisionFour
import Mathlib

/-! Counting three-root collision supports. -/
namespace Erdos773ThreeCounting

open Finset Erdos773Alteration Erdos773Triangles

/-- Positive Pythagorean triples admit positive Euclidean parameters.
We only record the hypotenuse and the even leg, which suffice to recover the
unordered pair of legs. -/
theorem pythagorean_parameters {u v b : ℤ} (hv : 0 < v) (huv : v < u)
    (hb : 0 < b) (hp : PythagoreanTriple u v b) :
    ∃ k m n : ℕ, 0 < k ∧ 0 < n ∧ n ≤ m ∧
      b = ((k * (m ^ 2 + n ^ 2) : ℕ) : ℤ) ∧
      (u = ((2 * k * m * n : ℕ) : ℤ) ∨ v = ((2 * k * m * n : ℕ) : ℤ)) := by
  obtain ⟨k, m, n, hleg, hhyp⟩ := PythagoreanTriple.classification.mp hp
  let K := k.natAbs
  let M := max m.natAbs n.natAbs
  let n0 := min m.natAbs n.natAbs
  have hsum : M ^ 2 + n0 ^ 2 = m.natAbs ^ 2 + n.natAbs ^ 2 := by
    dsimp [M, n0]
    rcases le_total m.natAbs n.natAbs with h | h
    · simp [max_eq_right h, min_eq_left h, add_comm]
    · simp [max_eq_left h, min_eq_right h]
  have hprod : M * n0 = m.natAbs * n.natAbs := by
    dsimp [M, n0]
    rcases le_total m.natAbs n.natAbs with h | h
    · simp [max_eq_right h, min_eq_left h, mul_comm]
    · simp [max_eq_left h, min_eq_right h]
  have hS : ((M ^ 2 + n0 ^ 2 : ℕ) : ℤ) = m ^ 2 + n ^ 2 := by
    rw [hsum]
    push_cast
    simp only [sq_abs]
  have hT : ((2 * K * M * n0 : ℕ) : ℤ) = |k * (2 * m * n)| := by
    have hp' : 2 * K * M * n0 = 2 * K * (M * n0) := by ring
    rw [hp', hprod]
    push_cast
    dsimp [K]
    simp only [Int.natCast_natAbs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    ring
  have hSnonneg : 0 ≤ m ^ 2 + n ^ 2 := by positivity
  have hbabs : b = |k| * (m ^ 2 + n ^ 2) := by
    rcases hhyp with h | h
    · have hh := congrArg abs h
      simpa only [abs_of_pos hb, abs_mul, abs_of_nonneg hSnonneg] using hh
    · have hh := congrArg abs h
      simpa only [abs_of_pos hb, abs_neg, abs_mul, abs_of_nonneg hSnonneg] using hh
  have hbvalue : b = ((K * (M ^ 2 + n0 ^ 2) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hS]
    dsimp [K]
    rw [Int.natCast_natAbs]
    exact hbabs
  have hlegvalue : u = ((2 * K * M * n0 : ℕ) : ℤ) ∨
      v = ((2 * K * M * n0 : ℕ) : ℤ) := by
    rcases hleg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      have hh := congrArg abs h2
      rw [abs_of_pos hv, ← hT] at hh
      exact hh
    · left
      have hh := congrArg abs h1
      rw [abs_of_pos (by omega : 0 < u), ← hT] at hh
      exact hh
  have hTpos : 0 < 2 * K * M * n0 := by
    have hh : (0 : ℤ) < ((2 * K * M * n0 : ℕ) : ℤ) := by
      rcases hlegvalue with h | h <;> omega
    exact_mod_cast hh
  have hK : 0 < K := by
    by_contra hn
    have h0 : K = 0 := by omega
    simp [h0] at hTpos
  have hn : 0 < n0 := Nat.pos_of_mul_pos_left hTpos
  have hnM : n0 ≤ M := le_trans (min_le_left _ _) (le_max_left _ _)
  exact ⟨K, M, n0, hK, hn, hnM, hbvalue, hlegvalue⟩

structure Tri (N : ℕ) where
  a : Fin N
  b : Fin N
  c : Fin N
  deriving DecidableEq

def Tri.Good {N : ℕ} (e : Finset (Fin N)) (q : Tri N) : Prop :=
  q.a ∈ e ∧ q.b ∈ e ∧ q.c ∈ e ∧ q.a < q.b ∧ q.b < q.c ∧
    squareVal N q.a + squareVal N q.c = 2 * squareVal N q.b

/-- Sort any three-root collision support into its unique AP order. -/
theorem exists_good (N : ℕ) (e : Finset (Fin N)) (he : e ∈ collision3 (squareVal N)) :
    ∃ q : Tri N, q.Good e := by
  classical
  unfold collision3 at he
  simp only [Finset.mem_filter] at he
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, heq⟩ := he.2
  have hmono := Erdos773FourCounting.squareVal_strictMono N
  rcases lt_or_gt_of_ne hbc with hbc' | hcb'
  · have hba : b < a := by
      by_contra hn
      have hle : a ≤ b := le_of_not_gt hn
      have hval := hmono.monotone hle
      have hval' := hmono hbc'
      omega
    have hac' : a < c := by
      by_contra hn
      have hle : c ≤ a := le_of_not_gt hn
      have hval := hmono.monotone hle
      have hval' := hmono hbc'
      omega
    refine ⟨⟨b, a, c⟩, hb, ha, hc, hba, hac', ?_⟩
    change squareVal N b + squareVal N c = 2 * squareVal N a
    omega
  · have hca : c < a := by
      by_contra hn
      have hle : a ≤ c := le_of_not_gt hn
      have hval := hmono.monotone hle
      have hval' := hmono hcb'
      omega
    have hab' : a < b := by
      by_contra hn
      have hle : b ≤ a := le_of_not_gt hn
      have hval := hmono.monotone hle
      have hval' := hmono hcb'
      omega
    refine ⟨⟨c, a, b⟩, hc, ha, hb, hca, hab', ?_⟩
    change squareVal N c + squareVal N b = 2 * squareVal N a
    omega

/-- A sorted collision triple is exactly its three-element edge. -/
theorem good_support_eq {N : ℕ} {e : Finset (Fin N)}
    (he : e ∈ collision3 (squareVal N)) (q : Tri N) (hq : q.Good e) :
    e = {q.a, q.b, q.c} := by
  have hcard : e.card = 3 := collision3_uniform _ e he
  have hsub : ({q.a, q.b, q.c} : Finset (Fin N)) ⊆ e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hq.1
    · exact hq.2.1
    · exact hq.2.2.1
  have h4 : ({q.a, q.b, q.c} : Finset (Fin N)).card = 3 :=
    Finset.card_eq_three.mpr ⟨q.a, q.b, q.c, ne_of_lt hq.2.2.2.1,
      ne_of_lt (lt_trans hq.2.2.2.1 hq.2.2.2.2.1), ne_of_lt hq.2.2.2.2.1, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

structure Parameters where
  k : ℕ
  m : ℕ
  n : ℕ
  deriving DecidableEq

/-- The encoded hypotenuse and even leg recover the ordered positive legs. -/
def Parameters.GoodFor {N : ℕ} (p : Parameters) (q : Tri N) : Prop :=
  ∃ u v : ℤ, 0 < v ∧ v < u ∧
    ((q.a.val + 1 : ℕ) : ℤ) = u - v ∧ ((q.c.val + 1 : ℕ) : ℤ) = u + v ∧
    PythagoreanTriple u v ((q.b.val + 1 : ℕ) : ℤ) ∧
    0 < p.k ∧ 0 < p.n ∧ p.n ≤ p.m ∧
    ((q.b.val + 1 : ℕ) : ℤ) = ((p.k * (p.m ^ 2 + p.n ^ 2) : ℕ) : ℤ) ∧
    (u = ((2 * p.k * p.m * p.n : ℕ) : ℤ) ∨
      v = ((2 * p.k * p.m * p.n : ℕ) : ℤ))

/-- A sorted three-root collision admits Euclidean parameters. -/
theorem exists_good_parameters {N : ℕ} {e : Finset (Fin N)} (q : Tri N) (hq : q.Good e) :
    ∃ p : Parameters, p.GoodFor q := by
  have hn := hq.2.2.2.2.2
  dsimp [squareVal] at hn
  have hz : ((q.a.val + 1 : ℕ) : ℤ) ^ 2 + ((q.c.val + 1 : ℕ) : ℤ) ^ 2 =
      2 * ((q.b.val + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hn
  have ha : (0 : ℤ) < ((q.a.val + 1 : ℕ) : ℤ) := by positivity
  have hb : (0 : ℤ) < ((q.b.val + 1 : ℕ) : ℤ) := by positivity
  have hac : ((q.a.val + 1 : ℕ) : ℤ) < ((q.c.val + 1 : ℕ) : ℤ) := by
    have hlt : q.a.val < q.c.val := lt_trans hq.2.2.2.1 hq.2.2.2.2.1
    exact_mod_cast (show q.a.val + 1 < q.c.val + 1 by omega)
  obtain ⟨u, v, hv, huv, haeq, hceq, hpy⟩ :=
    square_ap_to_pythagorean _ _ _ ha hac hz
  obtain ⟨k, m, n, hk, hn, hnm, hbpar, hleg⟩ :=
    pythagorean_parameters hv huv hb hpy
  exact ⟨⟨k,m,n⟩, u, v, hv, huv, haeq, hceq, hpy, hk, hn, hnm, hbpar, hleg⟩

/-- Ordered positive legs are uniquely determined by the hypotenuse and either leg. -/
theorem ordered_legs_unique {u v u' v' t : ℤ}
    (hv : 0 < v) (huv : v < u) (hv' : 0 < v') (huv' : v' < u')
    (hsq : u ^ 2 + v ^ 2 = u' ^ 2 + v' ^ 2)
    (ht : u = t ∨ v = t) (ht' : u' = t ∨ v' = t) : u = u' ∧ v = v' := by
  have hu : 0 ≤ u := by omega
  have hu' : 0 ≤ u' := by omega
  rcases ht with h | h <;> rcases ht' with h' | h'
  · have he : u = u' := by omega
    have hv2 : v ^ 2 = v' ^ 2 := by rw [he] at hsq; linarith
    exact ⟨he, (sq_eq_sq₀ hv.le hv'.le).mp hv2⟩
  · have he : u = v' := by omega
    have hv2 : v ^ 2 = u' ^ 2 := by rw [he] at hsq; linarith
    have he' := (sq_eq_sq₀ hv.le hu').mp hv2
    omega
  · have he : v = u' := by omega
    have hu2 : u ^ 2 = v' ^ 2 := by rw [he] at hsq; linarith
    have he' := (sq_eq_sq₀ hu hv'.le).mp hu2
    omega
  · have he : v = v' := by omega
    have hu2 : u ^ 2 = u' ^ 2 := by rw [he] at hsq; linarith
    exact ⟨(sq_eq_sq₀ hu hu').mp hu2, he⟩

/-- One parameter tuple can encode at most one ordered root triple. -/
theorem good_parameters_injective {N : ℕ} {p : Parameters} {q q' : Tri N}
    (hq : p.GoodFor q) (hq' : p.GoodFor q') : q = q' := by
  obtain ⟨u, v, hv, huv, ha, hc, hpy, hk, hn, hnm, hb, hleg⟩ := hq
  obtain ⟨u', v', hv', huv', ha', hc', hpy', hk', hn', hnm', hb', hleg'⟩ := hq'
  have hbs : ((q.b.val + 1 : ℕ) : ℤ) = ((q'.b.val + 1 : ℕ) : ℤ) := by omega
  have hsq : u ^ 2 + v ^ 2 = u' ^ 2 + v' ^ 2 := by
    unfold PythagoreanTriple at hpy hpy'
    rw [hbs] at hpy
    nlinarith
  obtain ⟨hu, hvv⟩ := ordered_legs_unique hv huv hv' huv' hsq hleg hleg'
  have heqa : q.a = q'.a := by apply Fin.ext; omega
  have heqb : q.b = q'.b := by apply Fin.ext; omega
  have heqc : q.c = q'.c := by apply Fin.ext; omega
  cases q; cases q'
  simp_all

/-- A parameter box indexed by the larger Euclidean parameter. -/
def parameterBox (N m : ℕ) : Finset Parameters :=
  ((Icc 1 (N / m ^ 2)).product (Icc 1 m)).image
    (fun z => ⟨z.1, m, z.2⟩)

def parameterBoxes (N : ℕ) : Finset Parameters :=
  (Icc 1 N).biUnion (parameterBox N)

/-- Every admissible parameter tuple of a triple of roots up to `N` lies in a box. -/
theorem good_parameters_mem {N : ℕ} {q : Tri N} {p : Parameters} (hp : p.GoodFor q) :
    p ∈ parameterBoxes N := by
  obtain ⟨u, v, hv, huv, ha, hc, hpy, hk, hn, hnm, hb, hleg⟩ := hp
  have hm : 0 < p.m := lt_of_lt_of_le hn hnm
  have hb_eq : q.b.val + 1 = p.k * (p.m ^ 2 + p.n ^ 2) := by exact_mod_cast hb
  have hbN : q.b.val + 1 ≤ N := by have := q.b.isLt; omega
  have hsum : p.m ^ 2 ≤ p.m ^ 2 + p.n ^ 2 := by omega
  have hmul := Nat.mul_le_mul_left p.k hsum
  have hkm : p.k * p.m ^ 2 ≤ N := by omega
  have hm2 : p.m ^ 2 ≤ N := by
    have hh := Nat.le_mul_of_pos_left (p.m ^ 2) hk
    exact hh.trans hkm
  have hmle : p.m ≤ p.m ^ 2 := by
    have hh := Nat.le_mul_of_pos_right p.m hm
    simpa only [pow_two] using hh
  have hmN : p.m ≤ N := hmle.trans hm2
  have hkN : p.k ≤ N / p.m ^ 2 := (Nat.le_div_iff_mul_le (pow_pos hm 2)).2 hkm
  unfold parameterBoxes
  apply mem_biUnion.mpr
  refine ⟨p.m, mem_Icc.mpr ⟨Nat.succ_le_of_lt hm, hmN⟩, ?_⟩
  unfold parameterBox
  apply mem_image.mpr
  refine ⟨(p.k, p.n), ?_, ?_⟩
  · apply mem_product.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt hk, hkN⟩,
      mem_Icc.mpr ⟨Nat.succ_le_of_lt hn, hnm⟩⟩
  · cases p; rfl

/-- At most `m * floor(N/m²)` parameter choices occur in a box. -/
theorem parameterBox_card_le (N m : ℕ) :
    (parameterBox N m).card ≤ (N / m ^ 2) * m := by
  have hpr : ((Icc 1 (N / m ^ 2)).product (Icc 1 m)).card = (N / m ^ 2) * m := by
    rw [Finset.product_eq_sprod, card_product]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
  calc
    (parameterBox N m).card ≤ ((Icc 1 (N / m ^ 2)).product (Icc 1 m)).card := card_image_le
    _ = (N / m ^ 2) * m := hpr

/-- The three-collision supports inject into the Euclidean parameter boxes. -/
theorem collision3_card_le_boxes (N : ℕ) :
    (collision3 (squareVal N)).card ≤ (parameterBoxes N).card := by
  classical
  let H := collision3 (squareVal N)
  let getQ (e : {e // e ∈ H}) : Tri N := Classical.choose (exists_good N e.val e.property)
  have hQ (e : {e // e ∈ H}) : (getQ e).Good e.val :=
    Classical.choose_spec (exists_good N e.val e.property)
  let getP (e : {e // e ∈ H}) : Parameters :=
    Classical.choose (exists_good_parameters (getQ e) (hQ e))
  have hP (e : {e // e ∈ H}) : (getP e).GoodFor (getQ e) :=
    Classical.choose_spec (exists_good_parameters (getQ e) (hQ e))
  have hmap : Set.MapsTo getP (H.attach : Set {e // e ∈ H}) (parameterBoxes N : Set _) := by
    intro e he
    exact good_parameters_mem (hP e)
  have hinj : Function.Injective getP := by
    intro e e' heq
    have hp' : (getP e).GoodFor (getQ e') := by rw [heq]; exact hP e'
    have hqe : getQ e = getQ e' := good_parameters_injective (hP e) hp'
    apply Subtype.ext
    calc
      e.val = {(getQ e).a, (getQ e).b, (getQ e).c} := good_support_eq e.property (getQ e) (hQ e)
      _ = {(getQ e').a, (getQ e').b, (getQ e').c} := by rw [hqe]
      _ = e'.val := (good_support_eq e'.property (getQ e') (hQ e')).symm
  have hbound := card_le_card_of_injOn getP hmap hinj.injOn
  simpa only [card_attach] using hbound

/-- Each parameter box costs at most `N/m`. -/
theorem parameterBox_card_le_real (N m : ℕ) (hm : 0 < m) :
    ((parameterBox N m).card : ℝ) ≤ (N : ℝ) * (m : ℝ)⁻¹ := by
  have hc : ((parameterBox N m).card : ℝ) ≤ (((N / m ^ 2) * m : ℕ) : ℝ) := by
    exact_mod_cast parameterBox_card_le N m
  have hd : ((N / m ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) ^ 2 := by
    have hd0 := Nat.cast_div_le (m := N) (n := m ^ 2) (α := ℝ)
    have hpcast : ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by norm_cast
    rw [hpcast] at hd0
    exact hd0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  calc
    ((parameterBox N m).card : ℝ) ≤ ((N / m ^ 2 : ℕ) : ℝ) * (m : ℝ) := by
      simpa only [Nat.cast_mul] using hc
    _ ≤ ((N : ℝ) / (m : ℝ) ^ 2) * (m : ℝ) := by gcongr
    _ = (N : ℝ) * (m : ℝ)⁻¹ := by field_simp

/-- Three-root collision supports are at most `N H_N`. -/
theorem collision3_card_le_harmonic (N : ℕ) :
    ((collision3 (squareVal N)).card : ℝ) ≤ (N : ℝ) * (harmonic N : ℝ) := by
  have hnat : (collision3 (squareVal N)).card ≤
      ∑ m ∈ Icc 1 N, (parameterBox N m).card := by
    calc
      _ ≤ (parameterBoxes N).card := collision3_card_le_boxes N
      _ ≤ ∑ m ∈ Icc 1 N, (parameterBox N m).card := card_biUnion_le
  have hr : ((collision3 (squareVal N)).card : ℝ) ≤
      ((∑ m ∈ Icc 1 N, (parameterBox N m).card : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ((parameterBox N m).card : ℝ) := by
      simpa only [Nat.cast_sum] using hr
    _ ≤ ∑ m ∈ Icc 1 N, (N : ℝ) * (m : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      have hm' : 0 < m := by have := (mem_Icc.mp hm).1; omega
      exact parameterBox_card_le_real N m hm'
    _ = (N : ℝ) * (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]

/-- Exact bit-length form of the three-root collision count. -/
theorem collision3_card_bound (N : ℕ) (hN : 0 < N) :
    (collision3 (squareVal N)).card ≤ N * (1 + Nat.log 2 N) := by
  have hh := Erdos773Harmonic.harmonic_le_bitlength N hN
  have hc := collision3_card_le_harmonic N
  have hr : ((collision3 (squareVal N)).card : ℝ) ≤
      (N : ℝ) * ((1 + Nat.log 2 N : ℕ) : ℝ) := by
    calc
      _ ≤ (N : ℝ) * (harmonic N : ℝ) := hc
      _ ≤ (N : ℝ) * ((1 + Nat.log 2 N : ℕ) : ℝ) := by gcongr
  exact_mod_cast hr

/-- An explicit finite Sidon bound valid for any suitable cube-root parameter. -/
theorem square_exact_bound (N q : ℕ) (hN : 0 < N) (hq : 0 < q)
    (hc : N * (1 + Nat.log 2 N) ≤ q ^ 3) :
    7 * N ≤ 32 * q * Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
  let L := 1 + Nat.log 2 N
  have hL : L ≤ N := Erdos773Harmonic.bitlength_le_self N hN
  obtain ⟨I, hI3, hI4, hsize⟩ := alteration_exact_bound N L q hL hq hc
    (collision3 (squareVal N)) (collision4 (squareVal N))
    (collision3_uniform _) (collision4_uniform _)
    (collision3_card_bound N hN) (Erdos773FourCounting.collision4_card_bound N hN)
  let U := I.image (squareVal N)
  have hsid : IsSidon (U : Set ℕ) := avoiding_collisions_sidon (squareVal N) I hI3 hI4
  have hsub : U ⊆ Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N) := by
    apply Finset.image_subset_iff.mpr
    intro i hi
    exact squareVal_mem N i
  have hcard : U.card = I.card := Finset.card_image_of_injective I (squareVal_injective N)
  have hmax : U.card ≤ Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hsid⟩
  have hmax' : I.card ≤ Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by omega
  exact hsize.trans (Nat.mul_le_mul_left (32 * q) hmax')

/-- The exact estimate using the ordinary ceiling cube root. -/
theorem square_exact_ceil_cube (N : ℕ) (hN : 0 < N) :
    7 * N ≤ 32 * (ceilCube (N * (1 + Nat.log 2 N))) * Finset.maxSidonSubsetCard
      (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) := by
  have hpos : 0 < N * (1 + Nat.log 2 N) := by positivity
  exact square_exact_bound N _ hN (ceilCube_pos _ hpos) (le_ceilCube_cubed _)

/-- An unconditional power-log lower bound for Sidon subsets of the squares. -/
theorem square_sidon_power_log :
    ∀ᶠ N : ℕ in Filter.atTop,
      (7 / 128 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) /
        (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) ≤
      (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  apply Erdos773Asymptotics.exact_quantitative_to_power_log
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  refine ⟨ceilCube (N * (1 + Nat.log 2 N)), ceilCube_le _, ?_⟩
  exact square_exact_ceil_cube N (by omega)

/-- Direct, unconditional partial resolution of Erdős 773 for `epsilon > 1/3`. -/
theorem erdos_773_gt_one_third :
    ∀ ε : ℝ, (1 / 3 : ℝ) < ε → ∀ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (1 - ε) ≤
        (Finset.maxSidonSubsetCard
          (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  exact Erdos773Asymptotics.erdos_773_of_power_log_bound (1 / 3) (7 / 128)
    (by norm_num) square_sidon_power_log

/-- The integer ceiling cube root is at most twice the real cube root of a positive integer. -/
theorem ceilCube_le_two_rpow (n : ℕ) (hn : 0 < n) :
    (ceilCube n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  let r := Nat.nthRoot 3 n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hroot1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow hn1 (by norm_num)
  have hrpow : (r : ℝ) ^ 3 ≤ (n : ℝ) := by
    have hnat : r ^ 3 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
    exact_mod_cast hnat
  have hrle : (r : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [one_div]
    apply (Real.le_rpow_inv_iff_of_pos (by positivity : (0 : ℝ) ≤ r)
      hn0 (by norm_num : (0 : ℝ) < 3)).mpr
    rw [show (r : ℝ) ^ (3 : ℝ) = (r : ℝ) ^ (3 : ℕ) by
      exact Real.rpow_natCast (r : ℝ) 3]
    exact hrpow
  have hq : (ceilCube n : ℝ) ≤ (r : ℝ) + 1 := by
    have hn' : ceilCube n ≤ r + 1 := ceilCube_le n
    exact_mod_cast hn'
  linarith

/-- The exact all-`N` power/bit-length form of the quantitative lower bound. -/
theorem square_sidon_power_bitlength (N : ℕ) (hN : 0 < N) :
    (7 / 64 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) /
        ((1 + Nat.log 2 N : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
  let L : ℕ := 1 + Nat.log 2 N
  let q : ℕ := ceilCube (N * L)
  let F : ℕ := Finset.maxSidonSubsetCard
    (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N))
  let x : ℝ := N
  let y : ℝ := L
  let R : ℝ := x ^ (1 / 3 : ℝ)
  let T : ℝ := y ^ (1 / 3 : ℝ)
  have hx0 : 0 < x := by dsimp [x]; exact_mod_cast hN
  have hy0 : 0 < y := by dsimp [y, L]; positivity
  have hRpos : 0 < R := Real.rpow_pos_of_pos hx0 _
  have hTpos : 0 < T := Real.rpow_pos_of_pos hy0 _
  have hNL : 0 < N * L := by dsimp [L]; positivity
  have hqroot : (q : ℝ) ≤ 2 * (x * y) ^ (1 / 3 : ℝ) := by
    have h := ceilCube_le_two_rpow (N * L) hNL
    simpa only [Nat.cast_mul] using h
  have hqbound : (q : ℝ) ≤ 2 * R * T := by
    rw [Real.mul_rpow hx0.le hy0.le] at hqroot
    dsimp only [R, T]
    nlinarith
  have hcount : (7 : ℝ) * x ≤ 32 * q * F := by
    dsimp [x, q, L, F]
    exact_mod_cast square_exact_ceil_cube N hN
  have hbig : (7 : ℝ) * x ≤ 64 * R * T * F := by
    calc
      (7 : ℝ) * x ≤ 32 * q * F := hcount
      _ ≤ 32 * (2 * R * T) * F := by gcongr
      _ = 64 * R * T * F := by ring
  have hxpow : x = R * x ^ (2 / 3 : ℝ) := by
    dsimp only [R]
    rw [← Real.rpow_add hx0, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
  have hcancel : R * (7 * x ^ (2 / 3 : ℝ)) ≤ R * (64 * T * F) := by
    rw [hxpow] at hbig
    nlinarith
  have hbound : 7 * x ^ (2 / 3 : ℝ) ≤ 64 * T * F :=
    le_of_mul_le_mul_left hcancel hRpos
  change (7 / 64 : ℝ) * x ^ (2 / 3 : ℝ) / T ≤ F
  apply (div_le_iff₀ hTpos).mpr
  nlinarith


end Erdos773ThreeCounting
