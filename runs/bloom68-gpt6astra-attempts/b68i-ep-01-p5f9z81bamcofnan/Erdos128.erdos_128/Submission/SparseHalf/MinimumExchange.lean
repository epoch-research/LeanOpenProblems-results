import Submission.SparseHalf.RemainingCase

/-!
# Global minimum-half exchange inequalities

These are necessary conditions on an actual globally minimizing fractional half,
not sufficient conditions for the sparse-half conjecture. In particular, the
residual-degree bounds used below concern the remaining red mass, not the
original red degrees.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

/-- An actual global minimizer, rather than a local exchange-stable selector. -/
def IsMinimumHalf (G : SimpleGraph V) (w s : V → ℝ) : Prop :=
  Half w s ∧ ∀ z : V → ℝ, Half w z → energy G s ≤ energy G z

lemma continuous_energy (G : SimpleGraph V) : Continuous (energy G) := by
  unfold energy bilin
  fun_prop

lemma continuous_mass : Continuous (mass (V := V)) := by
  unfold mass
  fun_prop

/-- A global minimum exists for every nonnegative capacity vector of mass one. -/
theorem exists_minimum_half (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hm : mass w = 1) :
    ∃ s : V → ℝ, IsMinimumHalf G w s := by
  let K : Set (V → ℝ) := Set.Icc (fun _ ↦ 0) w ∩ {x | mass x = 1/2}
  have hK : IsCompact K := isCompact_Icc.inter_right
    (isClosed_eq continuous_mass continuous_const)
  have hne : K.Nonempty := by
    refine ⟨fun v ↦ w v / 2, ?_⟩
    constructor
    · exact ⟨fun v ↦ div_nonneg (hw v) (by norm_num),
        fun v ↦ by dsimp; linarith [hw v]⟩
    · change mass (fun v ↦ w v / 2) = 1/2
      simp [mass, ← Finset.sum_div, show (∑ v, w v) = 1 from hm]
  obtain ⟨s, hs, hmin⟩ := hK.exists_isMinOn hne (continuous_energy G).continuousOn
  have hhalf : Half w s := ⟨fun v ↦ ⟨hs.1.1 v, hs.1.2 v⟩, hs.2⟩
  refine ⟨s, hhalf, ?_⟩
  intro z hz
  exact hmin ⟨⟨fun v ↦ (hz.1 v).1, fun v ↦ (hz.1 v).2⟩, hz.2⟩

/-- Pair-transfer rounding preserves global minimality. -/
theorem exists_extreme_minimum_half (G : SimpleGraph V) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hm : mass w = 1) :
    ∃ s : V → ℝ, IsMinimumHalf G w s ∧ (fractional w s).card ≤ 1 := by
  obtain ⟨x, hx⟩ := exists_minimum_half G w hw hm
  obtain ⟨s, hs, hsm, he, hf⟩ := round_all G w x hx.1.1
  refine ⟨s, ⟨⟨hs, hsm.trans hx.1.2⟩, ?_⟩, hf⟩
  intro z hz
  exact he.trans (hx.2 z hz)

/-- If an extreme selector has positive energy, at least one positive original
capacity is exhausted. Its residual therefore has strictly smaller support. -/
theorem extreme_positive_saturates (G : SimpleGraph V) (w s : V → ℝ)
    (hs : ∀ v, 0 ≤ s v ∧ s v ≤ w v)
    (hf : (fractional w s).card ≤ 1) (he : 0 < energy G s) :
    ∃ v, 0 < w v ∧ s v = w v := by
  classical
  by_contra hn
  push Not at hn
  have hmem (v : V) (hv : s v ≠ 0) : v ∈ fractional w s := by
    have hp : 0 < s v := lt_of_le_of_ne (hs v).1 (Ne.symm hv)
    have hwv : 0 < w v := hp.trans_le (hs v).2
    have hlt : s v < w v := lt_of_le_of_ne (hs v).2 (hn v hwv)
    simp [fractional, hp, hlt]
  have hi : G.IsIndepSet {v | s v ≠ 0} := by
    intro u hu v hv huv hadj
    exact huv (Finset.card_le_one.mp hf u (hmem u hu) v (hmem v hv))
  have hz := energy_independent G {v | s v ≠ 0} s hi (fun v hv ↦ hv)
  linarith


lemma mass_sub (x y : V → ℝ) :
    mass (fun v ↦ x v - y v) = mass x - mass y := by
  simp [mass, Finset.sum_sub_distrib]

lemma bilin_sub_left (G : SimpleGraph V) (x y z : V → ℝ) :
    bilin G (fun v ↦ x v - y v) z = bilin G x z - bilin G y z := by
  simp [bilin, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma half_exchange_feasible (w s r z : V → ℝ) (hs : Half w s)
    (hr : ∀ v, 0 ≤ r v ∧ r v ≤ s v)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v - s v)
    (hm : mass r = mass z) : Half w (fun v ↦ s v - r v + z v) := by
  constructor
  · intro v
    constructor <;> linarith [(hr v).1, (hr v).2, (hz v).1, (hz v).2]
  · change mass (fun v ↦ s v - r v + z v) = 1/2
    rw [mass_add, mass_sub, hm]
    have hms : mass s = 1/2 := hs.2
    linarith

lemma energy_exchange (G : SimpleGraph V) (s r z : V → ℝ) :
    energy G (fun v ↦ s v - r v + z v) =
      energy G s + energy G r + energy G z - bilin G s r +
        bilin G s z - bilin G r z := by
  rw [energy_add, energy_sub, bilin_sub_left]
  ring

/-- Exact finite-mass exchange condition; the cross term is retained. -/
theorem minimum_half_exchange (G : SimpleGraph V) (w s r z : V → ℝ)
    (hmin : IsMinimumHalf G w s)
    (hr : ∀ v, 0 ≤ r v ∧ r v ≤ s v)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v - s v)
    (hm : mass r = mass z) :
    bilin G s r ≤ energy G r + energy G z +
      bilin G s z - bilin G r z := by
  have h := hmin.2 _ (half_exchange_feasible w s r z hmin.1 hr hz hm)
  rw [energy_exchange] at h
  linarith

/-- For independently supported removal and refill, only the residual linear
cost remains. -/
theorem minimum_half_independent_exchange (G : SimpleGraph V) (w s r z : V → ℝ)
    (hmin : IsMinimumHalf G w s)
    (hr : ∀ v, 0 ≤ r v ∧ r v ≤ s v)
    (hz : ∀ v, 0 ≤ z v ∧ z v ≤ w v - s v)
    (hm : mass r = mass z) (her : energy G r = 0) (hez : energy G z = 0) :
    bilin G s r ≤ bilin G (fun v ↦ s v - r v) z := by
  have h := minimum_half_exchange G w s r z hmin hr hz hm
  rw [her, hez] at h
  rw [bilin_sub_left]
  linarith

lemma bilin_degree_ge (G : SimpleGraph V) {x y : V → ℝ} {c : ℝ}
    (hy : ∀ v, 0 ≤ y v) (h : ∀ v, y v ≠ 0 → c ≤ degree G x v) :
    c * mass y ≤ bilin G x y := by
  rw [bilin_symm, bilin_degree, mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hz : y v = 0
  · simp [hz]
  · nlinarith [mul_le_mul_of_nonneg_left (h v hz) (hy v)]

omit [Fintype V] in
lemma scale_subcapacity {x s : V → ℝ} {k : ℝ}
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ s v) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    ∀ v, 0 ≤ k*x v ∧ k*x v ≤ s v := by
  intro v
  exact ⟨mul_nonneg hk0 (hx v).1, by nlinarith [(hx v).1, (hx v).2]⟩

/-- Positive-mass bin packing. `P` is the removed incident energy, `C` the cost
of the blue refill into the remaining core, and `E` the removal/refill cross
energy. Both refill scalings used in the proof are explicitly feasible. -/
theorem positive_bin_exchange (G : SimpleGraph V) (w s x y : V → ℝ)
    (hmin : IsMinimumHalf G w s)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ s v)
    (hy : ∀ v, 0 ≤ y v ∧ y v ≤ w v - s v)
    (hex : energy G x = 0) (hey : energy G y = 0)
    (τ η : ℝ) (hgap : η < τ) (ht : 0 < mass x)
    (hP : τ * mass x ≤ bilin G s x)
    (hC : bilin G (fun v ↦ s v - x v) y ≤ η * mass y) :
    mass y < mass x ∧
      0 ≤ mass x * bilin G (fun v ↦ s v - x v) y - mass y * bilin G s x +
        (mass x - mass y) * bilin G x y ∧
      0 ≤ mass y * (mass x - mass y - τ + η) := by
  let t := mass x
  let m := mass y
  let P := bilin G s x
  let C := bilin G (fun v ↦ s v - x v) y
  let E := bilin G x y
  have ht0 : 0 < t := ht
  have hm0 : 0 ≤ m := mass_nonneg (fun v ↦ (hy v).1)
  have htm : m < t := by
    by_contra hn
    have htm' : t ≤ m := le_of_not_gt hn
    have hmpos : 0 < m := ht0.trans_le htm'
    let k := t/m
    have hk0 : 0 ≤ k := div_nonneg ht0.le hmpos.le
    have hk1 : k ≤ 1 := (div_le_one hmpos).mpr htm'
    have hkm : k*m = t := div_mul_cancel₀ _ (ne_of_gt hmpos)
    have hz := scale_subcapacity hy hk0 hk1
    have hmass : mass x = mass (fun v ↦ k*y v) := by
      rw [mass_smul]
      exact hkm.symm
    have hze : energy G (fun v ↦ k*y v) = 0 := by
      rw [energy_smul, hey, mul_zero]
    have hh := minimum_half_independent_exchange G w s x (fun v ↦ k*y v)
      hmin hx hz hmass hex hze
    rw [bilin_smul_right] at hh
    have hbound := mul_le_mul_of_nonneg_left hC hk0
    change k*C ≤ k*(η*m) at hbound
    change P ≤ k*C at hh
    have hbound' : k*C ≤ η*t := by
      calc
        k*C ≤ k*(η*m) := hbound
        _ = η*(k*m) := by ring
        _ = η*t := by rw [hkm]
    have hstrict : η*t < τ*t := mul_lt_mul_of_pos_right hgap ht0
    change τ*t ≤ P at hP
    linarith
  let k := m/t
  have hk0 : 0 ≤ k := div_nonneg hm0 ht0.le
  have hk1 : k ≤ 1 := (div_le_one ht0).mpr htm.le
  have hkt : k*t = m := div_mul_cancel₀ _ (ne_of_gt ht0)
  have hr := scale_subcapacity hx hk0 hk1
  have hmass : mass (fun v ↦ k*x v) = mass y := by rw [mass_smul]; exact hkt
  have hre : energy G (fun v ↦ k*x v) = 0 := by rw [energy_smul, hex, mul_zero]
  have hh := minimum_half_independent_exchange G w s (fun v ↦ k*x v) y
    hmin hr hy hmass hre hey
  rw [bilin_smul_right, bilin_sub_left, bilin_smul_left] at hh
  have hcid : bilin G s y = C + E := by dsimp [C, E]; rw [bilin_sub_left]; ring
  rw [hcid] at hh
  change k*P ≤ C+E-k*E at hh
  have hmul := mul_le_mul_of_nonneg_left hh ht0.le
  have hleft : t*(k*P) = m*P := by
    calc
      t*(k*P) = (k*t)*P := by ring
      _ = m*P := by rw [hkt]
  have hright : t*(C+E-k*E) = t*C+(t-m)*E := by
    calc
      t*(C+E-k*E) = t*C+t*E-(k*t)*E := by ring
      _ = t*C+(t-m)*E := by rw [hkt]; ring
  rw [hleft, hright] at hmul
  have hrange : 0 ≤ t*C - m*P + (t-m)*E := by linarith
  have hE : E ≤ t*m := bilin_le_mass_product G x y
    (fun v ↦ (hx v).1) (fun v ↦ (hy v).1)
  have h1 := mul_le_mul_of_nonneg_left hP hm0
  have h2 := mul_le_mul_of_nonneg_left hC ht0.le
  have h3 := mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr htm.le)
  have hprod : 0 ≤ t * (m * (t-m-τ+η)) := by nlinarith [hrange]
  have hp : 0 ≤ m*(t-m-τ+η) := (mul_nonneg_iff_of_pos_left ht0).mp hprod
  exact ⟨htm, hrange, hp⟩

/-- Graph-theoretic interface: high original-red degree and low residual-red
cost on independently supported selectors force both bin inequalities. -/
theorem independent_bin_packing (G : SimpleGraph V) (w s x y : V → ℝ)
    (hmin : IsMinimumHalf G w s)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ s v)
    (hy : ∀ v, 0 ≤ y v ∧ y v ≤ w v - s v)
    (I J : Set V) (hI : G.IsIndepSet I) (hJ : G.IsIndepSet J)
    (hxI : ∀ v, x v ≠ 0 → v ∈ I) (hyJ : ∀ v, y v ≠ 0 → v ∈ J)
    (τ η : ℝ) (hgap : η < τ) (ht : 0 < mass x)
    (hred : ∀ v, x v ≠ 0 → τ ≤ degree G s v)
    (hblue : ∀ v, y v ≠ 0 → degree G (fun u ↦ s u - x u) v ≤ η) :
    mass y < mass x ∧
      0 ≤ mass x * bilin G (fun v ↦ s v - x v) y - mass y * bilin G s x +
        (mass x - mass y) * bilin G x y ∧
      0 ≤ mass y * (mass x - mass y - τ + η) := by
  exact positive_bin_exchange G w s x y hmin hx hy
    (energy_independent G I x hI hxI) (energy_independent G J y hJ hyJ)
    τ η hgap ht (bilin_degree_ge G (fun v ↦ (hx v).1) hred)
    (bilin_degree_le G (fun v ↦ (hy v).1) hblue)

lemma energy_unit (G : SimpleGraph V) (u : V) : energy G (unit u) = 0 := by
  rw [energy, bilin_unit]
  simp [coeff]

/-- First-order ordering derived from feasible positive-mass exchanges. -/
theorem minimum_half_degree_order (G : SimpleGraph V) (w s : V → ℝ)
    (hmin : IsMinimumHalf G w s) (u v : V)
    (hu : 0 < s u) (hv : s v < w v) :
    degree G s u ≤ degree G s v := by
  classical
  let ε := min (s u) (w v-s v)
  have hε : 0 < ε := lt_min hu (by linarith)
  have hεu : ε ≤ s u := min_le_left _ _
  have hεv : ε ≤ w v-s v := min_le_right _ _
  let r := fun a ↦ ε * unit u a
  let z := fun a ↦ ε * unit v a
  have hr : ∀ a, 0 ≤ r a ∧ r a ≤ s a := by
    intro a
    by_cases ha : a = u
    · subst a
      simpa [r, unit] using And.intro hε.le hεu
    · simp [r, unit, ha, (hmin.1.1 a).1]
  have hz : ∀ a, 0 ≤ z a ∧ z a ≤ w a-s a := by
    intro a
    by_cases ha : a = v
    · subst a
      simpa [z, unit] using And.intro hε.le hεv
    · simp [z, unit, ha, sub_nonneg.mpr (hmin.1.1 a).2]
  have hm : mass r = mass z := by
    dsimp [r, z]
    rw [mass_smul, mass_smul, mass_unit, mass_unit]
  have her : energy G r = 0 := by dsimp [r]; rw [energy_smul, energy_unit, mul_zero]
  have hez : energy G z = 0 := by dsimp [z]; rw [energy_smul, energy_unit, mul_zero]
  have hh := minimum_half_exchange G w s r z hmin hr hz hm
  rw [her, hez] at hh
  have he := bilin_nonneg G (fun a ↦ (hr a).1) (fun a ↦ (hz a).1)
  have hh' : bilin G s r ≤ bilin G s z := by linarith
  dsimp [r, z] at hh'
  rw [bilin_smul_right, bilin_smul_right, bilin_unit_right, bilin_unit_right] at hh'
  exact (mul_le_mul_iff_right₀ hε).mp (by simpa [mul_comm] using hh')

lemma positive_energy_has_edge (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (he : 0 < energy G x) :
    ∃ u v, G.Adj u v ∧ 0 < x u ∧ 0 < x v := by
  by_contra h
  push Not at h
  have hi : G.IsIndepSet {v | x v ≠ 0} := by
    intro u hu v hv _ huv
    have hxu : 0 < x u := lt_of_le_of_ne (hx u) (Ne.symm hu)
    have hxv : 0 < x v := lt_of_le_of_ne (hx v) (Ne.symm hv)
    exact (not_lt_of_ge (h u v huv hxu)) hxv
  have hz := energy_independent G {v | x v ≠ 0} x hi (fun v hv ↦ hv)
  linarith

/-- A genuine minimum half of positive energy has a separating threshold.
Triangle-freeness bounds it above by one quarter; the energy bounds it below. -/
theorem minimum_half_threshold (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w s : V → ℝ) (hm : mass w = 1) (hmin : IsMinimumHalf G w s)
    (he : 0 < energy G s) :
    ∃ ell : ℝ, (∀ v, 0 < s v → degree G s v ≤ ell) ∧
      (∀ v, s v < w v → ell ≤ degree G s v) ∧
      4 * energy G s ≤ ell ∧ ell ≤ 1/4 := by
  classical
  have hms : mass s = 1/2 := hmin.1.2
  have hpos : ∃ v, 0 < s v := by
    by_contra hn
    push Not at hn
    have hh : mass s ≤ 0 := by
      calc
        mass s ≤ mass (fun _ : V ↦ 0) := mass_mono hn
        _ = 0 := by simp [mass]
    linarith
  let A := univ.filter (fun v ↦ 0 < s v)
  have hA : A.Nonempty := by
    obtain ⟨v, hv⟩ := hpos
    exact ⟨v, by simp [A, hv]⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image A (degree G s) hA
  have hu0 : 0 < s u := (Finset.mem_filter.mp hu).2
  let ell := degree G s u
  have hred : ∀ v, 0 < s v → degree G s v ≤ ell := by
    intro v hv
    exact hmax v (by simp [A, hv])
  have hblue : ∀ v, s v < w v → ell ≤ degree G s v := by
    intro v hv
    exact minimum_half_degree_order G w s hmin u v hu0 hv
  have hB := bilin_degree_le G (fun v ↦ (hmin.1.1 v).1)
    (fun v hv ↦ hred v (lt_of_le_of_ne (hmin.1.1 v).1 (Ne.symm hv)))
  change bilin G s s ≤ ell * mass s at hB
  rw [hms] at hB
  have hlow : 4 * energy G s ≤ ell := by unfold energy; linarith
  let b := fun v ↦ w v-s v
  have hb0 : ∀ v, 0 ≤ b v := fun v ↦ sub_nonneg.mpr (hmin.1.1 v).2
  have hbm : mass b = 1/2 := by dsimp [b]; rw [mass_sub, hm, hms]; norm_num
  have hb : Half w b := ⟨fun v ↦ ⟨hb0 v, by dsimp [b]; linarith [(hmin.1.1 v).1]⟩, hbm⟩
  have hbe : 0 < energy G b := he.trans_le (hmin.2 b hb)
  obtain ⟨a, z, haz, ha, hz⟩ := positive_energy_has_edge G b hb0 hbe
  have hla : ell ≤ degree G s a := hblue a (by dsimp [b] at ha; linarith)
  have hlz : ell ≤ degree G s z := hblue z (by dsimp [b] at hz; linarith)
  have hh := adjacent_degrees_le G hG (fun v ↦ (hmin.1.1 v).1) haz
  rw [hms] at hh
  exact ⟨ell, hred, hblue, hlow, by linarith⟩

/-- A recursive sparse half in a blue subcapacity gives a rigorous refill bound.
The child existence premise is explicit: this lemma does not assume the
unrestricted conjecture without stating it. -/
theorem recursive_refill_bound (G : SimpleGraph V) (w s x v : V → ℝ)
    (hmin : IsMinimumHalf G w s)
    (hx : ∀ a, 0 ≤ x a ∧ x a ≤ s a) (hex : energy G x = 0)
    (hv : ∀ a, 0 ≤ v a ∧ v a ≤ w a-s a)
    (ht : 0 < mass x) (hsize : 2*mass x ≤ mass v)
    (c η : ℝ)
    (hdeg : ∀ a, v a ≠ 0 → degree G (fun b ↦ s b-x b) a ≤ η)
    (hchild : ∃ y : V → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ v a) ∧
      mass y = mass v/2 ∧ energy G y ≤ c*(mass v)^2) :
    bilin G s x ≤ 4*c*(mass x)^2 + η*mass x := by
  obtain ⟨y, hy, hym, hye⟩ := hchild
  have hvpos : 0 < mass v := by linarith
  let k := 2*mass x/mass v
  have hk0 : 0 ≤ k := div_nonneg (by linarith) hvpos.le
  have hk1 : k ≤ 1 := (div_le_one hvpos).mpr hsize
  have hkv : k*mass v = 2*mass x := div_mul_cancel₀ _ (ne_of_gt hvpos)
  let z := fun a ↦ k*y a
  have hzv : ∀ a, 0 ≤ z a ∧ z a ≤ v a := scale_subcapacity hy hk0 hk1
  have hz : ∀ a, 0 ≤ z a ∧ z a ≤ w a-s a :=
    fun a ↦ ⟨(hzv a).1, (hzv a).2.trans (hv a).2⟩
  have hzm : mass z = mass x := by
    dsimp [z]
    rw [mass_smul, hym]
    linarith
  have hze : energy G z ≤ 4*c*(mass x)^2 := by
    dsimp [z]
    rw [energy_smul]
    calc
      k^2 * energy G y ≤ k^2*(c*(mass v)^2) :=
        mul_le_mul_of_nonneg_left hye (sq_nonneg k)
      _ = c*(k*mass v)^2 := by ring
      _ = 4*c*(mass x)^2 := by rw [hkv]; ring
  have hzc := support_degree_bound G (fun a ↦ s a-x a) v z η
    (fun a ↦ (hzv a).1) (fun a ↦ (hzv a).2) hdeg
  rw [hzm] at hzc
  have hh := minimum_half_exchange G w s x z hmin hx hz hzm.symm
  rw [hex] at hh
  rw [bilin_sub_left] at hzc
  linarith

/-- At the conjectured inductive constant, a strict residual-degree gap forces
the blue low-cost bin to have mass strictly less than twice the removal mass.
No strict claim is made at the equality boundary of the gap. -/
theorem recursive_bin_mass_lt (G : SimpleGraph V) (w s x v : V → ℝ)
    (hmin : IsMinimumHalf G w s)
    (hx : ∀ a, 0 ≤ x a ∧ x a ≤ s a) (hex : energy G x = 0)
    (hv : ∀ a, 0 ≤ v a ∧ v a ≤ w a-s a) (ht : 0 < mass x)
    (τ η : ℝ) (hgap : η+(2:ℝ)/25*mass x < τ)
    (hP : τ*mass x ≤ bilin G s x)
    (hdeg : ∀ a, v a ≠ 0 → degree G (fun b ↦ s b-x b) a ≤ η)
    (hchild : ∃ y : V → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ v a) ∧
      mass y = mass v/2 ∧ energy G y ≤ (mass v)^2/50) :
    mass v < 2*mass x := by
  by_contra hn
  have hsize : 2*mass x ≤ mass v := le_of_not_gt hn
  have hc : ∃ y : V → ℝ, (∀ a, 0 ≤ y a ∧ y a ≤ v a) ∧
      mass y = mass v/2 ∧ energy G y ≤ (1/50:ℝ)*(mass v)^2 := by
    simpa [div_eq_mul_inv, mul_comm] using hchild
  have hh := recursive_refill_bound G w s x v hmin hx hex hv ht hsize
    (1/50) η hdeg hc
  have hstrict := mul_lt_mul_of_pos_right hgap ht
  nlinarith

end SparseHalf
