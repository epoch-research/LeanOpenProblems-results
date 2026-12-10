import Submission.PathCountingEndpoint

/-!
# All-length apex-subdivision upper transfer

This file assembles the finite heavy-path theorem and collision-free light-path
packing. The regularization boundary is `AlmostRegularUpperBound`: its constant
is uniform in the order and degree scale of the host, for each fixed integer
almost-regularity ratio. No asymptotic probability or unspecified path-counting
hypothesis occurs in this boundary statement.
-/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Uniform power control on all bipartite almost-regular hosts. The degree
scale is a natural number and can be zero. This is the interface consumed by
an almost-regular-to-arbitrary regularization theorem. -/
def AlmostRegularUpperBound {V : Type*} (H : SimpleGraph V) (β : ℝ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∀ G : SimpleGraph (Fin n), ∀ (_ : DecidableRel G.Adj), G.IsBipartite → H.Free G →
    ∀ d : ℕ, (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ β

/-- Convert Mathlib's bipartiteness interface to the specified Boolean colours
used by the finite path-counting lemmas. -/
theorem exists_properBoolColor {W : Type*} (G : SimpleGraph W) (hG : G.IsBipartite) :
    ∃ color : W → Bool, ProperBoolColor G color := by
  classical
  let c : G.Coloring Bool := hG.toColoring (by decide)
  exact ⟨c, fun _ _ h => c.valid h⟩

namespace PathCounting

/-- Summation of the fixed-apex estimate over at most `n²` endpoint pairs. -/
theorem light_family_card_bound
    {V W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (hc : ProperBoolColor B c)
    (hconn : B.Connected) (G : SimpleGraph W) [DecidableRel G.Adj]
    (k M Δ : ℕ) (hk : 0 < k) (hΔ : ∀ x, G.degree x ≤ Δ)
    (α C : ℝ) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hB : ∀ n : ℕ, (extremalNumber n B : ℝ) ≤ C * (n : ℝ) ^ α)
    (hfree : (UniversalApexSubdivision B c k).Free G)
    (P : Finset (OrderedPath G (k + 2))) (hP : ShortSegmentBound G P k M) :
    (P.card : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 *
      ((packingConstant k M : ℝ) * C * (2 * (Δ : ℝ)) ^ α) := by
  classical
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := P) (t := (univ : Finset (W × W))) (f := fun p => (p.first, p.last)) (by simp)
  have hbound (e : W × W) :
      ((P.filter (fun p => (p.first, p.last) = e)).card : ℝ) ≤
        (packingConstant k M : ℝ) * C * (2 * (Δ : ℝ)) ^ α := by
    apply fixed_endpoint_light_bound B c hc hconn G k M Δ hk hΔ α C hα hC hB hfree
      (P.filter (fun p => (p.first, p.last) = e)) (hP.mono (filter_subset _ _)) e.1 e.2
    intro p hp
    exact Prod.mk.inj (by simpa only [Prod.mk.eta] using (mem_filter.mp hp).2)
  calc
    (P.card : ℝ) = ∑ e : W × W, ((P.filter (fun p => (p.first, p.last) = e)).card : ℝ) := by
      exact_mod_cast hsum
    _ ≤ ∑ _e : W × W, (packingConstant k M : ℝ) * C * (2 * (Δ : ℝ)) ^ α :=
      Finset.sum_le_sum (fun e _ => hbound e)
    _ = _ := by simp [pow_two]

/-- The finite path inequality behind the transfer exponent. -/
theorem almost_regular_path_inequality
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (hc : ProperBoolColor B c) (hconn : B.Connected)
    (G : SimpleGraph W) [DecidableRel G.Adj] (color : W → Bool) (hcolor : ProperBoolColor G color)
    (k K d : ℕ) (hk : 0 < k) (hK : 0 < K)
    (α C : ℝ) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hB : ∀ n : ℕ, (extremalNumber n B : ℝ) ≤ C * (n : ℝ) ^ α)
    (hfree : (UniversalApexSubdivision B c k).Free G)
    (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K * d)
    (hd : 2 * (k + 2) ≤ d)
    (hlarge : 16 * (2 ^ (k + 3) * ((k + 1) * (k + 3) * K ^ (k + 2))) *
      transferThreshold B c k (2 ^ (k + 3) * ((k + 1) * (k + 3) * K ^ (k + 2))) k * leftOrder c ≤ K * d) :
    (Fintype.card W : ℝ) * (d : ℝ) ^ (k + 2) ≤
      (2 ^ (k + 3) : ℝ) * (Fintype.card W : ℝ) ^ 2 *
        ((packingConstant k (transferThreshold B c k
          (2 ^ (k + 3) * ((k + 1) * (k + 3) * K ^ (k + 2))) k) : ℝ) *
          C * (2 * (K * d : ℕ) : ℝ) ^ α) := by
  classical
  let t := 2 ^ (k + 3) * ((k + 1) * (k + 3) * K ^ (k + 2))
  let f := transferThreshold B c k t
  have ht : 0 < t := by dsimp [t]; positivity
  have hdpos : 0 < d := by omega
  have htail := all_heavy_path_tails B c hc G color hcolor k t (K * d) ht hmax
    (Nat.mul_pos hK hdpos) hlarge hfree
  have hclean := many_clean_paths G f k (k + 2) t d K hK hd hmin hmax (by rfl) htail
  have hlight := clean_shortSegmentBound G f (transferThreshold_mono B c k t)
    (transferThreshold_pos B c k t) k (k + 2)
  have hupper := light_family_card_bound B c hc hconn G k (f k) (K * d) hk hmax α C hα hC hB
    hfree (cleanPaths G f k (k + 2)) hlight
  have hcleanR : (Fintype.card W : ℝ) * (d : ℝ) ^ (k + 2) ≤
      (2 ^ (k + 3) : ℝ) * (cleanPaths G f k (k + 2)).card := by exact_mod_cast hclean
  exact hcleanR.trans (by convert mul_le_mul_of_nonneg_left hupper (by positivity : (0 : ℝ) ≤ 2 ^ (k + 3)) using 1 <;> ring)

/-- The elementary analytic cancellation that produces the new exponent. -/
theorem degree_power_of_path_inequality (n d A α : ℝ) (L : ℕ)
    (hn : 0 < n) (hd : 0 < d)
    (h : n * d ^ L ≤ A * n ^ 2 * d ^ α) :
    d ^ ((L : ℝ) - α) ≤ A * n := by
  rw [Real.rpow_sub hd, Real.rpow_natCast]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hd α)).mpr
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    n * d ^ L ≤ A * n ^ 2 * d ^ α := h
    _ = n * (A * n * d ^ α) := by ring

end PathCounting

/-- Complete all-length transfer on bipartite almost-regular hosts. This is
uniform in both the order `n` and the degree parameter `d`; small degrees and
empty hosts are included, rather than hidden in an asymptotic qualification. -/
theorem universalApexSubdivision_almostRegular_upper
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (c : V → Bool) (hc : ProperBoolColor B c) (hconn : B.Connected)
    (α : ℝ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) (k : ℕ) (hk : 1 ≤ k)
    (hB : UpperBound B α) :
    AlmostRegularUpperBound (UniversalApexSubdivision B c k)
      (1 + 1 / ((k : ℝ) + 2 - α)) := by
  classical
  intro K hK
  obtain ⟨C₀, hC₀, hB⟩ := hB
  let t := 2 ^ (k + 3) * ((k + 1) * (k + 3) * K ^ (k + 2))
  let f := PathCounting.transferThreshold B c k t
  let d₀ := 1 + 2 * (k + 2) + 16 * t * f k * PathCounting.leftOrder c
  let δ : ℝ := (k : ℝ) + 2 - α
  let γ : ℝ := δ⁻¹
  let A : ℝ := (2 ^ (k + 3) : ℝ) * (PathCounting.packingConstant k (f k) : ℝ) *
    C₀ * (2 * (K : ℝ)) ^ α
  let D : ℝ := A + (d₀ : ℝ) ^ δ + 1
  let C : ℝ := (K : ℝ) * D ^ γ
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hγ : 0 < γ := inv_pos.mpr hδ
  have hf : 0 < f k := PathCounting.transferThreshold_pos B c k t k
  have hpack : 0 < PathCounting.packingConstant k (f k) := by
    unfold PathCounting.packingConstant
    positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n G hdec hbip hfree d hmin hmax
  letI := hdec
  have hEdgeNat : G.edgeFinset.card ≤ n * K * d := by
    have hs : ∑ v, G.degree v ≤ ∑ _v : Fin n, K * d := Finset.sum_le_sum (fun v _ => hmax v)
    rw [G.sum_degrees_eq_twice_card_edges] at hs
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    nlinarith only [hs]
  by_cases hn₀ : n = 0
  · have he : G.edgeFinset.card = 0 := by simpa [hn₀] using hEdgeNat
    rw [he, Nat.cast_zero]
    positivity
  have hn : 0 < n := Nat.pos_of_ne_zero hn₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨color, hcolor⟩ := exists_properBoolColor G hbip
  have hpower : (d : ℝ) ^ δ ≤ D * (n : ℝ) := by
    by_cases hd₀ : d₀ ≤ d
    · have hd : 2 * (k + 2) ≤ d := by dsimp [d₀] at hd₀; omega
      have hdpos : 0 < d := by omega
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hlarge : 16 * t * f k * PathCounting.leftOrder c ≤ K * d := by
        have hbase : 16 * t * f k * PathCounting.leftOrder c ≤ d := by dsimp [d₀] at hd₀; omega
        exact hbase.trans (by nlinarith [hK])
      have hpath := PathCounting.almost_regular_path_inequality B c hc hconn G color hcolor k K d
        hk hK α C₀ (by linarith) hC₀.le hB hfree hmin hmax hd hlarge
      have hrpow : (2 * (K * d : ℕ) : ℝ) ^ α =
          (2 * (K : ℝ)) ^ α * (d : ℝ) ^ α := by
        rw [Nat.cast_mul, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
      rw [hrpow] at hpath
      have hcore : (n : ℝ) * (d : ℝ) ^ (k + 2) ≤ A * (n : ℝ) ^ 2 * (d : ℝ) ^ α := by
        simpa only [Fintype.card_fin, mul_assoc, mul_left_comm, mul_comm, A, f, t] using hpath
      have hp := PathCounting.degree_power_of_path_inequality (n : ℝ) (d : ℝ) A α (k + 2) hnR hdR hcore
      have hp' : (d : ℝ) ^ δ ≤ A * (n : ℝ) := by
        simpa only [δ, Nat.cast_add, Nat.cast_ofNat] using hp
      apply hp'.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [D]
      have hnnp : 0 ≤ (d₀ : ℝ) ^ δ := Real.rpow_nonneg (by positivity) _
      linarith
    · have hdle : (d : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hd₀))
      have hp : (d : ℝ) ^ δ ≤ (d₀ : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hdle hδ.le
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsmall : (d₀ : ℝ) ^ δ ≤ D := by dsimp [D]; linarith
      exact hp.trans (hsmall.trans (le_mul_of_one_le_right hD.le hn1))
  have hdegree : (d : ℝ) ≤ D ^ γ * (n : ℝ) ^ γ := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpower hγ.le
    rw [Real.rpow_rpow_inv (by positivity) (ne_of_gt hδ)] at hh
    rw [Real.mul_rpow hD.le hnR.le] at hh
    exact hh
  calc
    (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * K * d := by exact_mod_cast hEdgeNat
    _ ≤ (n : ℝ) * K * (D ^ γ * (n : ℝ) ^ γ) := by gcongr
    _ = C * (n : ℝ) ^ (1 + 1 / ((k : ℝ) + 2 - α)) := by
      rw [Real.rpow_add hnR, Real.rpow_one]
      dsimp [C, γ, δ]
      rw [one_div]
      ring

/-- Containment monotonicity, in the direction used for rooted constructions. -/
theorem UpperBound.mono {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W}
    {α : ℝ} (hJ : UpperBound J α) (hHJ : H ⊑ J) : UpperBound H α := by
  obtain ⟨C, hC, hbound⟩ := hJ
  refine ⟨C, hC, fun n => ?_⟩
  exact (show (extremalNumber n H : ℝ) ≤ extremalNumber n J by
    exact_mod_cast hHJ.extremalNumber_le).trans (hbound n)

/-- The same containment monotonicity at the regularization boundary. -/
theorem AlmostRegularUpperBound.mono {V W : Type*} {H : SimpleGraph V} {J : SimpleGraph W}
    {α : ℝ} (hJ : AlmostRegularUpperBound J α) (hHJ : H ⊑ J) :
    AlmostRegularUpperBound H α := by
  intro K hK
  obtain ⟨C, hC, hbound⟩ := hJ K hK
  refine ⟨C, hC, ?_⟩
  intro n G hdec hbip hfree d hmin hmax
  exact hbound n G hdec hbip (fun hh => hfree (hHJ.trans hh)) d hmin hmax

/-- Designating only some old vertices for apex adjacency can only strengthen
the upper bound. The constructor keeps unused apices, which may subsequently
be removed by containment. -/
theorem apexSubdivision_almostRegular_upper
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (c : V → Bool) (hc : ProperBoolColor B c) (hconn : B.Connected)
    (α : ℝ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) (k : ℕ) (hk : 1 ≤ k)
    (S : Set V) (hB : UpperBound B α) :
    AlmostRegularUpperBound (ApexSubdivision B c k S)
      (1 + 1 / ((k : ℝ) + 2 - α)) :=
  (universalApexSubdivision_almostRegular_upper B c hc hconn α hα₁ hα₂ k hk hB).mono
    (SimpleGraph.IsContained.of_le (apexSubdivision_le_universal B c k S))

/-- A convenient max-degree/min-degree formulation for regularization clients. -/
theorem AlmostRegularUpperBound.maxDegree_bound {V : Type*} {H : SimpleGraph V} {β : ℝ}
    (hH : AlmostRegularUpperBound H β) (K : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ (_ : DecidableRel G.Adj),
      G.IsBipartite → H.Free G → G.maxDegree ≤ K * G.minDegree →
        (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ β := by
  obtain ⟨C, hC, hb⟩ := hH K hK
  refine ⟨C, hC, ?_⟩
  intro n G hdec hbi hfree hratio
  letI := hdec
  exact hb n G hdec hbi hfree G.minDegree G.minDegree_le_degree
    (fun v => (G.degree_le_maxDegree v).trans hratio)

/-- The transferred exponent lies in the interval required by almost-regularization. -/
theorem apex_transfer_exponent_range (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : α < 2) :
    1 < 1 + 1 / ((k : ℝ) + 2 - α) ∧ 1 + 1 / ((k : ℝ) + 2 - α) < 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 1 < (k : ℝ) + 2 - α := by linarith
  have hp : 0 < 1 / ((k : ℝ) + 2 - α) := one_div_pos.mpr (by linarith)
  have hlt : 1 / ((k : ℝ) + 2 - α) < 1 := (div_lt_one (by linarith)).mpr hd
  constructor <;> linarith

/-- The `Fin n` interface is invariant under relabelling, so regularization may
supply an almost-regular subgraph on any finite vertex type. -/
theorem AlmostRegularUpperBound.finite_bound {V : Type*} {H : SimpleGraph V} {β : ℝ}
    (hH : AlmostRegularUpperBound H β) (K : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : Type*} [Fintype W] [DecidableEq W],
      ∀ G : SimpleGraph W, ∀ (_ : DecidableRel G.Adj), G.IsBipartite → H.Free G →
      ∀ d : ℕ, (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) →
        (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ β := by
  classical
  obtain ⟨C, hC, hb⟩ := hH K hK
  refine ⟨C, hC, ?_⟩
  intro W hfin heq G hdec hbi hfree d hmin hmax
  letI := hdec
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let J := G.map e
  let iso : G ≃g J := SimpleGraph.Iso.map e G
  have hJbi : J.IsBipartite := by
    obtain ⟨col⟩ := hbi
    exact ⟨col.comp iso.symm.toHom⟩
  have hJfree : H.Free J := fun hh => hfree (hh.trans ⟨iso.symm.toCopy⟩)
  have hJmin : ∀ v, d ≤ J.degree v := by
    intro v
    obtain ⟨x, rfl⟩ := iso.surjective v
    simpa using hmin x
  have hJmax : ∀ v, J.degree v ≤ K * d := by
    intro v
    obtain ⟨x, rfl⟩ := iso.surjective v
    simpa using hmax x
  have hh := hb (Fintype.card W) J inferInstance hJbi hJfree d hJmin hJmax
  rwa [← iso.card_edgeFinset_eq] at hh

/-- Real almost-regularity ratios can be rounded up once, without changing
uniformity in the host or its degree scale. -/
theorem AlmostRegularUpperBound.real_ratio_bound {V : Type*} {H : SimpleGraph V} {β : ℝ}
    (hH : AlmostRegularUpperBound H β) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : Type*} [Fintype W] [DecidableEq W],
      ∀ G : SimpleGraph W, ∀ (_ : DecidableRel G.Adj), G.IsBipartite → H.Free G →
      (G.maxDegree : ℝ) ≤ K * (G.minDegree : ℝ) →
        (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card W : ℝ) ^ β := by
  classical
  have hceil : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hpos : 0 < ⌈K⌉₊ := by
    have hh : (0 : ℝ) < (⌈K⌉₊ : ℝ) := lt_of_lt_of_le (by linarith) hceil
    exact_mod_cast hh
  obtain ⟨C, hC, hb⟩ := hH.finite_bound ⌈K⌉₊ hpos
  refine ⟨C, hC, ?_⟩
  intro W hfin heq G hdec hbi hfree hratio
  letI := hdec
  apply hb G hdec hbi hfree G.minDegree G.minDegree_le_degree
  intro v
  have hh : (G.degree v : ℝ) ≤ (⌈K⌉₊ : ℝ) * (G.minDegree : ℝ) := by
    calc
      (G.degree v : ℝ) ≤ G.maxDegree := by exact_mod_cast G.degree_le_maxDegree v
      _ ≤ K * (G.minDegree : ℝ) := hratio
      _ ≤ (⌈K⌉₊ : ℝ) * (G.minDegree : ℝ) := mul_le_mul_of_nonneg_right hceil (by positivity)
  exact_mod_cast hh

end Turan
