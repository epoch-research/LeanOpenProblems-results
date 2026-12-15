import Submission.DensificationLocalBound

/-!
# Erdős–Simonovits one-step upper transfer

For a bipartite host, count closed four-walks from a minimum-degree vertex.
The local extremal bound supplies an upper bound for each edge-neighborhood,
while Cauchy–Schwarz supplies the matching lower bound.  Peeling removes the
minimum-degree assumption, and a half-edge bipartite cut handles arbitrary
hosts.  The parameter satisfies `0 ≤ α ≤ 1`; allowing `α > 1` is false in
general (already for the one-edge forbidden graph).
-/

open Finset SimpleGraph Filter Asymptotics
open scoped BigOperators Classical
open E571DensificationCounting

namespace E571Densification

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (F : SimpleGraph W) (c : W → Bool)
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The minimum-degree form: `d^(1+α) ≤ (16C+4)n`. -/
theorem min_degree_rpow_le
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hbip : G.IsBipartite) (hfree : (graph F c 1).Free G)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α))
    (u : V) (d : ℕ) (hd : 2 ≤ d) (hu : G.degree u = d)
    (hmin : ∀ v, d ≤ G.degree v) :
    (d : ℝ)^(1+α) ≤ (16*C+4)*(Fintype.card V : ℝ) := by
  have hcore := min_degree_le_of_local_density G u d (8*C+2) (((d-1 : ℕ) : ℝ)^α)
    (by omega) hu hmin (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun v hv => by
      simpa only [hu] using local_density_of_free F c G hconn hc hbip hfree C α hC hα hα₁
        hbase u d hd hu hmin hv)
  let k : ℕ := d-1
  have hk : 0 < k := by dsimp [k]; omega
  have hdk : d ≤ 2*k := by dsimp [k]; omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hdkR : (d : ℝ) ≤ 2*(k : ℝ) := by exact_mod_cast hdk
  have hpow := Real.rpow_le_rpow (le_of_lt hdR) hdkR hα
  rw [Real.mul_rpow (by norm_num) hkR] at hpow
  have htwo : (2 : ℝ)^α ≤ 2 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα₁
    simpa only [Real.rpow_one] using hh
  have hkpow : 0 ≤ (k : ℝ)^α := Real.rpow_nonneg hkR _
  have hpow' : (d : ℝ)^α ≤ 2*(k : ℝ)^α :=
    hpow.trans (mul_le_mul_of_nonneg_right htwo hkpow)
  have hprod := mul_le_mul_of_nonneg_left hpow' (le_of_lt hdR)
  have hexp : (d : ℝ)^(1+α) = (d : ℝ) * (d : ℝ)^α := by
    rw [Real.rpow_add hdR, Real.rpow_one]
  rw [hexp]
  dsimp [k] at hprod
  nlinarith

/-- Extracting the `(1+α)`th root with a deliberately nonoptimal constant. -/
theorem degree_le_rpow_of_power_bound (d n : ℕ) (C α : ℝ)
    (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hbound : (d : ℝ)^(1+α) ≤ (16*C+4)*(n : ℝ)) :
    (d : ℝ) ≤ (16*C+4)*(n : ℝ)^(1/(1+α)) := by
  let A : ℝ := 16*C+4
  let r : ℝ := 1/(1+α)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrone : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one (by linarith : 0 < 1+α)).mpr (by linarith)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg d) _) hbound hr
  have hcancel : ((d : ℝ)^(1+α))^r = d := by
    rw [← Real.rpow_mul (Nat.cast_nonneg d)]
    have he : (1+α)*r = 1 := by dsimp [r]; field_simp
    rw [he, Real.rpow_one]
  rw [hcancel] at hroot
  rw [show (16*C+4)*(n : ℝ) = A*(n : ℝ) by rfl,
    Real.mul_rpow hA0 (Nat.cast_nonneg n)] at hroot
  have hAroot : A^r ≤ A := Real.rpow_le_self_of_one_le hA hrone
  exact hroot.trans (mul_le_mul_of_nonneg_right hAroot
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- In a nonempty bipartite forbidden-free graph, every minimum-degree
vertex has the required power bound, including the low-degree case. -/
theorem minimum_degree_le
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hbip : G.IsBipartite) (hfree : (graph F c 1).Free G)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α))
    (u : V) (hmin : ∀ v, G.degree u ≤ G.degree v) :
    (G.degree u : ℝ) ≤ 2+(16*C+4)*(Fintype.card V : ℝ)^(1/(1+α)) := by
  by_cases hd : 2 ≤ G.degree u
  · have h := min_degree_rpow_le F c G hconn hc hbip hfree C α hC hα hα₁ hbase
      u (G.degree u) hd rfl hmin
    have h' := degree_le_rpow_of_power_bound (G.degree u) (Fintype.card V) C α hC hα h
    linarith
  · have hsmall : G.degree u ≤ 1 := by omega
    have hn : 0 ≤ (16*C+4)*(Fintype.card V : ℝ)^(1/(1+α)) := by positivity
    have hsmallR : (G.degree u : ℝ) ≤ 1 := by exact_mod_cast hsmall
    linarith

end E571Densification

namespace E571Densification

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (F : SimpleGraph W) (c : W → Bool)
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Peeling converts the minimum-degree estimate to an edge estimate for a
bipartite host. -/
theorem edges_le_bipartite
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hbip : G.IsBipartite) (hfree : (graph F c 1).Free G)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α)) (hn : 1 ≤ Fintype.card V) :
    (#G.edgeFinset : ℝ) ≤ (16*C+6) *
      (Fintype.card V : ℝ)^(1+1/(1+α)) := by
  classical
  let r : ℝ := 1/(1+α)
  let A : ℝ := 16*C+4
  let B : ℝ := A+2
  let n : ℝ := Fintype.card V
  let bound : ℕ := ⌊B*n^r⌋₊
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B, A]; positivity
  have hnR : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hnpos : 0 < n := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hn_pow : 1 ≤ n^r := Real.one_le_rpow hnR hr
  have hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ v ∈ H.support, H.degree v ≤ bound := by
    intro H inst hle hs
    obtain ⟨z, hz⟩ := hs
    letI : Nonempty H.support := ⟨⟨z,hz⟩⟩
    let K : SimpleGraph H.support := H.induce H.support
    have hHfree : (graph F c 1).Free H :=
      fun h => hfree (h.trans (SimpleGraph.IsContained.of_le hle))
    have hKfree : (graph F c 1).Free K := by
      intro h
      exact hHfree (h.trans ⟨SimpleGraph.Copy.induce H H.support⟩)
    have hKbip : K.IsBipartite := by
      obtain ⟨color⟩ := hbip
      let colH := color.comap (SimpleGraph.Hom.ofLE hle)
      exact ⟨colH.comap (SimpleGraph.Copy.induce H H.support).toHom⟩
    obtain ⟨u, hu⟩ := K.exists_minimal_degree_vertex
    have hm : ∀ v, K.degree u ≤ K.degree v := by
      intro v
      rw [← hu]
      exact K.minDegree_le_degree v
    have hdeg := minimum_degree_le F c K hconn hc hKbip hKfree C α hC hα hα₁ hbase u hm
    have hcard : (Fintype.card H.support : ℝ) ≤ n := by
      dsimp [n]
      have hcardN : Fintype.card H.support ≤ Fintype.card V := Fintype.card_subtype_le _
      exact_mod_cast hcardN
    have hpow : (Fintype.card H.support : ℝ)^r ≤ n^r :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hr
    have hmul := mul_le_mul_of_nonneg_left hpow hA
    have hdeg' : (H.degree u.val : ℝ) ≤ B*n^r := by
      have hident : K.degree u = H.degree u.val := H.degree_induce_support u
      rw [hident] at hdeg
      dsimp [A, B, r] at *
      nlinarith
    refine ⟨u.val, u.property, ?_⟩
    exact Nat.le_floor hdeg'
  have hedges : #G.edgeFinset ≤ bound * Fintype.card V := by
    have h := E571TreeCount.edges_le_of_hereditary_low_degree G bound hlow
    simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using h
  have hedgeR : (#G.edgeFinset : ℝ) ≤ (bound : ℝ)*n := by
    dsimp [n]
    exact_mod_cast hedges
  have hfloor : (bound : ℝ) ≤ B*n^r := by
    dsimp [bound]
    exact Nat.floor_le (mul_nonneg hB (Real.rpow_nonneg (le_of_lt hnpos) _))
  have hpower : n^r*n = n^(1+r) := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
    ring
  calc
    (#G.edgeFinset : ℝ) ≤ (bound : ℝ)*n := hedgeR
    _ ≤ (B*n^r)*n := mul_le_mul_of_nonneg_right hfloor (le_of_lt hnpos)
    _ = B * n^(1+r) := by rw [← hpower]; ring
    _ = _ := by dsimp [B, A, n, r]; ring

/-- An arbitrary host has a bipartite spanning subgraph with at least half
its edges, so the same exponent holds without any host-side hypothesis. -/
theorem edges_le
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (hfree : (graph F c 1).Free G)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α)) (hn : 1 ≤ Fintype.card V) :
    (#G.edgeFinset : ℝ) ≤ 2*(16*C+6) *
      (Fintype.card V : ℝ)^(1+1/(1+α)) := by
  classical
  obtain ⟨χ, hcut⟩ := E571FamilyTheta.exists_cutGraph_half G
  let H := E571FamilyTheta.cutGraph G χ
  have hH : H ≤ G := E571FamilyTheta.cutGraph_le G χ
  have hHfree : (graph F c 1).Free H :=
    fun h => hfree (h.trans (SimpleGraph.IsContained.of_le hH))
  have hHbip : H.IsBipartite := E571FamilyTheta.cutGraph_bipartite G χ
  have hbound := edges_le_bipartite F c H hconn hc hHbip hHfree C α hC hα hα₁ hbase hn
  have hcut' : #G.edgeFinset ≤ 2*#H.edgeFinset := by
    simpa only [H, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using hcut
  have hcutR : (#G.edgeFinset : ℝ) ≤ 2*(#H.edgeFinset : ℝ) := by exact_mod_cast hcut'
  nlinarith

/-- The asymptotic transfer, given a pointwise base bound on all positive
orders.  It is formulated for real `α`; no rationality is needed. -/
theorem extremalNumber_isBigO_of_pointwise
    (hconn : F.Connected) (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (C α : ℝ) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hbase : ∀ m : ℕ, 1 ≤ m → (SimpleGraph.extremalNumber m F : ℝ) ≤
      C*(m : ℝ)^(2-α)) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c 1) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2 - α/(1+α))) := by
  have hexp : 1+1/(1+α) = 2-α/(1+α) := by
    have hd : 1+α ≠ 0 := by linarith
    field_simp
    ring
  apply Asymptotics.IsBigO.of_bound (2*(16*C+6))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnonneg : (0 : ℝ) ≤ 2*(16*C+6) * (n : ℝ)^(1+1/(1+α)) := by positivity
  have hbound : (SimpleGraph.extremalNumber n (graph F c 1) : ℝ) ≤
      2*(16*C+6) * (n : ℝ)^(1+1/(1+α)) := by
    have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n)
      (graph F c 1) hnonneg).mpr (by
        intro G _ hfree
        simpa only [Fintype.card_fin] using
          edges_le F c G hconn hc hfree C α hC hα hα₁ hbase (by simpa using hn))
    simpa only [Fintype.card_fin] using h
  have he : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n (graph F c 1) : ℝ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (n : ℝ)^(2 - α/(1+α)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [hexp] at hbound
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hp] using hbound

end E571Densification

namespace E571Densification

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The trivial quadratic extremal bound, including the empty and edgeless
forbidden graphs. -/
theorem extremalNumber_le_sq (F : SimpleGraph W) (n : ℕ) :
    SimpleGraph.extremalNumber n F ≤ n^2 := by
  classical
  have hh := (SimpleGraph.extremalNumber_le_iff (V := Fin n) F (n^2)).mpr (by
    intro G _ _
    have h := G.card_edgeFinset_le_card_choose_two
    simp only [Fintype.card_fin] at h
    exact h.trans (Nat.choose_le_pow n 2))
  simpa only [Fintype.card_fin] using hh

/-- An asymptotic extremal estimate with nonnegative exponent can be made
pointwise for every positive order.  The finitely many small orders are
controlled by the universal quadratic bound, without assuming monotonicity
of `ex(n,F)` (which can fail for patterns with isolated vertices). -/
theorem pointwise_of_isBigO (F : SimpleGraph W) (α : ℝ) (hα₁ : α ≤ 1)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (SimpleGraph.extremalNumber n F : ℝ) ≤ C * (n : ℝ)^(2-α) := by
  obtain ⟨C, hO⟩ := hO.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hO
  let D : ℝ := max C 0 + (N : ℝ)^2 + 1
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hCD : C ≤ D := by dsimp [D]; have := le_max_left C 0; nlinarith [sq_nonneg (N : ℝ)]
  have hND : (N : ℝ)^2 ≤ D := by
    dsimp [D]
    have := le_max_right C 0
    linarith
  refine ⟨D, hD0, ?_⟩
  intro n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hp : 0 ≤ (n : ℝ)^(2-α) := Real.rpow_nonneg hn0 _
  by_cases hlarge : N ≤ n
  · have h := hN n hlarge
    have hE : (0 : ℝ) ≤ SimpleGraph.extremalNumber n F := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs, abs_of_nonneg hE, abs_of_nonneg hp] at h
    exact h.trans (mul_le_mul_of_nonneg_right hCD hp)
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hlarge))
    have hquad : (SimpleGraph.extremalNumber n F : ℝ) ≤ (n : ℝ)^2 := by
      exact_mod_cast extremalNumber_le_sq F n
    have hsq : (n : ℝ)^2 ≤ (N : ℝ)^2 := by gcongr
    have hone : 1 ≤ (n : ℝ)^(2-α) := Real.one_le_rpow hnR (by linarith)
    have hDpow : D ≤ D*(n : ℝ)^(2-α) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hD0
    exact hquad.trans (hsq.trans (hND.trans hDpow))

/-- **Erdős–Simonovits densification, one step.**  Connectedness supplies a
consistent orientation of each forbidden copy; the base exponent parameter
is required to lie in `[0,1]`.  The conclusion is for the exact `F(1)`
constructed in `DensificationGraph.lean`. -/
theorem extremalNumber_isBigO
    (F : SimpleGraph W) (c : W → Bool) (hconn : F.Connected)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) (α : ℝ)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α))) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c 1) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-α/(1+α))) := by
  obtain ⟨C, hC, hbase⟩ := pointwise_of_isBigO F α hα₁ hO
  exact extremalNumber_isBigO_of_pointwise F c hconn hc C α hC hα hα₁ hbase

/-- The requested one-step rational specialization. -/
theorem extremalNumber_isBigO_rational
    (F : SimpleGraph W) (c : W → Bool) (hconn : F.Connected)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y)
    (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hO : (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/b))) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (graph F c 1) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(2-(a : ℝ)/(a+b))) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have haR : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hα : 0 ≤ (a : ℝ)/b := div_nonneg haR (le_of_lt hbR)
  have hα₁ : (a : ℝ)/b ≤ 1 := (div_le_one hbR).mpr habR
  have h := extremalNumber_isBigO F c hconn hc ((a : ℝ)/b) hα hα₁ hO
  have heq : ((a : ℝ)/b)/(1+(a : ℝ)/b) = (a : ℝ)/(a+b) := by
    have habpos : (0 : ℝ) < a+b := by positivity
    field_simp
    ring
  simpa only [heq] using h

end E571Densification
