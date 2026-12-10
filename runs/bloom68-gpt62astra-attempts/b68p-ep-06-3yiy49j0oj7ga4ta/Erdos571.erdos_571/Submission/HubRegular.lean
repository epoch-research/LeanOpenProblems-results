import Submission.HubRegularExtract
import Submission.HubBasic

/-! # Almost-regular reduction for superlinear extremal upper bounds

* `Hub.almost_regular_reduction` chooses one `K` for `y`, **before** the
  avoidance predicate or either constant in the local estimate is specified.
* `Hub.Regular.edge_bound_of_regular_degree` gives the quantitative version:
  `d ≤ A n^y` for `d ≥ d₀` on nonempty bipartite almost-regular hosts gives
  `e(G) ≤ 4 max(d₀,A) n^(1+y)` on **all** avoiding hosts.
* `Hub.almost_regular_ratio_reduction` accepts an existential bound on the
  real quotient `e(G)/n` instead; `Hub.Regular.edge_bound_of_regular_ratio`
  gives its constants and `Hub.Regular.EdgeBound.ratio` the global quotient bound.
* `Hub.placement_regular_reduction` has the placement interface spelled out;
  `Hub.Regular.extremalNumber_isBigO_of_regular_degree` is the `H.Free` version.

All embeddings in the closure hypothesis are ordinary injective graph
homomorphisms, not induced embeddings. The only local exclusion of the empty
host is necessary: its pointwise degree conditions hold for arbitrary `d`.
-/

namespace Hub
open SimpleGraph Finset

/-- Postcompose a placement with an injective homomorphism of its **host**. -/
def Placement.map {I E U V : Type} {D : Diagram I E} {m : ℕ}
    {F : SimpleGraph U} {G : SimpleGraph V} (R : Placement F D m) (f : F.Copy G) :
    Placement G D m where
  hub := f ∘ R.hub
  branch := f ∘ R.branch
  route e := f ∘ R.route e
  inj := by
    rw [show (fun z : E × Fin m => mid (f ∘ R.route z.1) z.2) =
             f ∘ (fun z : E × Fin m => mid (R.route z.1) z.2) from rfl,
        ← Sum.comp_elim, ← Sum.comp_elim]
    exact f.injective.comp R.inj
  start_eq e := congrArg f (R.start_eq e)
  end_eq e := congrArg f (R.end_eq e)
  walk e i := f.toHom.map_adj (R.walk e i)
  spoke i := f.toHom.map_adj (R.spoke i)

namespace Regular

/-- An avoidance condition on finite graphs. Both instances are available to
predicates that use finite graph counts, though ordinary avoidance uses neither. -/
abbrev HostProperty := ∀ {V : Type} [Fintype V], (G : SimpleGraph V) → [DecidableRel G.Adj] → Prop

/-- Pull the property back along any injective graph homomorphism. -/
def ClosedUnderCopy (P : HostProperty) : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] {F : SimpleGraph U} [DecidableRel F.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj], F.Copy G → P G → P F

/-- The local input. We require the estimate only for `d ≥ d₀` and only
on **nonempty** bipartite `K`-almost-regular hosts satisfying `P`. -/
def DegreeBound (P : HostProperty) (K d₀ : ℕ) (y A : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite → P G →
    (d : ℝ) ≤ A * (Fintype.card V : ℝ)^y

/-- Alternatively, the local input can be an estimate on the real number of
edges per vertex (half the average degree). -/
def RatioBound (P : HostProperty) (K d₀ : ℕ) (y A : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite → P G →
    (G.edgeFinset.card : ℝ) / Fintype.card V ≤ A * (Fintype.card V : ℝ)^y

/-- The global conclusion, including nonbipartite and empty hosts. -/
def EdgeBound (P : HostProperty) (y C : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], P G →
    (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^(1+y)

/-- Quantitative reduction for the explicit `degreeRatio y`. No positivity
hypothesis on the local coefficient and no minimum order hypothesis on `G`. -/
theorem edge_bound_of_regular_degree {P : HostProperty} (hP : ClosedUnderCopy P)
    {y A : ℝ} (hy : 0 < y) (hy' : y < 1) {d₀ : ℕ}
    (hu : DegreeBound P (degreeRatio y) d₀ y A) : EdgeBound P y (4 * max (d₀ : ℝ) A) := by
  intro V _ G _ hp
  let C := max (d₀ : ℝ) A
  have hC : 0 ≤ C := (Nat.cast_nonneg d₀).trans (le_max_left ..)
  change (G.edgeFinset.card : ℝ) ≤ (4*C) * (Fintype.card V : ℝ)^(1+y)
  by_cases hm : 0 < G.edgeFinset.card
  · obtain ⟨U,F,instF,d,hU,⟨f⟩,hb,_,hdeg,hsize⟩ := exists_bipartite_copy G hy hy' hm
    have : Nonempty U := hU.to_subtype
    have h1 : 1 ≤ (U.card : ℝ)^y := Real.one_le_rpow (by exact_mod_cast hU.card_pos) hy.le
    have hd : (d : ℝ) ≤ C * (U.card : ℝ)^y := by
      by_cases h : d₀ ≤ d
      · have hh := hu F d h hdeg hb (hP f hp)
        rw [Fintype.card_coe] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      · exact (Nat.cast_le.mpr (Nat.le_of_not_le h)).trans ((le_max_left ..).trans
          (le_mul_of_one_le_right hC h1))
    apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le h1)).mp
    calc
      _ ≤ 4 * (d : ℝ) * (Fintype.card V : ℝ)^(1+y) := hsize
      _ ≤ 4 * (C * (U.card : ℝ)^y) * (Fintype.card V : ℝ)^(1+y) := by gcongr
      _ = _ := by ring
  · rw [Nat.eq_zero_of_not_pos hm, Nat.cast_zero]; positivity

/-- A global real `m/n` bound, also at `n = 0` with Lean's division convention. -/
theorem EdgeBound.ratio {P : HostProperty} {y C : ℝ} (h : EdgeBound P y C) (hy : 0 < y)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hp : P G) :
    (G.edgeFinset.card : ℝ) / Fintype.card V ≤ C * (Fintype.card V : ℝ)^y := by
  by_cases hn : Fintype.card V = 0
  · simp [hn, Real.zero_rpow hy.ne']
  · apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
    have hg := h G hp
    rw [Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith)] at hg
    linarith only [hg]

/-- Variant with local input in terms of **real** `m/n` rather than `d`.
The degree sum costs at most a factor of two in converting the coefficient. -/
theorem edge_bound_of_regular_ratio {P : HostProperty} (hP : ClosedUnderCopy P)
    {y A : ℝ} (hy : 0 < y) (hy' : y < 1) {d₀ : ℕ}
    (hu : RatioBound P (degreeRatio y) d₀ y A) :
    EdgeBound P y (4 * max (d₀ : ℝ) (2*A)) := by
  apply edge_bound_of_regular_degree hP hy hy'
  intro V _ _ G _ d h₀ hdeg hb hp
  have hsum : d * Fintype.card V ≤ 2 * G.edgeFinset.card := calc
    _ = ∑ _ : V, d := by simp [mul_comm]
    _ ≤ ∑ v : V, G.degree v := sum_le_sum fun v _ => (hdeg v).1
    _ = _ := G.sum_degrees_eq_twice_card_edges
  calc
    (d : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) / Fintype.card V :=
      (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by exact_mod_cast hsum)
    _ = 2 * ((G.edgeFinset.card : ℝ) / Fintype.card V) := by ring
    _ ≤ 2 * (A * (Fintype.card V : ℝ)^y) := by gcongr; exact hu G d h₀ hdeg hb hp
    _ = _ := by ring

/-- Absence of a placement in the host; no finiteness of the diagram is needed. -/
def noPlacement {I E : Type} (D : Diagram I E) (m : ℕ) : HostProperty :=
  fun G => ¬ Nonempty (Placement G D m)

theorem noPlacement_closed {I E : Type} (D : Diagram I E) (m : ℕ) :
    ClosedUnderCopy (noPlacement D m) := fun f hp ⟨R⟩ => hp ⟨R.map f⟩

/-- Ordinary (not induced) forbidden-graph freeness. -/
def free {W : Type*} (H : SimpleGraph W) : HostProperty := fun G => H.Free G

theorem free_closed {W : Type*} (H : SimpleGraph W) : ClosedUnderCopy (free H) :=
  fun f hp h => hp (h.trans ⟨f⟩)

open Filter in
/-- Big-O for Mathlib's extremal number, with no side conditions on `H`. -/
theorem extremalNumber_isBigO_of_regular_degree {W : Type*} (H : SimpleGraph W)
    {y A : ℝ} (hy : 0 < y) (hy' : y < 1) {d₀ : ℕ}
    (hu : DegreeBound (free H) (degreeRatio y) d₀ y A) :
    (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ)^(1+y) := by
  let C := 4 * max (d₀ : ℝ) A
  have hC : 0 ≤ C := mul_nonneg (by norm_num) ((Nat.cast_nonneg d₀).trans (le_max_left ..))
  have h : EdgeBound (free H) y C := edge_bound_of_regular_degree (free_closed H) hy hy' hu
  apply Asymptotics.IsBigO.of_bound C
  apply Eventually.of_forall
  intro n
  simp only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hp
  simpa only [Fintype.card_fin] using h G hp

end Regular

open Regular

/-- **Almost-regular reduction.** One ratio `K` works simultaneously for every
avoidance predicate closed under injective homomorphisms and every threshold.
`DegreeBound` and `EdgeBound` are pointwise bounds over finite hosts. -/
theorem almost_regular_reduction (y : ℝ) (hy : 0 < y) (hy' : y < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ P : HostProperty, ClosedUnderCopy P →
      (∃ (d₀ : ℕ) (A : ℝ), DegreeBound P K d₀ y A) → ∃ C : ℝ, EdgeBound P y C := by
  refine ⟨degreeRatio y, degreeRatio_pos y,?_⟩
  rintro P hP ⟨d₀,A,hu⟩
  exact ⟨_,edge_bound_of_regular_degree hP hy hy' hu⟩

/-- The same existential-constant API starting from local real `m/n` bounds. -/
theorem almost_regular_ratio_reduction (y : ℝ) (hy : 0 < y) (hy' : y < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ P : HostProperty, ClosedUnderCopy P →
      (∃ (d₀ : ℕ) (A : ℝ), RatioBound P K d₀ y A) → ∃ C : ℝ, EdgeBound P y C := by
  refine ⟨degreeRatio y, degreeRatio_pos y,?_⟩
  rintro P hP ⟨d₀,A,hu⟩
  exact ⟨_,edge_bound_of_regular_ratio hP hy hy' hu⟩

/-- Expanded placement API for the upper transfer. `K` is chosen before the
threshold `d₀` and local real coefficient `A`. The conclusion is in the
all-orders form of `HubInterfaces.txt`, with no instance `Nonempty V` needed. -/
theorem placement_regular_reduction (y : ℝ) (hy : 0 < y) (hy' : y < 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ {I E : Type} (D : Diagram I E) (m : ℕ),
      (∃ (d₀ : ℕ) (A : ℝ), ∀ {V : Type} [Fintype V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite →
        ¬ Nonempty (Placement G D m) → (d : ℝ) ≤ A * (Fintype.card V : ℝ)^y) →
      ∃ C : ℝ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        ¬ Nonempty (Placement G D m) → (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ)^(1+y) := by
  obtain ⟨K,hK,h⟩ := almost_regular_reduction y hy hy'
  exact ⟨K,hK,fun D m => h (noPlacement D m) (noPlacement_closed D m)⟩

end Hub
