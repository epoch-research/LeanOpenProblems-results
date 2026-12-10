import Submission.EG.ScalesInduction
import Submission.EG.ScalesParameters

/-! # Analytic shell of the slow-scale induction (audit §§2–4)

Public entry points, in `EG.Scales`:

* `parameter_cutoff` selects the promotion and integer sparse scales, with one
  natural cutoff for all tests. It works with `K=100`, `P=102` or `104`.
* `small_branch_price`, `large_branch_price` and `SparseLedger.toLedger`
  translate the two local ledgers into the weighted one-step recurrence.
* `branch_product`, `cost_linear_from_base`, `cost_linear` and `lift_linear`
  are graph-independent. No bounds on the depth or number of children.
* `cover_linear_of_parameters` is the graph-facing conditional implication.
  Supply the local decomposition and its ledger, **not** any bound on the
  optimal cost. The bounded base case (including order zero), prices, and
  uniform induction constant are handled here.
-/

namespace EG.Scales
open Filter
noncomputable section

variable {G : Type*}

/-- Numerical data of a node before choosing induction constants. `v` and `m`
are the order and edge budget of the sparse input; `U` and `A` are the fixed
union and single-core cleanup constants. In the stop case `proxies` is a
common upper bound for *both* the new vertices and the local lift fee.

The order ledger is in naturals, exactly as in `sparse_order_reduction`.
`k` in the large branch denotes just the core union, **not** the larger
retired graph. This distinction avoids double counting high vertices. -/
structure SparseLedger (order : G → ℕ) (A U M : ℝ) (s : ℕ) (L : List G) (p : ℝ)
    (v : ℕ) (m : ℝ) : Prop where
  nonneg : 0 ≤ p
  edges : m ≤ m₀ s
  child : ∀ H ∈ L, order H ≤ b s
  orders : (L.map order).sum ≤ v + 8*s*q s / b s
  branch : (∃ k₀ : ℝ, k₀ ≤ err s ∧ v ≤ s ∧ p ≤ A*k₀ + m / ((q s : ℝ)+1)) ∨
    (∃ k proxies retired : ℝ, 0 ≤ k ∧ proxies ≤ k/2 ∧ (v : ℝ) ≤ s-k+proxies ∧
      retired ≤ (1+M)*k ∧ p ≤ U*retired + proxies + m / ((q s : ℝ)+1))

/-- Both branches give the *same* error coefficient. There is no per-level
constant fee, and children need not be disjoint as vertex sets. -/
theorem SparseLedger.toLedger {order : G → ℕ} {A U M p m C : ℝ} {s v : ℕ} {L : List G}
    (h : SparseLedger order A U M s L p v m) (sc : SparseBounds s 1)
    (hC : 0 < C) (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 2*(1/2+U*(1+M)) ≤ C) :
    Ledger order C ((A+1)/C+1) s L p := by
  refine ⟨h.nonneg, fun H hH => (Nat.cast_le.mpr (h.child H hH)).trans sc.b_upper, ?_⟩
  have hm : mass order L ≤ v + (8*(s : ℝ)*q s / b s) := calc
    _ = ((L.map order).sum : ℝ) := mass_eq_cast ..
    _ ≤ ((v + 8*s*q s / b s : ℕ) : ℝ) := Nat.cast_le.mpr h.orders
    _ ≤ _ := by
      rw [Nat.cast_add]; apply add_le_add_right
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := 8*s*q s) (n := b s))
  rcases h.branch with ⟨k₀, hk, hv, hp⟩ | ⟨k, proxies, retired, hk, hpr, hv, hr, hp⟩
  · exact small_branch_price sc hC hA hk (Nat.cast_le.mpr hv) h.edges hp hm
  · apply (large_branch_price sc hC hW hU hk hpr hv hr h.edges hp hm).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact factor_mono (by gcongr; linarith) _

/-- Whole-partition lifting data with a separate budget for each occurrence
of a child. The graph work should establish this together with the ledger. -/
structure CoverLift (E : Edges) (L : List (VSet × Edges)) (p : ℝ) : Prop where
  on_parts : ∀ H ∈ L, On H.1 H.2
  lift : ∀ costs : List ℝ, List.Forall₂ (fun (H : VSet × Edges) t => Cover H.2 t) L costs →
    Cover E (p + costs.sum)

theorem cover_mono {E : Edges} {a b : ℝ} (h : Cover E a) (hab : a ≤ b) : Cover E b := by
  obtain ⟨D, ha, he, hc⟩ := h
  exact ⟨D, ha, he, hc.trans hab⟩

/-- The elementary bounded-order base bound uses a singleton for each edge. -/
theorem cover_single_edges {S : VSet} {E : Edges} (h : On S E) : Cover E ((S.card : ℝ)*S.card) := by
  let piece (e : Edge) : Edges := {e}
  have hsub : E ⊆ Finset.image₂ Sym2.mk S S := by
    intro e
    induction e using Sym2.inductionOn with | hf x y =>
      intro he; exact Finset.mem_image₂_of_mem (h he).1 (h he).2.1
  have bound := (Finset.card_le_card hsub).trans (Finset.card_image₂_le Sym2.mk S S)
  refine ⟨E.val.map piece, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hP
    induction e using Sym2.inductionOn with | hf x y => exact Or.inl ⟨x, y, (h he).2.2, rfl⟩
  · simp only [Multiset.bind_map, piece, Finset.singleton_val]
    simpa using Multiset.bind_singleton E.val id
  · rw [Multiset.card_map]; exact_mod_cast bound

/-- Graph-facing version of the priced recurrence. The conclusion is in the
form used by `EG.bridge`. The premises quantify only over **local** splits. -/
theorem cover_linear {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (step : ∀ᶠ s : ℕ in atTop, ∀ (S : VSet) (E : Edges), S.card = s → On S E →
      ∃ (L : List (VSet × Edges)) (p : ℝ), Ledger (fun H => H.1.card) C B s L p ∧ CoverLift E L p) :
    ∃ K ≥ (0 : ℝ), ∀ (S : VSet) (E : Edges), On S E → Cover E (K*S.card) := by
  let order (H : VSet × Edges) := H.1.card
  let Fits (H : VSet × Edges) (t : ℝ) := On H.1 H.2 → Cover H.2 t
  have mono : ∀ g {a b : ℝ}, Fits g a → a ≤ b → Fits g b := fun _ {_ _} f hab hg => cover_mono (f hg) hab
  have base (N : ℕ) : ∃ A : ℝ, ∀ g, order g < N → Fits g (A * order g) := by
    exact ⟨N, fun g hN hg => cover_mono (cover_single_edges hg)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN.le) (Nat.cast_nonneg _))⟩
  have r : ∀ᶠ s : ℕ in atTop, ∀ g, order g = s → LiftStep order Fits C B g := by
    filter_upwards [step] with s split g hs
    by_cases hg : On g.1 g.2
    · obtain ⟨L, p, hl, up⟩ := split g.1 g.2 hs hg
      refine ⟨L, p, hs ▸ hl, fun f h _ => up.lift (L.map f) ?_⟩
      exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun H hH => h H hH (up.on_parts H hH)))
    · refine ⟨[], 0, ⟨le_rfl, by simp, ?_⟩, fun _ _ h => (hg h).elim⟩
      simp only [mass, List.map_nil, List.sum_nil, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_factor hB _))
  obtain ⟨K, hK, hf⟩ := lift_linear mono hC hB base r
  exact ⟨K, hK.le, fun S E => hf (S,E)⟩

/-- The raw sparse ledgers (small or large union) plus local lifts suffice;
this version chooses the unit price and error coefficient internally. -/
theorem cover_linear_of_sparse_ledgers {A U M : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (step : ∀ᶠ s : ℕ in atTop, ∀ (S : VSet) (E : Edges), S.card = s → On S E →
      ∃ (L : List (VSet × Edges)) (p : ℝ) (v : ℕ) (m : ℝ),
        SparseLedger (fun H => H.1.card) A U M s L p v m ∧ CoverLift E L p) :
    ∃ K ≥ (0 : ℝ), ∀ (S : VSet) (E : Edges), On S E → Cover E (K*S.card) := by
  let C := max 1 (2*(1/2 + U*(1+M)))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  apply cover_linear (B := (A+1)/C+1) hC (by positivity)
  filter_upwards [step, tendsto_natCast_atTop_atTop.eventually (eventually_sparse_bounds one_pos)] with s h sc S E hs hg
  obtain ⟨L, p, v, m, data, up⟩ := h S E hs hg
  exact ⟨L, p, data.toLedger sc hC hA hU (le_max_right ..), up⟩

/-- One possible end-to-end analytic interface. The local construction may
use the entire parameter certificate and require any fixed lower bound `N`
on the ambient order. Promotion uses the explicit constant `M=P^8`.
There is no recursive or global bound among the assumptions on that construction. -/
theorem cover_linear_of_parameters {K P N : ℕ} {A U Y rStar c₀ c₁ : ℝ} (hP : K+2 ≤ P)
    (hc : 0 < c₁) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (split : ∀ (S : VSet) (E : Edges), N ≤ S.card → Parameters S.card Y 1 rStar c₀ c₁ K P → On S E →
      ∃ (L : List (VSet × Edges)) (p : ℝ) (v : ℕ) (m : ℝ),
        SparseLedger (fun H => H.1.card) A U ((P : ℝ)^8) S.card L p v m ∧ CoverLift E L p) :
    ∃ D ≥ (0 : ℝ), ∀ (S : VSet) (E : Edges), On S E → Cover E (D*S.card) := by
  apply cover_linear_of_sparse_ledgers (M := (P : ℝ)^8) hA hU
  filter_upwards [eventually_ge_atTop N, tendsto_natCast_atTop_atTop.eventually
    (eventually_parameters Y 1 rStar c₀ c₁ K P one_pos hc hP)] with s hN sc S E hs hg
  subst s
  exact split S E hN sc hg

end
end EG.Scales
