import FormalConjecturesUtil

/-!
# Elementary extremal-number asymptotic wrappers

Padding a host graph with isolated vertices preserves `H`-freeness **provided that
`H` has no isolated vertices**. This gives monotonicity in the number of host
vertices. A lower bound on a geometric subsequence then extends to all sufficiently
large host sizes. Positive eventual lower and upper bounds give `IsTheta`.

These are conditional wrappers, not a proof of the Bukh–Conlon lower bound or of
the full assertion in Erdős Problem 571.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos571.ExtremalAsymptotics

/- ## Padding by isolated vertices and relabelling -/

/-- Pushing a host graph along an injection only adds isolated vertices. If every
vertex of the forbidden graph has a neighbor, any forbidden copy in the padded
host would already lie in the original host. No finiteness assumption is needed. -/
theorem free_map_of_no_isolated {U V W : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (hH : ∀ v, ∃ w, H.Adj v w) (e : V ↪ W)
    (hG : H.Free G) : H.Free (G.map e) := by
  classical
  rintro ⟨f⟩
  have hrange : ∀ v : U, ∃ u : V, e u = f v := by
    intro v
    obtain ⟨w, hvw⟩ := hH v
    obtain ⟨u, _, _, hu, _⟩ := (SimpleGraph.map_adj e G _ _).mp (f.toHom.map_rel hvw)
    exact ⟨u, hu⟩
  choose g hg using hrange
  apply hG
  refine ⟨{
    toHom := { toFun := g, map_rel' := ?_ }
    injective' := ?_ }⟩
  · intro v w hvw
    have h := f.toHom.map_rel hvw
    change (G.map e).Adj (f v) (f w) at h
    rw [← hg v, ← hg w] at h
    exact SimpleGraph.map_adj_apply.mp h
  · intro v w hvw
    change g v = g w at hvw
    apply f.injective
    change f v = f w
    rw [← hg v, ← hg w, hvw]

/-- The no-isolated-vertices hypothesis is essential in the forward padding
implication; a forbidden graph with isolates can appear after padding. -/
theorem free_map_iff_of_no_isolated {U V W : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (hH : ∀ v, ∃ w, H.Adj v w) (e : V ↪ W) :
    H.Free (G.map e) ↔ H.Free G := by
  constructor
  · intro hG hcopy
    exact hG (hcopy.trans ⟨(SimpleGraph.Embedding.map e G).toCopy⟩)
  · exact free_map_of_no_isolated hH e

/-- The extremal number is nondecreasing in the host size when the forbidden graph
has no isolated vertices. In fact, the forbidden vertex type need not be finite. -/
theorem extremalNumber_monotone {V : Type*} (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) : Monotone (fun n : ℕ ↦ extremalNumber n H) := by
  classical
  intro m n hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  have h := card_edgeFinset_le_extremalNumber
    (free_map_of_no_isolated hH (Fin.castLEEmb hmn) hG)
  calc
    G.edgeFinset.card = (G.map (Fin.castLEEmb hmn)).edgeFinset.card := by
      convert! (SimpleGraph.card_edgeFinset_map (Fin.castLEEmb hmn) G).symm
    _ ≤ extremalNumber n H := by simpa only [Fintype.card_fin] using h

/-- Real-valued version of host-size monotonicity. -/
theorem extremalNumber_real_monotone {V : Type*} (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) :
    Monotone (fun n : ℕ ↦ (extremalNumber n H : ℝ)) := by
  intro m n hmn
  exact Nat.cast_le.mpr (extremalNumber_monotone H hH hmn)

/-- Relabel a finite forbidden graph by `Fin`, without changing ordinary (not
necessarily induced) containment or its extremal number. -/
noncomputable def finRelabel {V : Type*} [Fintype V] (H : SimpleGraph V) :
    SimpleGraph (Fin (Fintype.card V)) := H.map (Fintype.equivFin V)

/-- The canonical graph isomorphism to the `Fin` relabelling. -/
noncomputable def finRelabelIso {V : Type*} [Fintype V] (H : SimpleGraph V) :
    H ≃g finRelabel H := SimpleGraph.Iso.map (Fintype.equivFin V) H

@[simp] theorem extremalNumber_finRelabel {V : Type*} [Fintype V]
    (H : SimpleGraph V) (n : ℕ) : extremalNumber n (finRelabel H) = extremalNumber n H :=
  (extremalNumber_congr_right (finRelabelIso H)).symm

@[simp] theorem finRelabel_isBipartite_iff {V : Type*} [Fintype V]
    (H : SimpleGraph V) : (finRelabel H).IsBipartite ↔ H.IsBipartite :=
  (SimpleGraph.colorable_congr (finRelabelIso H)).symm

/-- Relabelling preserves the hypothesis needed for safe isolate padding. -/
theorem finRelabel_no_isolated {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) : ∀ v, ∃ w, (finRelabel H).Adj v w := by
  intro v
  obtain ⟨u, rfl⟩ := (finRelabelIso H).surjective v
  obtain ⟨w, huw⟩ := hH u
  exact ⟨(finRelabelIso H) w, (finRelabelIso H).map_adj_iff.mpr huw⟩

/-- Every finite graph can be relabelled on exactly `Nat.card V` vertices, even
when only a `Finite` instance (rather than a chosen `Fintype`) is available. -/
theorem exists_fin_graph_iso {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ G : SimpleGraph (Fin (Nat.card V)), Nonempty (H ≃g G) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact ⟨finRelabel H, ⟨finRelabelIso H⟩⟩

/- ## Interpolating a geometric subsequence -/

/-- Every `n ≥ A * B^K` lies between two consecutive terms of the geometric
subsequence, with the lower index at least `K`. The proof uses the integer
logarithm of `n / A`, so no rounding of real powers is involved. -/
theorem exists_geometric_bracket {A B K n : ℕ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hn : A * B ^ K ≤ n) :
    ∃ k : ℕ, K ≤ k ∧ A * B ^ k ≤ n ∧ n < A * B ^ (k + 1) := by
  have hA0 : 0 < A := hA
  have hB1 : 1 < B := hB
  have hdiv : B ^ K ≤ n / A := (Nat.le_div_iff_mul_le hA0).mpr (by
    simpa only [Nat.mul_comm] using hn)
  have hdiv0 : n / A ≠ 0 := ne_of_gt ((pow_pos (by omega : 0 < B) K).trans_le hdiv)
  refine ⟨Nat.log B (n / A), Nat.le_log_of_pow_le hB1 hdiv, ?_, ?_⟩
  · have h := (Nat.le_div_iff_mul_le hA0).mp (Nat.pow_log_le_self B hdiv0)
    simpa only [Nat.mul_comm] using h
  · have h := (Nat.div_lt_iff_lt_mul hA0).mp (Nat.lt_pow_succ_log_self hB1 (n / A))
    simpa only [Nat.mul_comm, Nat.succ_eq_add_one] using h

/-- Quantitative geometric interpolation. The threshold is `A * B^K` and the
new lower-bound constant is exactly `C / B^α`. The function itself need not be
nonnegative: monotonicity and the assumed subsequence lower bound suffice. -/
theorem rpow_lower_of_geometric {f : ℕ → ℝ} (hf : Monotone f)
    {A B K : ℕ} {C α : ℝ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ k, K ≤ k → C * (A * B ^ k : ℕ) ^ α ≤ f (A * B ^ k))
    {n : ℕ} (hn : A * B ^ K ≤ n) :
    C / (B : ℝ) ^ α * (n : ℝ) ^ α ≤ f n := by
  obtain ⟨k, hk, hkn, hnk⟩ := exists_geometric_bracket hA hB hn
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hBp : 0 < (B : ℝ) ^ α := Real.rpow_pos_of_pos hB0 α
  have hscale : (n : ℝ) ≤ (B : ℝ) * (A * B ^ k : ℕ) := by
    have hnat : n ≤ B * (A * B ^ k) := by
      calc
        n ≤ A * B ^ (k + 1) := hnk.le
        _ = B * (A * B ^ k) := by rw [pow_succ]; ac_rfl
    exact_mod_cast hnat
  have hpow : (n : ℝ) ^ α ≤ (B : ℝ) ^ α * (A * B ^ k : ℕ) ^ α := by
    calc
      (n : ℝ) ^ α ≤ ((B : ℝ) * (A * B ^ k : ℕ)) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hscale hα
      _ = (B : ℝ) ^ α * (A * B ^ k : ℕ) ^ α :=
        Real.mul_rpow hB0.le (Nat.cast_nonneg _)
  calc
    C / (B : ℝ) ^ α * (n : ℝ) ^ α ≤
        C / (B : ℝ) ^ α * ((B : ℝ) ^ α * (A * B ^ k : ℕ) ^ α) :=
      mul_le_mul_of_nonneg_left hpow (div_pos hC hBp).le
    _ = C * (A * B ^ k : ℕ) ^ α := by
      rw [← mul_assoc, div_mul_cancel₀ _ hBp.ne']
    _ ≤ f (A * B ^ k) := hbound k hk
    _ ≤ f n := hf hkn

/-- An eventual power lower bound on `A * B^k` extends to all large natural
numbers, with explicit loss `B^α` in the constant. -/
theorem eventually_rpow_lower_of_geometric {f : ℕ → ℝ} (hf : Monotone f)
    {A B : ℕ} {C α : ℝ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ᶠ k : ℕ in atTop, C * (A * B ^ k : ℕ) ^ α ≤ f (A * B ^ k)) :
    ∀ᶠ n : ℕ in atTop, C / (B : ℝ) ^ α * (n : ℝ) ^ α ≤ f n := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hbound
  exact eventually_atTop.mpr ⟨A * B ^ K, fun _ hn ↦
    rpow_lower_of_geometric hf hA hB hC hα hK hn⟩

/-- The usual existential-constant formulation of geometric-subsequence
`Ω` interpolation (equivalently, a reverse `IsBigO` bound). -/
theorem exists_pos_eventually_rpow_lower_of_geometric {f : ℕ → ℝ} (hf : Monotone f)
    {A B : ℕ} {C α : ℝ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ᶠ k : ℕ in atTop, C * (A * B ^ k : ℕ) ^ α ≤ f (A * B ^ k)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n := by
  refine ⟨C / (B : ℝ) ^ α, div_pos hC (Real.rpow_pos_of_pos ?_ α),
    eventually_rpow_lower_of_geometric hf hA hB hC hα hbound⟩
  exact_mod_cast (by omega : 0 < B)

/- ## Dyadic field-size and rational-density formulations -/

/-- The host sizes `2 * q^b` with `q = 2^k` form a geometric subsequence of
ratio `2^b`. The condition `b ≥ 1` ensures that these sizes are unbounded. -/
theorem exists_pos_eventually_rpow_lower_of_dyadic {f : ℕ → ℝ} (hf : Monotone f)
    {b : ℕ} {C α : ℝ} (hb : 1 ≤ b) (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ᶠ k : ℕ in atTop,
      C * (2 * (2 ^ k) ^ b : ℕ) ^ α ≤ f (2 * (2 ^ k) ^ b)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n := by
  have hbase : 2 ≤ (2 : ℕ) ^ b := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  apply exists_pos_eventually_rpow_lower_of_geometric hf (by decide : 1 ≤ 2) hbase hC hα
  filter_upwards [hbound] with k hk
  simpa only [pow_right_comm (2 : ℕ) b k] using hk

/-- Convert an edge bound `C * q^(b*α)` at size `2 * q^b`, for dyadic `q`,
into an all-size power lower bound. No assertion about the existence of graphs
or finite fields is hidden in this purely numerical wrapper. -/
theorem exists_pos_eventually_rpow_lower_of_dyadic_monomial {f : ℕ → ℝ}
    (hf : Monotone f) {b : ℕ} {C α : ℝ}
    (hb : 1 ≤ b) (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ) ^ ((b : ℝ) * α) ≤ f (2 * (2 ^ k) ^ b)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n := by
  have h2p : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hpow (q : ℕ) : ((2 * q ^ b : ℕ) : ℝ) ^ α =
      (2 : ℝ) ^ α * (q : ℝ) ^ ((b : ℝ) * α) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg (Nat.cast_nonneg q) b),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
  apply exists_pos_eventually_rpow_lower_of_dyadic hf hb (div_pos hC h2p) hα
  filter_upwards [hbound] with k hk
  calc
    C / (2 : ℝ) ^ α * (2 * (2 ^ k) ^ b : ℕ) ^ α =
        C / (2 : ℝ) ^ α * ((2 : ℝ) ^ α * ((2 ^ k : ℕ) : ℝ) ^ ((b : ℝ) * α)) :=
      congrArg (C / (2 : ℝ) ^ α * ·) (hpow (2 ^ k))
    _ = C * ((2 ^ k : ℕ) : ℝ) ^ ((b : ℝ) * α) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h2p.ne']
    _ ≤ f (2 * (2 ^ k) ^ b) := hk

/-- A dyadic lower bound `C * q^(2*b-a)` at host size `2 * q^b` gives
`Ω(n^(2-a/b))`. The assumption `a ≤ 2*b` both prevents truncated natural
subtraction from changing the exponent and makes the real exponent nonnegative. -/
theorem exists_pos_eventually_rpow_lower_of_dyadic_nat {f : ℕ → ℝ}
    (hf : Monotone f) {a b : ℕ} {C : ℝ}
    (hb : 1 ≤ b) (hab : a ≤ 2 * b) (hC : 0 < C)
    (hbound : ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ) ^ (2 * b - a) ≤ f (2 * (2 ^ k) ^ b)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)) ≤ f n := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  have habR : (a : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hab
  have hα : 0 ≤ 2 - (a : ℝ) / (b : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hb0).mpr habR)
  have hexp : (b : ℝ) * (2 - (a : ℝ) / (b : ℝ)) = ((2 * b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub hab]
    push_cast
    field_simp
  apply exists_pos_eventually_rpow_lower_of_dyadic_monomial hf hb hC hα
  filter_upwards [hbound] with k hk
  simpa only [hexp, Real.rpow_natCast] using hk

/-- Rational-density version of the dyadic wrapper. For positive `a` and
`ρ = b/a > 1`, the natural edge exponent `2*b-a` gives the desired real
exponent `2 - 1/ρ`. Only the numerical lower bound is assumed. -/
theorem exists_pos_eventually_rpow_lower_of_dyadic_density {f : ℕ → ℝ}
    (hf : Monotone f) {a b : ℕ} {C : ℝ} {ρ : ℚ}
    (ha : 1 ≤ a) (hρ : 1 < ρ) (hρeq : ρ = (b : ℚ) / (a : ℚ)) (hC : 0 < C)
    (hbound : ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ) ^ (2 * b - a) ≤ f (2 * (2 ^ k) ^ b)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - 1 / (ρ : ℝ)) ≤ f n := by
  have ha0 : (0 : ℚ) < a := by exact_mod_cast (show 0 < a from ha)
  have habQ : (a : ℚ) < b := by
    have h := (lt_div_iff₀ ha0).mp (hρeq ▸ hρ)
    simpa only [one_mul] using h
  have hab : a < b := by exact_mod_cast habQ
  have hexp : (2 : ℝ) - 1 / (ρ : ℝ) = 2 - (a : ℝ) / (b : ℝ) := by
    rw [hρeq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, one_div_div]
  simpa only [hexp] using
    exists_pos_eventually_rpow_lower_of_dyadic_nat hf (by omega : 1 ≤ b)
      (by omega : a ≤ 2 * b) hC hbound

/- ## From eventual inequalities to asymptotic notation -/

/-- For eventually nonnegative real functions, positive eventual two-sided
multiplicative bounds imply `IsTheta`, with no continuity hypotheses. -/
theorem isTheta_of_eventually_nonneg_bounds {ι : Type*} {l : Filter ι}
    {f g : ι → ℝ} {c C : ℝ}
    (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 ≤ g x)
    (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ᶠ x in l, c * g x ≤ f x)
    (hupper : ∀ᶠ x in l, f x ≤ C * g x) : IsTheta l f g := by
  constructor
  · apply isBigO_iff'.mpr
    refine ⟨C, hC, ?_⟩
    filter_upwards [hf, hg, hupper] with x hx hy h
    simpa only [Real.norm_of_nonneg hx, Real.norm_of_nonneg hy] using h
  · apply isBigO_iff''.mpr
    refine ⟨c, hc, ?_⟩
    filter_upwards [hf, hg, hlower] with x hx hy h
    simpa only [Real.norm_of_nonneg hx, Real.norm_of_nonneg hy] using h

/-- A positive eventual power lower bound is an `Ω` bound, expressed using
Mathlib's reverse `IsBigO`. No separate sign assumption on `f` is needed. -/
theorem isBigO_rpow_of_eventually_lower {f : ℕ → ℝ} {c α : ℝ}
    (hc : 0 < c) (hlower : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n) :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ α) f := by
  apply isBigO_iff''.mpr
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlower] with n hn
  have hp : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  have hf : 0 ≤ f n := (mul_nonneg hc.le hp).trans hn
  simpa only [Real.norm_of_nonneg hp, Real.norm_of_nonneg hf] using hn

/-- Geometric interpolation stated directly as a reverse `IsBigO` bound. -/
theorem isBigO_rpow_of_geometric {f : ℕ → ℝ} (hf : Monotone f)
    {A B : ℕ} {C α : ℝ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ᶠ k : ℕ in atTop, C * (A * B ^ k : ℕ) ^ α ≤ f (A * B ^ k)) :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ α) f := by
  obtain ⟨c, hc, hlower⟩ :=
    exists_pos_eventually_rpow_lower_of_geometric hf hA hB hC hα hbound
  exact isBigO_rpow_of_eventually_lower hc hlower

/-- Convert positive all-size eventual bounds for an extremal number to `Θ`.
Unlike the interpolation lemmas, this conversion does not need a no-isolates
hypothesis, nor a nonnegative exponent: both bounds are already supplied. -/
theorem extremalNumber_isTheta_of_bounds {V : Type*} (H : SimpleGraph V)
    {c C α : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlower : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ))
    (hupper : ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ α) :
    IsTheta atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ α) :=
  isTheta_of_eventually_nonneg_bounds
    (Eventually.of_forall fun n ↦ Nat.cast_nonneg (extremalNumber n H))
    (Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) α)
    hc hC hlower hupper

/- ## Ready-to-use extremal-number wrappers -/

/-- Transfer a real lower bound on a finite `H`-free host's edge count to the
extremal number. The host need not already be labelled by `Fin n`. -/
theorem le_extremalNumber_of_free {U V : Type*} [Fintype U]
    {G : SimpleGraph U} [DecidableRel G.Adj] {H : SimpleGraph V}
    {n : ℕ} {L : ℝ} (hcard : Fintype.card U = n) (hfree : H.Free G)
    (hL : L ≤ (G.edgeFinset.card : ℝ)) : L ≤ (extremalNumber n H : ℝ) := by
  have h := card_edgeFinset_le_extremalNumber hfree
  rw [hcard] at h
  exact hL.trans (Nat.cast_le.mpr h)

/-- An eventual geometric-subsequence lower bound for a forbidden graph with
no isolated vertices extends to an eventual lower bound at every host size. -/
theorem extremalNumber_eventually_lower_of_geometric {V : Type*} (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) {A B : ℕ} {C α : ℝ}
    (hA : 1 ≤ A) (hB : 2 ≤ B) (hC : 0 < C) (hα : 0 ≤ α)
    (hbound : ∀ᶠ k : ℕ in atTop,
      C * (A * B ^ k : ℕ) ^ α ≤ (extremalNumber (A * B ^ k) H : ℝ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ (extremalNumber n H : ℝ) :=
  exists_pos_eventually_rpow_lower_of_geometric
    (extremalNumber_real_monotone H hH) hA hB hC hα hbound

/-- A geometric lower bound and an all-size eventual upper bound suffice for
`Θ`, provided that the forbidden graph has no isolated vertices. -/
theorem extremalNumber_isTheta_of_geometric {V : Type*} (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) {A B : ℕ} {C D α : ℝ}
    (hA : 1 ≤ A) (hB : 2 ≤ B) (hC : 0 < C) (hD : 0 < D) (hα : 0 ≤ α)
    (hlower : ∀ᶠ k : ℕ in atTop,
      C * (A * B ^ k : ℕ) ^ α ≤ (extremalNumber (A * B ^ k) H : ℝ))
    (hupper : ∀ᶠ n : ℕ in atTop, (extremalNumber n H : ℝ) ≤ D * (n : ℝ) ^ α) :
    IsTheta atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  obtain ⟨c, hc, h⟩ := extremalNumber_eventually_lower_of_geometric H hH hA hB hC hα hlower
  exact extremalNumber_isTheta_of_bounds H hc hD h hupper

/-- All-size extremal lower bound from dyadic hosts `2*q^b` with at least
`C*q^(2*b-a)` edges, for rational density `ρ = b/a > 1`. The no-isolates
assumption is explicit and cannot in general be dropped. -/
theorem extremalNumber_eventually_lower_of_dyadic_density {V : Type*}
    (H : SimpleGraph V) (hH : ∀ v, ∃ w, H.Adj v w)
    {a b : ℕ} {C : ℝ} {ρ : ℚ} (ha : 1 ≤ a)
    (hρ : 1 < ρ) (hρeq : ρ = (b : ℚ) / (a : ℚ)) (hC : 0 < C)
    (hbound : ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ) ^ (2 * b - a) ≤
        (extremalNumber (2 * (2 ^ k) ^ b) H : ℝ)) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (2 - 1 / (ρ : ℝ)) ≤ (extremalNumber n H : ℝ) :=
  exists_pos_eventually_rpow_lower_of_dyadic_density
    (extremalNumber_real_monotone H hH) ha hρ hρeq hC hbound

/-- Conditional `Θ` wrapper in the rational-density notation. This theorem
assumes, rather than asserts, the dyadic lower bound and the eventual upper bound. -/
theorem extremalNumber_isTheta_of_dyadic_density {V : Type*}
    (H : SimpleGraph V) (hH : ∀ v, ∃ w, H.Adj v w)
    {a b : ℕ} {C D : ℝ} {ρ : ℚ} (ha : 1 ≤ a)
    (hρ : 1 < ρ) (hρeq : ρ = (b : ℚ) / (a : ℚ)) (hC : 0 < C) (hD : 0 < D)
    (hlower : ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ) ^ (2 * b - a) ≤
        (extremalNumber (2 * (2 ^ k) ^ b) H : ℝ))
    (hupper : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n H : ℝ) ≤ D * (n : ℝ) ^ (2 - 1 / (ρ : ℝ))) :
    IsTheta atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (ρ : ℝ))) := by
  obtain ⟨c, hc, h⟩ :=
    extremalNumber_eventually_lower_of_dyadic_density H hH ha hρ hρeq hC hlower
  exact extremalNumber_isTheta_of_bounds H hc hD h hupper

/-- Relabelling a finite forbidden graph preserves its extremal asymptotic law. -/
@[simp] theorem isTheta_extremalNumber_finRelabel_iff {V : Type*} [Fintype V]
    (H : SimpleGraph V) (α : ℝ) :
    IsTheta atTop (fun n : ℕ ↦ (extremalNumber n (finRelabel H) : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ α) ↔
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  simp only [extremalNumber_finRelabel]

/-- Package an already-proved asymptotic law for a finite bipartite graph in the
usual existential form over `Fin`. This makes no graph-existence claim beyond
the supplied graph and its supplied asymptotic law. -/
theorem exists_fin_bipartite_isTheta {V : Type*} [Finite V] (H : SimpleGraph V)
    {α : ℝ} (hbip : H.IsBipartite)
    (hθ : IsTheta atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ α)) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
        (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  let _ := Fintype.ofFinite V
  exact ⟨Fintype.card V, finRelabel H, (finRelabel_isBipartite_iff H).mpr hbip,
    (isTheta_extremalNumber_finRelabel_iff H α).mpr hθ⟩

end Erdos571.ExtremalAsymptotics
