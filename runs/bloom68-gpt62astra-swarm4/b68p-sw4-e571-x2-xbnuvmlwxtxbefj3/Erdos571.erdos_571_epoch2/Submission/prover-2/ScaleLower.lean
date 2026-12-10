import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# Lower bounds from graphs at dyadic field sizes

A bound at `2 * Q^b` vertices, where `Q = 2^(m+1)`, can be interpolated to all
sufficiently large vertex counts: consecutive vertex scales differ by the fixed factor `2^b`.
We separate this interpolation from padding a graph by isolated vertices.
-/

open Filter SimpleGraph Asymptotics

namespace Erdos571

variable {W : Type*} {H : SimpleGraph W}

/-- Adding isolated vertices to the host cannot create a copy of `H` if every vertex
of `H` is incident to an edge. -/
private theorem free_map_of_no_isolates {V V' : Type*} {G : SimpleGraph V}
    (hH : ∀ w, ¬ H.IsIsolated w) (hG : H.Free G) (e : V ↪ V') : H.Free (G.map e) := by
  rintro ⟨c⟩
  have hrange (w : W) : ∃ v, e v = c w := by
    obtain ⟨w', hww'⟩ := exists_adj_iff_not_isIsolated.mpr (hH w)
    obtain ⟨v, _, _, hv, _⟩ := (map_adj e G _ _).mp (c.toHom.map_adj hww')
    exact ⟨v, hv⟩
  choose f hf using hrange
  apply hG
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro w w' hww'
    apply (map_adj_apply (G := G) (f := e)).mp
    rw [hf, hf]
    exact c.toHom.map_adj hww'
  · intro w w' h
    exact c.injective ((hf w).symm.trans ((congrArg e h).trans (hf w')))

/-- The padding property for a forbidden graph without isolated vertices. -/
theorem extremalNumber_padding_of_no_isolates (hH : ∀ w, ¬ H.IsIsolated w) :
    ∀ m n : ℕ, m ≤ n → extremalNumber m H ≤ extremalNumber n H := by
  intro m n hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hG
  have h := card_edgeFinset_le_extremalNumber (free_map_of_no_isolates hH hG (Fin.castLEEmb hmn))
  rw [← card_edgeFinset_map (Fin.castLEEmb hmn) G]
  rw [Fintype.card_fin] at h
  convert! h using 1
  congr!

/-- Field size in epoch `m`. -/
abbrev epochQ (m : ℕ) : ℕ := 2 ^ (m + 1)

/-- Beyond `u M`, each integer lies in an interval `[u m, u (m+1))` with `M ≤ m`. -/
private lemma between_scales {u : ℕ → ℕ} (hu : StrictMono u) {M n : ℕ} (hn : u M ≤ n) :
    ∃ m ≥ M, u m ≤ n ∧ n < u (m + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨M, le_rfl, le_rfl, hu M.lt_succ_self⟩
  | succ n _ ih =>
    obtain ⟨m, hm, hlo, hhi⟩ := ih
    rcases (Nat.succ_le_of_lt hhi).lt_or_eq with h | h
    · exact ⟨m, hm, hlo.trans n.le_succ, h⟩
    · exact ⟨m + 1, hm.trans m.le_succ, h.ge, h.trans_lt (hu (m + 1).lt_succ_self)⟩

/-- Interpolate a lower bound at dyadic epochs. Only *eventual* padding is needed,
and `s` can even be zero. -/
theorem isBigO_extremalNumber_of_eventual_padding {b s : ℕ} (hb : 0 < b)
    (hpad : ∀ᶠ k : ℕ in atTop, ∀ n ≥ k, extremalNumber k H ≤ extremalNumber n H)
    (hscale : ∀ᶠ m : ℕ in atTop,
      epochQ m ^ (b + s) ≤ extremalNumber (2 * epochQ m ^ b) H) :
    (fun n : ℕ => (n : ℝ) ^ ((b + s : ℝ) / b)) =O[atTop]
      (fun n => (extremalNumber n H : ℝ)) := by
  let u (m : ℕ) := 2 * epochQ m ^ b
  have hu : StrictMono u := fun i j hij => Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.succ_lt_succ hij)) hb.ne')
    (by decide)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hscale.and (hu.tendsto_atTop.eventually hpad))
  let a : ℝ := (b + s : ℝ) / b
  let D : ℕ := 2 * 2 ^ b
  refine isBigO_iff.mpr ⟨(D : ℝ) ^ a, eventually_atTop.mpr ⟨u M, ?_⟩⟩
  intro n hn
  obtain ⟨m, hm, hlo, hhi⟩ := between_scales hu hn
  have hedge : epochQ m ^ (b + s) ≤ extremalNumber n H :=
    (hM m hm).1.trans ((hM m hm).2 n hlo)
  -- The next vertex scale bounds `n` from above in terms of the current field size.
  have hnext : u (m + 1) = D * epochQ m ^ b := by
    change 2 * (2 ^ ((m + 1) + 1)) ^ b = (2 * 2 ^ b) * (2 ^ (m + 1)) ^ b
    rw [pow_succ' 2 (m + 1), mul_pow, mul_assoc]
  have hn' : (n : ℝ) ≤ (D : ℝ) * (epochQ m : ℝ) ^ b := by
    exact_mod_cast hhi.le.trans_eq hnext
  have hba : (b : ℝ) * a = ((b + s : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')
  have hpow : ((epochQ m : ℝ) ^ b) ^ a = (epochQ m : ℝ) ^ (b + s) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _) b a, hba, Real.rpow_natCast]
  change ‖(n : ℝ) ^ a‖ ≤ (D : ℝ) ^ a * ‖(extremalNumber n H : ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ ((D : ℝ) * (epochQ m : ℝ) ^ b) ^ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn' (by dsimp [a]; positivity)
    _ = (D : ℝ) ^ a * (epochQ m : ℝ) ^ (b + s) := by
      rw [Real.mul_rpow (Nat.cast_nonneg D) (by positivity), hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hedge) (Real.rpow_nonneg (Nat.cast_nonneg D) a)

/-- Direct dyadic bound with the all-vertex-counts padding property. -/
theorem isBigO_extremalNumber_of_dyadic_bounds {b s : ℕ} (hb : 0 < b)
    (hpad : ∀ m n : ℕ, m ≤ n → extremalNumber m H ≤ extremalNumber n H)
    (hscale : ∀ᶠ m : ℕ in atTop,
      epochQ m ^ (b + s) ≤ extremalNumber (2 * epochQ m ^ b) H) :
    (fun n : ℕ => (n : ℝ) ^ ((b + s : ℝ) / b)) =O[atTop]
      (fun n => (extremalNumber n H : ℝ)) :=
  isBigO_extremalNumber_of_eventual_padding hb (Eventually.of_forall hpad) hscale

open scoped Classical in
/-- Witness-graph form: the `H`-free graph at an epoch need not have exactly
`2 * Q^b` vertices; any `k ≤ 2 * Q^b` suffices when `H` has no isolated vertices. -/
theorem isBigO_extremalNumber_of_dyadic_graphs {b s : ℕ} (hb : 0 < b)
    (hH : ∀ w, ¬ H.IsIsolated w)
    (hgraphs : ∀ᶠ m : ℕ in atTop, ∃ k ≤ 2 * epochQ m ^ b, ∃ G : SimpleGraph (Fin k),
      H.Free G ∧ epochQ m ^ (b + s) ≤ G.edgeFinset.card) :
    (fun n : ℕ => (n : ℝ) ^ ((b + s : ℝ) / b)) =O[atTop]
      (fun n => (extremalNumber n H : ℝ)) := by
  have pad := extremalNumber_padding_of_no_isolates hH
  apply isBigO_extremalNumber_of_dyadic_bounds hb pad
  filter_upwards [hgraphs] with m hm
  obtain ⟨k, hk, G, hG, he⟩ := hm
  have hex : G.edgeFinset.card ≤ extremalNumber k H := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hG
  exact he.trans (hex.trans (pad _ _ hk))

/-- Global padding really can fail: the edgeless graph on three vertices is excluded by
`K₂` but is contained in every graph on three vertices. -/
theorem extremalNumber_edgeless_three :
    extremalNumber 2 (⊥ : SimpleGraph (Fin 3)) = 1 ∧
    extremalNumber 3 (⊥ : SimpleGraph (Fin 3)) = 0 := by
  classical
  have hfree : (⊥ : SimpleGraph (Fin 3)).Free (⊤ : SimpleGraph (Fin 2)) := by
    simp [Free, bot_isContained_iff_card_le]
  constructor
  · apply le_antisymm
    · simpa only [Fintype.card_fin] using
        (extremalNumber_le_iff (V := Fin 2) (⊥ : SimpleGraph (Fin 3)) 1).mpr
          (fun {G} _ _ => by simpa using G.card_edgeFinset_le_card_choose_two)
    · simpa only [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_self] using
        card_edgeFinset_le_extremalNumber hfree
  · apply Nat.eq_zero_of_le_zero
    simpa only [Fintype.card_fin] using
      (extremalNumber_le_iff (V := Fin 3) (⊥ : SimpleGraph (Fin 3)) 0).mpr
        (fun {_} _ hG => (hG (bot_isContained_iff_card_le.mpr le_rfl)).elim)

end Erdos571
