import Submission.ClusterDefs
import Submission.Pools184Edges
import Submission.Pools184Estimates

/-!
# Existence of the routing edge pools

Independently color every unordered pair of `U` uniformly in `Fin (s^16)`.
The tests are indexed by one `(core, color)` for expansion, or by `Unit`
for hereditary sparsity. Both kinds of test have a common summable budget.
-/

namespace EG184.Routing

open PoolSampling

universe u v

private theorem core_factor {s h : ℕ} (h1 : 1 ≤ s) (hh : s^999 ≤ h) :
    (s : ℝ)^983 ≤ (h : ℝ)^(63/64 : ℝ) := by
  calc
    _ ≤ (s : ℝ)^((999 : ℝ)*(63/64)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ (s : ℝ) by exact_mod_cast h1)
        (by norm_num : (983 : ℝ) ≤ 999*(63/64))
    _ = ((s : ℝ)^999)^(63/64 : ℝ) := by rw [Real.rpow_mul (Nat.cast_nonneg _)]; norm_cast
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by norm_num)

/-- Explicit uniform cutoff. The proof does not need the lower bound on
`U.card` or the absence of loops. -/
theorem exists_pools_of_large {s : ℕ} (hs : 10000 ≤ s) {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V)
    (hN : U.card ≤ s^1001) (hI : Fintype.card I ≤ s^2)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) (hCU : ∀ i, C i ⊆ U)
    (hsize : ∀ i, s^999 ≤ (C i).card) (hEU : supported E U)
    (hexp : ∀ i, expands E (C i) (((C i).card : ℝ)^(63/64 : ℝ))) : ∃ H, Pools E C H s := by
  classical
  have hq : 3 ≤ s^16 := (show 3 ≤ s by omega).trans (Nat.le_pow (by decide))
  let _ : NeZero (s^16) := ⟨by omega⟩
  let code : Col ↪ Fin (s^16) := Fin.castLEEmb hq
  let L := Finset.univ.map code
  have hL : L.card ≤ 3 := by simp [L, Col]
  have hEU' : E ⊆ U.sym2 := fun e he ↦ Finset.mem_sym2_iff.mpr (hEU e he)
  let B (i : I) (X : Finset V) := trials U (cut E X (C i \ X))
  have hcuts (i : I) (X : Finset V) (hX : X ⊆ C i) (hhalf : 2 * X.card ≤ (C i).card) :
      s^983 * X.card ≤ (B i X).card := by
    have hsub : cut E X (C i \ X) ⊆ U.sym2 := (Finset.filter_subset _ _).trans hEU'
    dsimp only [B]
    rw [card_trials hsub]
    have hmul := mul_le_mul_of_nonneg_right (core_factor (by omega) (hsize i)) (Nat.cast_nonneg (α := ℝ) X.card)
    exact_mod_cast hmul.trans (hexp i X hX hhalf)
  let Bad : ((I × Col) ⊕ Unit) → Finset V → (U.sym2 → Fin (s^16)) → Prop
    | .inl (i,c), X, w => (X ⊆ C i ∧ 2 * X.card ≤ (C i).card) ∧ hits (B i X) {code c} w < s^940 * X.card
    | .inr _, X, w => 1024 * (X.card : ℝ)^(2 - 1/128 : ℝ) < (hits (trials U X.sym2) L w : ℝ)
  have hbad (z) (X : Finset V) (hX : X ⊆ U) (hk : 0 < X.card) : prob (Bad z X) ≤ rate s X.card := by
    rcases z with ⟨i,c⟩ | u
    · by_cases hv : X ⊆ C i ∧ 2 * X.card ≤ (C i).card
      · exact cut_tail (s := s) (k := X.card) hs (B i X) {code c} (Finset.card_singleton _)
          (hcuts i X hv.1 hv.2) (Bad (.inl (i,c)) X) fun _ hw ↦ hw.2
      · have hno (w) : ¬ Bad (.inl (i,c)) X w := fun hw ↦ hv hw.1
        simp only [prob, avg, indic, if_neg (hno _), Finset.sum_const_zero, zero_div]
        dsimp [rate]; positivity
    · exact density_tail hs hk ((Finset.card_le_card hX).trans hN) (trials U X.sym2) L hL
        (vertex_trials_bound U X) (Bad (.inr u) X) fun _ hw ↦ hw
  have hz : Fintype.card ((I × Col) ⊕ Unit) ≤ s^3 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Col, Fintype.card_fin, Fintype.card_unit]
    have hp : 0 < s^2 := pow_pos (by omega) _
    calc
      _ ≤ s^2 * 4 := by omega
      _ ≤ s^2 * s := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm
  obtain ⟨w, hw⟩ := exists_avoid U Bad (rate s) hbad (rate_budget hs hN hz)
  apply pools_of_samples U E C code w hd
  · intro i c X hX hhalf
    by_cases h0 : X.card = 0
    · simp [h0]
    · exact le_of_not_gt (fun hn ↦ hw (.inl (i,c)) X (hX.trans (hCU i)) (Nat.pos_of_ne_zero h0) ⟨⟨hX,hhalf⟩, hn⟩)
  · intro X hX
    by_cases h0 : X.card = 0
    · have hf : hits (trials U X.sym2) L w ≤ X.card^2 :=
        (hits_le_card _ _ _).trans (vertex_trials_bound U X)
      have he : hits (trials U X.sym2) L w = 0 := by simpa [h0] using hf
      change (hits (trials U X.sym2) L w : ℝ) ≤ _
      rw [he, Nat.cast_zero]; positivity
    · exact le_of_not_gt (hw (.inr ()) X hX (Nat.pos_of_ne_zero h0))

/-- For all sufficiently large scales the three disjoint expanding pools in
each core can be chosen with hereditarily sparse union. -/
theorem exists_pools : ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ {V : Type u} {I : Type v} [Fintype I]
    (U : Finset V) (E : Finset (Sym2 V)) (C : I → Finset V),
    s^1000 ≤ U.card → U.card ≤ s^1001 → Fintype.card I ≤ s^2 →
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) → (∀ i, C i ⊆ U) →
    (∀ i, s^999 ≤ (C i).card) → proper E → supported E U →
    (∀ i, expands E (C i) (((C i).card : ℝ)^(63/64 : ℝ))) → ∃ H, Pools E C H s := by
  refine ⟨10000, ?_⟩
  intro s hs V I inst U E C _hN hN hI hd hCU hsize _hp hEU hexp
  exact exists_pools_of_large hs U E C hN hI hd hCU hsize hEU hexp

end EG184.Routing
