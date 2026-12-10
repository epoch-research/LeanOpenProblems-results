import Submission.PinPattern
import Submission.TwoPinDichotomy
import Submission.Regularize

/-! Upper bound for a two-pin extension, given forcing in the rich and light cases. -/

open SimpleGraph

namespace Erdos571.TwoPin

/-- The edge-count alternative in the light case is incompatible with a sufficiently
large normalized minimum degree. The power left after cancellation is `s + 2 - β`. -/
private lemma light_count_impossible {s B K q d n m : ℕ} {β A D : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hbig : (B : ℝ) * A * (2 * (K : ℝ)) ^ (1 + β) < D)
    (hq : 0 < q) (hd : 0 < d)
    (hmin : D * (q : ℝ) ^ (1 / ((s : ℝ) + 2 - β)) ≤ (d : ℝ))
    (hn : n ≤ 2 * K * d) (hcount : d ^ (s + 3) ≤ B * q * m)
    (hm : (m : ℝ) ≤ A * (n : ℝ) ^ (1 + β)) : False := by
  let e := (s : ℝ) + 2 - β
  have he : 1 ≤ e := by dsimp [e]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have he₀ : 0 < e := zero_lt_one.trans_le he
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hlow : D * (q : ℝ) ≤ (d : ℝ) ^ e := calc
    D * (q : ℝ) ≤ D ^ e * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hD he) (Nat.cast_nonneg q)
    _ = (D * (q : ℝ) ^ (1 / e)) ^ e := by
      rw [Real.mul_rpow hD₀.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg q),
        one_div_mul_cancel he₀.ne', Real.rpow_one]
    _ ≤ (d : ℝ) ^ e := Real.rpow_le_rpow (by positivity) hmin he₀.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn' : (n : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) := by exact_mod_cast hn
  have hm' : (m : ℝ) ≤ A * ((2 * (K : ℝ)) ^ (1 + β) * (d : ℝ) ^ (1 + β)) := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) hd'.le]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' (by linarith)) hA)
  have hp : (d : ℝ) ^ (s + 3) = (d : ℝ) ^ e * (d : ℝ) ^ (1 + β) := by
    rw [← Real.rpow_add hd', ← Real.rpow_natCast (d : ℝ) (s + 3)]
    congr 1
    push_cast
    dsimp [e]
    ring
  have hup : (d : ℝ) ^ e * (d : ℝ) ^ (1 + β) ≤
      ((B : ℝ) * A * (2 * (K : ℝ)) ^ (1 + β) * (q : ℝ)) * (d : ℝ) ^ (1 + β) := calc
    _ = (d : ℝ) ^ (s + 3) := hp.symm
    _ ≤ (B : ℝ) * (q : ℝ) * (m : ℝ) := by exact_mod_cast hcount
    _ ≤ (B : ℝ) * (q : ℝ) * (A * ((2 * (K : ℝ)) ^ (1 + β) * (d : ℝ) ^ (1 + β))) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by ring
  have hupper := le_of_mul_le_mul_right hup (Real.rpow_pos_of_pos hd' (1 + β))
  exact (not_lt_of_ge (hlow.trans hupper))
    (mul_lt_mul_of_pos_right hbig (by exact_mod_cast hq : (0 : ℝ) < q))

/-- A bridge from the rich and light forcing statements to the new extremal exponent
`1 + 1 / (s + 2 - β)` for the pinned pattern. -/
theorem Pattern.pinned_upper_of_bridge {U E : Type} [Fintype U] [Fintype E]
    (p : Pattern U E) (s : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      (extremalNumber n p.graph : ℝ) ≤ A * (n : ℝ) ^ (1 + β))
    (hrich : ∀ K j c : ℕ, 2 ≤ j → j ≤ s + 1 → 0 < K → 0 < c → ∃ M req : ℕ,
      ∀ {q : ℕ} (G : SimpleGraph (Fin q)) [DecidableRel G.Adj] (d : ℕ),
        req ≤ d → G.maxDegree ≤ K * d → Rich G j d c M → p.pinned s ⊑ G)
    (hlight : ∀ C L : ℕ, ∃ B : ℕ, 0 < B ∧
      ∀ {q : ℕ} [NeZero q] (G : SimpleGraph (Fin q)) [DecidableRel G.Adj] (d : ℕ),
        0 < d → Light G (s + 1) d C L → p.pinned s ⊑ G ∨
          ∃ n m : ℕ, n ≤ 2 * G.maxDegree ∧ d ^ (s + 3) ≤ B * q * m ∧
            m ≤ extremalNumber n p.graph) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ n : ℕ, (extremalNumber n (p.pinned s) : ℝ) ≤
      A' * (n : ℝ) ^ (1 + 1 / ((s : ℝ) + 2 - β)) := by
  classical
  obtain ⟨A, hA, upper⟩ := hupper
  let u := 1 / ((s : ℝ) + 2 - β)
  have hu : 0 < u := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
  obtain ⟨K, hreg⟩ := exists_nat_gt (16 * (8 : ℝ) ^ (1 / u))
  have hK : 0 < K := by
    exact_mod_cast ((by positivity : (0 : ℝ) < 16 * (8 : ℝ) ^ (1 / u)).trans hreg)
  -- Totalize the demands before running the graph-independent dichotomy. Invalid
  -- lengths and densities cannot be returned by its rich alternative.
  have richData (j c : ℕ) : ∃ M req : ℕ, 2 ≤ j → j ≤ s + 1 → 0 < c →
      ∀ {q : ℕ} (G : SimpleGraph (Fin q)) [DecidableRel G.Adj] (d : ℕ),
        req ≤ d → G.maxDegree ≤ K * d → Rich G j d c M → p.pinned s ⊑ G := by
    by_cases h : 2 ≤ j ∧ j ≤ s + 1 ∧ 0 < c
    · obtain ⟨M, req, hf⟩ := hrich K j c h.1 h.2.1 hK h.2.2
      exact ⟨M, req, fun _ _ _ => hf⟩
    · exact ⟨0, 0, fun hj hj' hc => (h ⟨hj, hj', hc⟩).elim⟩
  choose M req rich using richData
  obtain ⟨L, C, d₀, _, _, hd₀, dich⟩ :=
    path_dichotomy.{0} (s + 1) K (by omega) hK M req
  obtain ⟨B, _, light⟩ := hlight C L
  let T := (B : ℝ) * A * (2 * (K : ℝ)) ^ (1 + β)
  let D := max T (max (d₀ : ℝ) 1) + 1
  have hT : T < D := (le_max_left T _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hbase : max (d₀ : ℝ) 1 ≤ D := (le_max_right ..).trans (by dsimp [D]; linarith)
  have hD₁ := (le_max_right (d₀ : ℝ) 1).trans hbase
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  refine ⟨4 * D, by positivity, fun n =>
    Regularize.extremalNumber_le_of_almost_regular (p.pinned s) hu hD ?_ n⟩
  intro q G hsize hmin hmax
  have hq : 0 < q := by exact_mod_cast (hD.trans hsize)
  have : NeZero q := ⟨hq.ne'⟩
  let d := G.minDegree
  have hqpow : 1 ≤ (q : ℝ) ^ u := Real.one_le_rpow (by exact_mod_cast hq) hu.le
  have hdco : D ≤ (d : ℝ) := (le_mul_of_one_le_right hD.le hqpow).trans hmin
  have hd₀' : d₀ ≤ d := by
    exact_mod_cast (((le_max_left (d₀ : ℝ) 1).trans hbase).trans hdco)
  have hΔ : G.maxDegree ≤ K * d := by
    exact_mod_cast (hmax.trans (mul_le_mul_of_nonneg_right hreg.le (Nat.cast_nonneg d)))
  rcases dich G d hd₀' hΔ le_rfl with ⟨j, hj, hjs, c, hc, hreq, hr⟩ | hl
  · exact rich j c hj hjs hc G d hreq hΔ hr
  · have hd : 0 < d := hd₀.trans_le hd₀'
    rcases light G d hd hl with hcopy | ⟨n, m, hn, hcount, hm⟩
    · exact hcopy
    · have hn' : n ≤ 2 * K * d := by simpa [mul_assoc] using hn.trans (Nat.mul_le_mul_left 2 hΔ)
      exact (light_count_impossible hβ hβ1 hA.le hD₁ hT hq hd hmin hn' hcount
        ((by exact_mod_cast hm : (m : ℝ) ≤ extremalNumber n p.graph).trans (upper n))).elim

end Erdos571.TwoPin
