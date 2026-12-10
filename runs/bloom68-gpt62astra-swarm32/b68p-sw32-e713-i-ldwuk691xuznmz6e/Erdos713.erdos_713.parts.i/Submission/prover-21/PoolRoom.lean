import Submission.PoolStamp

/-! # Headroom pruning with a positive density uniform in the codegree threshold -/

open Filter Finset SimpleGraph
open scoped Classical

namespace Erdos713.Reservoir

theorem eventual_room (B m c : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ ηmax > (0 : ℝ), ∀ η, 0 ≤ η → η ≤ ηmax → ∀ᶠ n : ℕ in atTop,
      ((B + m * (c * ⌈η * Real.sqrt n⌉₊) : ℕ) : ℝ) ≤ (ν/2)*Real.sqrt n := by
  let A : ℝ := (m : ℝ)*c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨ν/(4*(A+1)), by positivity, ?_⟩
  intro η he hem
  have hq : Tendsto (fun n : ℕ ↦ Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hq.eventually_ge_atTop (4*(B+A)/ν)] with n hn
  let q := Real.sqrt (n:ℝ)
  have q0 : 0 ≤ q := Real.sqrt_nonneg _
  have heq := (Nat.ceil_lt_add_one (mul_nonneg he q0)).le
  have hAη : A*η ≤ ν/4 := by
    have h := (le_div_iff₀ (by positivity)).mp hem
    nlinarith only [h, he]
  have hh := (div_le_iff₀ hν).mp hn
  change 4*((B:ℝ)+A) ≤ q*ν at hh
  push_cast
  change (B:ℝ) + (m:ℝ)*(c*⌈η*q⌉₊) ≤ ν/2*q
  rw [← mul_assoc]; change (B:ℝ)+A*⌈η*q⌉₊ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left heq hA, mul_le_mul_of_nonneg_right hAη q0, hh]

/-- `B` is the fixed base size, and `m` the active slot count. The same extraction, with
    only the rows of sufficient room retained, has an `η`-independent density lower bound. -/
theorem eventual_roomed_pools (p B m : ℕ) {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ ηmax : ℝ, 0 < ηmax ∧ ∀ η : ℝ, 0 < η → η ≤ ηmax →
      ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Fin n → Finset (Fin n)),
        (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
        (∀ a w, w ∉ T a → (G.neighborFinset a ∩ G.neighborFinset w).card ≤ ⌈η * Real.sqrt n⌉₊) →
        ε * (n : ℝ)^2 ≤ (richMass (fun a ↦ G.neighborFinset a) (Rich G T) : ℝ) →
        ∃ S : GraphPools G p (p*5*⌈η * Real.sqrt n⌉₊),
          ν * (n : ℝ) * Real.sqrt n ≤ ((∑ a, (S.prune (B+m*(p*5*⌈η * Real.sqrt n⌉₊)) a).card : ℕ) : ℝ) := by
  obtain ⟨ν,hν,e,he,hpool⟩ := eventual_graph_pools p hK hε
  obtain ⟨e',he',hroom⟩ := eventual_room B m (p*5) hν
  refine ⟨ν/2, by positivity,min e e', lt_min he he', fun η hη hη' ↦ ?_⟩
  filter_upwards [hpool η hη (le_min_iff.mp hη').1, hroom η hη.le (le_min_iff.mp hη').2] with n hn hr
  intro G _ T hd hm hmass
  obtain ⟨S,hS⟩ := hn G T hd hm hmass
  refine ⟨S,?_⟩
  let k := B+m*(p*5*⌈η*Real.sqrt n⌉₊)
  let s := ∑ a, (S.U a).card
  let s' := ∑ a, (S.prune k a).card
  have h := S.sum_le_pruned k
  have h' : (s : ℝ) ≤ (s':ℝ) + n*(k:ℝ) := by
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  change ν*(n:ℝ)*Real.sqrt n ≤ (s:ℝ) at hS
  change (k:ℝ) ≤ ν/2*Real.sqrt n at hr
  change ν/2*(n:ℝ)*Real.sqrt n ≤ (s':ℝ)
  nlinarith only [hS,h',mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n)]

end Erdos713.Reservoir
