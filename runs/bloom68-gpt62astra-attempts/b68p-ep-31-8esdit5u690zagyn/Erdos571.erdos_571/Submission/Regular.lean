import Submission.RegularCore

/-! # Almost regularization for extremal numbers

The Erdős–Simonovits reduction in the form needed for an absolute bound on the
minimum degree. We keep the density normalized by `n^(1+γ)` while passing to a
smaller graph; no lower bound on the order of the eventual subgraph is needed.
-/

namespace Erdos571.Work

open SimpleGraph Finset Filter Asymptotics

namespace Regular

private lemma nat_le_rpow {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    (n : ℝ) ≤ (n : ℝ) ^ (1 + γ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero]; positivity
  calc
    (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n from hn)) (by linarith)

/-- Iterate `regular_step` at a scale where shrinking the order by `t` pays
for a factor `6*t` in the edge count. -/
private theorem dense_core {γ c : ℝ} (hγ : 0 < γ) (t : ℕ) (ht : 2 ≤ t)
    (hscale : (6 : ℝ)*t ≤ (t : ℝ) ^ (1 + γ)) (hc : (3 : ℝ)*t ≤ c)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : (2*c) * (Fintype.card V : ℝ) ^ (1 + γ) < (#G.edgeFinset : ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U) (_ : DecidableRel J.Adj),
      Nonempty U ∧ J ⊑ G ∧ J.maxDegree ≤ 12*t*J.minDegree ∧
      c * (Fintype.card U : ℝ) ^ γ < (J.minDegree : ℝ) := by
  classical
  let n := Fintype.card V
  let e := #G.edgeFinset
  have hc₀ : 0 ≤ c := (by positivity : 0 ≤ (3 : ℝ)*t).trans hc
  have hlarge : 3*t ≤ n := by
    by_contra! hsmall
    have hnc : (n : ℝ) ≤ 2*c := calc
      _ ≤ (3 : ℝ)*t := by exact_mod_cast hsmall.le
      _ ≤ c := hc
      _ ≤ _ := by linarith
    have hs : e ≤ n^2 := card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ _)
    exact he.not_ge (calc
      (e : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hs
      _ = (n : ℝ)*n := sq _
      _ ≤ (2*c)*(n : ℝ)^(1+γ) := mul_le_mul hnc (nat_le_rpow hγ n) (by positivity) (by positivity))
  have hn : 0 < n := by omega
  let q := e / (2*n)
  obtain ⟨S, hS⟩ := regular_step G t (by omega) hlarge
  let J := G.induce (↑S : Set V)
  have hJG : J ⊑ G := ⟨Copy.induce G _⟩
  rcases hS with ⟨hs, hes⟩ | ⟨hes, hmax⟩
  · have hsr : (t : ℝ) * (#S : ℝ) ≤ n := by exact_mod_cast hs
    have hsm : (6*(t : ℝ)) * (#S : ℝ)^(1+γ) ≤ (n : ℝ)^(1+γ) := calc
      _ ≤ (t : ℝ)^(1+γ) * (#S : ℝ)^(1+γ) := mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = ((t : ℝ) * (#S : ℝ))^(1+γ) := (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hsr (by linarith)
    have heS : (e : ℝ) ≤ 6*(t : ℝ)*(#J.edgeFinset : ℝ) := by exact_mod_cast hes
    have hdense : (2*c) * (Fintype.card S : ℝ)^(1+γ) < (#J.edgeFinset : ℝ) := by
      rw [Fintype.card_coe]
      apply (mul_lt_mul_iff_right₀ (by exact_mod_cast (show 0 < 6*t by omega) : (0 : ℝ) < 6*t)).mp
      calc
        6*(t : ℝ)*((2*c)*(#S : ℝ)^(1+γ)) = (2*c)*(6*t*(#S : ℝ)^(1+γ)) := by ring
        _ ≤ (2*c)*(n : ℝ)^(1+γ) := mul_le_mul_of_nonneg_left hsm (by positivity)
        _ < (e : ℝ) := he
        _ ≤ _ := heS
    have hlt : Fintype.card S < n := by
      rw [Fintype.card_coe]
      have h := (Nat.mul_le_mul_right (#S) ht).trans hs
      change 2 * #S ≤ n at h
      omega
    obtain ⟨U, iU, L, iL, hne, hLJ, hreg, hd⟩ := dense_core hγ t ht hscale hc J hdense
    exact ⟨U, iU, L, iL, hne, hLJ.trans hJG, hreg, hd⟩
  · have hcore : q * Fintype.card S < #J.edgeFinset := by rwa [Fintype.card_coe]
    obtain ⟨U, iU, L, iL, hne, hLJ, hmin⟩ := exists_core J q hcore
    have hm : Fintype.card U ≤ n := by
      obtain ⟨f⟩ := hLJ.trans hJG
      exact Fintype.card_le_of_embedding f.toEmbedding
    have hd : c * (n : ℝ)^γ < ((q+1 : ℕ) : ℝ) := by
      apply (mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < 2*n)).mp
      calc
        2*(n : ℝ)*(c*(n : ℝ)^γ) = (2*c)*(n : ℝ)^(1+γ) := by
          rw [Real.rpow_one_add' (by positivity) (by linarith : 1+γ ≠ 0)]; ring
        _ < (e : ℝ) := he
        _ < _ := by exact_mod_cast (Nat.lt_mul_div_succ e (by positivity : 0 < 2*n))
    refine ⟨U, iU, L, iL, hne, hLJ.trans hJG,
      hLJ.maxDegree_mono.trans (hmax.trans (Nat.mul_le_mul_left _ hmin)), ?_⟩
    calc
      c * (Fintype.card U : ℝ)^γ ≤ c * (n : ℝ)^γ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hγ.le) hc₀
      _ < ((q+1 : ℕ) : ℝ) := hd
      _ ≤ (L.minDegree : ℝ) := by exact_mod_cast (show q+1 ≤ L.minDegree from hmin)
termination_by Fintype.card V
decreasing_by exact hlt

end Regular

/-- Fixed-constant almost regularization. A graph with more than `2*c*n^(1+γ)`
edges contains a nonempty `K`-almost-regular graph on `m` vertices with minimum
degree greater than `c*m^γ`. The same `K` works at every density `c ≥ K`. -/
theorem almost_regular_subgraph (γ : ℝ) (hγ : 0 < γ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ c : ℝ, (K : ℝ) ≤ c →
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (2*c) * (Fintype.card V : ℝ) ^ (1 + γ) < (#G.edgeFinset : ℝ) →
        ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U) (_ : DecidableRel J.Adj),
          Nonempty U ∧ J ⊑ G ∧ J.maxDegree ≤ K*J.minDegree ∧
          c * (Fintype.card U : ℝ) ^ γ < (J.minDegree : ℝ) := by
  let t := max 2 ⌈(6 : ℝ)^γ⁻¹⌉₊
  have ht : 2 ≤ t := le_max_left ..
  have htγ : (6 : ℝ) ≤ (t : ℝ)^γ :=
    (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hγ).mp <|
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈(6 : ℝ)^γ⁻¹⌉₊))
  have hscale : (6 : ℝ)*t ≤ (t : ℝ)^(1+γ) := by
    rw [Real.rpow_one_add' (by positivity) (by linarith : 1+γ ≠ 0), mul_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left htγ (by positivity)
  refine ⟨12*t, by omega, ?_⟩
  intro c hc V _ G _ he
  have hct : (3 : ℝ)*t ≤ c := calc
    _ ≤ ((12*t : ℕ) : ℝ) := by exact_mod_cast (show 3*t ≤ 12*t by omega)
    _ ≤ c := hc
  exact Regular.dense_core hγ t ht hscale hct G he

universe u

/-- **Almost-regularization lemma for extremal numbers.** The degree ratio `K`
depends only on the exponent. For each forbidden graph `H` the cutoff `d₀` and
the constant `C` may depend on `H`. Only nonempty almost-regular hosts with
`d ≥ d₀` need to be tested. No decidability assumption on `H` is needed. -/
theorem almost_regularization (γ : ℝ) (hγ : 0 < γ ∧ γ < 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
      (∃ (d₀ : ℕ) (C : ℝ), ∀ (V : Type) [Fintype V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
        H.Free G → d₀ ≤ d → d ≤ G.minDegree → G.maxDegree ≤ K*d →
        (d : ℝ) ≤ C * (Fintype.card V : ℝ)^γ) →
      (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^(1+γ)) := by
  obtain ⟨K, hK, extract⟩ := almost_regular_subgraph γ hγ.1
  refine ⟨K, hK, ?_⟩
  intro W _ H ⟨d₀, C, bound⟩
  let c : ℝ := max (K : ℝ) (max (d₀ : ℝ) C)
  have hcK : (K : ℝ) ≤ c := le_max_left ..
  have hcd : (d₀ : ℝ) ≤ c := (le_max_left ..).trans (le_max_right ..)
  have hcC : C ≤ c := (le_max_right ..).trans (le_max_right ..)
  have hc : 0 ≤ c := (Nat.cast_nonneg K).trans hcK
  have hall (n : ℕ) : (extremalNumber n H : ℝ) ≤ 2*c*(n : ℝ)^(1+γ) := by
    rw [← Fintype.card_fin n]
    apply (extremalNumber_le_iff_of_nonneg H (by positivity)).2
    intro G _ hfree
    by_contra! he
    obtain ⟨U, iU, J, iJ, hne, hJG, hreg, hbig⟩ := extract c hcK (Fin n) G he
    have hfreeJ : H.Free J := fun h => hfree (h.trans hJG)
    have hm : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr hne
    have hpow := Real.one_le_rpow (by exact_mod_cast hm : (1 : ℝ) ≤ Fintype.card U) hγ.1.le
    have hd : (d₀ : ℝ) ≤ (J.minDegree : ℝ) :=
      (hcd.trans (le_mul_of_one_le_right hc hpow)).trans hbig.le
    have hup := bound U J J.minDegree hfreeJ (by exact_mod_cast hd) le_rfl hreg
    exact hbig.not_ge (hup.trans (mul_le_mul_of_nonneg_right hcC (by positivity)))
  refine IsBigO.of_bound (2*c) (.of_forall fun n => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n H by positivity),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hall n

end Erdos571.Work
