import Submission.E97Interface

/-! # Hierarchical finite products of radially exposed factors

Each factor may be taken arbitrarily close to 1. Add them one at a time, preserving all the
strict real-part comparisons between old, distinct products by choosing a small enough factor.
-/

open Filter
open scoped Topology BigOperators

namespace E97D

/-- The real parts of all pairwise ratios are positive, and off the diagonal are less than one. -/
structure RatioGood {I : Type*} (u : I → ℂ) : Prop where
  ne_zero (i) : u i ≠ 0
  pos (i j) : 0 < (u j / u i).re
  lt_one {i j} (h : i ≠ j) : (u j / u i).re < 1

lemma RatioGood.injective {I : Type*} {u : I → ℂ} (hu : RatioGood u) :
    Function.Injective u := by
  intro i j h
  by_contra hn
  have hlt := hu.lt_one hn
  rw [h, div_self (hu.ne_zero j)] at hlt
  exact lt_irrefl _ hlt

lemma RatioGood.comp {I J : Type*} {u : I → ℂ} (hu : RatioGood u)
    {f : J → I} (hf : Function.Injective f) : RatioGood (u ∘ f) where
  ne_zero i := hu.ne_zero (f i)
  pos i j := hu.pos (f i) (f j)
  lt_one h := hu.lt_one (hf.ne h)

private theorem refine_product {I J : Type*} [Fintype I] [Fintype J] {x : I → ℂ}
    (hx : RatioGood x) : ∃ ε > 0, ∀ z : J → ℂ,
      (∀ j, ‖z j - 1‖ < ε) →
      (∀ i j : J, i ≠ j → (z j / z i).re < 1) →
      RatioGood (fun p : I × J => x p.1 * z p.2) := by
  have hne : ∀ᶠ z : J → ℂ in 𝓝 1, ∀ j, z j ≠ 0 :=
    eventually_all.mpr fun j => (continuous_apply j).continuousAt.eventually_ne (by simp)
  have hb : ∀ᶠ z : J → ℂ in 𝓝 1, ∀ i k : I, ∀ l j : J,
      0 < (x k / x i * (z j / z l)).re ∧
      (i ≠ k → (x k / x i * (z j / z l)).re < 1) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k =>
      eventually_all.mpr fun l => eventually_all.mpr fun j => ?_
    let f : (J → ℂ) → ℝ := fun z => (x k / x i * (z j / z l)).re
    have hc : ContinuousAt f 1 :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.mul <|
        (continuous_apply j).continuousAt.div (continuous_apply l).continuousAt (by simp))
    have hf : f 1 = (x k / x i).re := by simp [f]
    have hpos : ∀ᶠ z in 𝓝 (1 : J → ℂ), 0 < f z :=
      hc.tendsto.eventually (lt_mem_nhds (hf ▸ hx.pos _ _))
    by_cases h : i = k
    · exact hpos.mono fun z hz => ⟨hz, fun h' => (h' h).elim⟩
    · have hlt : ∀ᶠ z in 𝓝 (1 : J → ℂ), f z < 1 :=
        hc.tendsto.eventually (gt_mem_nhds (hf ▸ hx.lt_one h))
      exact hpos.and (hlt.mono fun z hz _ => hz)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hne.and hb)
  refine ⟨ε, hε, fun z hz hcmp => ?_⟩
  have hm : z ∈ Metric.ball (1 : J → ℂ) ε := Metric.mem_ball.mpr
    ((dist_pi_lt_iff hε).mpr fun j => by simpa only [dist_eq_norm, Pi.one_apply] using hz j)
  obtain ⟨hz0, hr⟩ := hsub hm
  refine ⟨fun p => mul_ne_zero (hx.ne_zero _) (hz0 _), ?_, ?_⟩
  · intro ⟨i,l⟩ ⟨k,j⟩
    simpa [mul_div_mul_comm] using (hr i k l j).1
  · intro ⟨i,l⟩ ⟨k,j⟩ h
    by_cases he : i = k
    · subst k
      have hlj : l ≠ j := fun hlj => h (by cases hlj; rfl)
      simpa [mul_div_mul_comm, div_self (hx.ne_zero i)] using hcmp l j hlj
    · simpa [mul_div_mul_comm] using (hr i k l j).2 he

/-- `n` arbitrary factors, each of which can be chosen with entries near `1` and strictly
radially exposed, can be chosen so that *all* their iterated products are strictly exposed. -/
theorem choose_radial_product {F J : Type*} [Fintype J] (z : F → J → ℂ) (ok : F → Prop)
    (hclose : ∀ ε > 0, ∃ a : F, ok a ∧ (∀ j, ‖z a j - 1‖ < ε) ∧
      ∀ i j : J, i ≠ j → (z a j / z a i).re < 1) (n : ℕ) :
    ∃ a : Fin n → F, (∀ i, ok (a i)) ∧ RatioGood
      (fun t : Fin n → J => ∏ i, z (a i) (t i)) := by
  classical
  induction n with
  | zero =>
      refine ⟨Fin.elim0, (fun i => i.elim0), ⟨?_, ?_, ?_⟩⟩
      · simp
      · simp
      · intro i j h; exact (h (Subsingleton.elim _ _)).elim
  | succ n ih =>
      obtain ⟨a, ha, hx⟩ := ih
      let x : (Fin n → J) → ℂ := fun t => ∏ i, z (a i) (t i)
      obtain ⟨ε, hε, hext⟩ := refine_product (J := J) (x := x) hx
      obtain ⟨b, hb, hnear, hcmp⟩ := hclose ε hε
      have hv := hext (z b) hnear hcmp
      let split : (Fin (n+1) → J) → (Fin n → J) × J := fun t => (Fin.tail t, t 0)
      have hs : Function.Injective split := by
        intro t u h
        have htail : Fin.tail t = Fin.tail u := congrArg Prod.fst h
        have hhead : t 0 = u 0 := congrArg Prod.snd h
        rw [← Fin.cons_self_tail t, ← Fin.cons_self_tail u, htail, hhead]
      refine ⟨Fin.cons b a, ?_, ?_⟩
      · intro i
        refine Fin.cases hb (fun j => ?_) i
        simpa using ha j
      · convert hv.comp hs using 1
        funext t
        simp [Fin.prod_univ_succ, split, x, Fin.tail, mul_comm]

theorem four_exists {n : ℕ} {c : ℝ} {dst : Fin n → Fin 4 → Fin n}
    (h : ∀ ε : ℝ, 0 < ε → Nonempty (Factor n c dst ε)) : Nonempty (FourFactors n c dst) := by
  classical
  let F := Factor n c dst 1
  have hclose : ∀ ε > 0, ∃ a : F, True ∧ (∀ j, ‖a.z j - 1‖ < ε) ∧
      ∀ i j, i ≠ j → (a.z j / a.z i).re < 1 := by
    intro ε hε
    obtain ⟨b⟩ := h (min ε 1) (lt_min hε zero_lt_one)
    let a : F := { b with znear := fun j => (b.znear j).trans_le (min_le_right _ _) }
    exact ⟨a, trivial, fun j => (b.znear j).trans_le (min_le_left _ _), b.support⟩
  obtain ⟨a, -, ha⟩ := choose_radial_product (fun b : F => b.z) (fun _ => True) hclose 4
  exact ⟨⟨a, fun _ _ h' => ha.lt_one h', ha.pos⟩⟩

end E97D
