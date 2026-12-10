import Submission.Proof.MixedCoverageSampling

/-! The raw and retained incidence graphs, derived from actual sampling. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable sampleFintype
variable {V : Type*} [Fintype V]

noncomputable def Gamma (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) : SimpleGraph V where
  Adj p A := Good T K B role w p A ∨ Good T K B role w A p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro p h
    rcases h with h | h <;> have hr := raw_roles h.1 <;> simp_all⟩

lemma Gamma_at_P (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V)
    {p A : V} (hp : role p = 0) : (Gamma T K B role w).Adj p A ↔ Good T K B role w p A := by
  constructor
  · rintro (h | h)
    · exact h
    · have hr := raw_roles h.1
      simp_all
  · exact Or.inl
lemma Gamma_le (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) : Gamma T K B role w ≤ K := by
  intro p A h
  rcases h with h | h
  · exact (raw_roles h.1).2.2
  · exact (raw_roles h.1).2.2.symm
lemma Gamma_bipartite (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) :
    (Gamma T K B role w).IsBipartiteWith {v | role v=0} {v | role v=2} := by
  constructor
  · rw [Set.disjoint_left]; intro v hv hw; simp_all
  · intro p A h
    rcases h with h | h
    · exact Or.inl ⟨(raw_roles h.1).1,(raw_roles h.1).2.1⟩
    · exact Or.inr ⟨(raw_roles h.1).2.1,(raw_roles h.1).1⟩

lemma Gamma_edges_sum (T K B : SimpleGraph V) (role : V → Fin 4) (w : Sample V) :
    (Gamma T K B role w).edgeFinset.card =
      ∑ p : V, ∑ A : V, if Good T K B role w p A then 1 else 0 := by
  let Γ := Gamma T K B role w
  let P := univ.filter fun v => role v = 0
  let Q := univ.filter fun v => role v = 2
  have hPQ : Γ.IsBipartiteWith (P : Set V) Q := by simpa [P,Q] using Gamma_bipartite T K B role w
  have hc (A : V) : (if role A = 2 then Γ.degree A else 0) =
      ∑ p : V, if Good T K B role w p A then 1 else 0 := by
    by_cases hA : role A = 2
    · have hn : Γ.neighborFinset A = univ.filter fun p => Good T K B role w p A := by
        ext p
        simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
        change (Good T K B role w A p ∨ Good T K B role w p A) ↔ _
        constructor
        · rintro (h | h)
          · have hr := raw_roles h.1; omega
          · exact h
        · exact Or.inr
      rw [if_pos hA,← Γ.card_neighborFinset_eq_degree,hn,card_eq_sum_ones,sum_filter]
    · have hn (p : V) : ¬ Good T K B role w p A := by
        intro h; exact hA (raw_roles h.1).2.1
      simp [hA,hn]
  calc
    _ = ∑ A ∈ Q, Γ.degree A := (Γ.isBipartiteWith_sum_degrees_eq_card_edges' hPQ).symm
    _ = ∑ A : V, if role A = 2 then Γ.degree A else 0 := by simp only [Q,sum_filter]
    _ = ∑ A : V, ∑ p : V, if Good T K B role w p A then 1 else 0 := sum_congr rfl (fun A _ => hc A)
    _ = _ := sum_comm

lemma Gamma_expected_edges (T K B : SimpleGraph V) (role : V → Fin 4) :
    (sampleLaw T K B).expect (fun w => ((Gamma T K B role w).edgeFinset.card : ℝ)) =
      ∑ p : V, ∑ A : V, (sampleLaw T K B).prob (fun w => Good T K B role w p A) := by
  have he (w : Sample V) : ((Gamma T K B role w).edgeFinset.card : ℝ) =
      ∑ p : V, ∑ A : V, if Good T K B role w p A then (1 : ℝ) else 0 := by
    exact_mod_cast Gamma_edges_sum T K B role w
  simp_rw [he,FiniteLaw.expect_sum]
  rfl

lemma probability_zero_off (T K B : SimpleGraph V) (role : V → Fin 4) {p A : V}
    (h : (p,A) ∉ SingleWeak.candidatePairs K role) : probability T K B role p A = 0 := by
  apply FiniteLaw.prob_eq_false
  intro s hs
  exact h (mem_filter.mpr ⟨mem_univ _,hs.1.1,hs.2.1,hs.2.2.1⟩)

lemma probability_sum_candidates (T K B : SimpleGraph V) (role : V → Fin 4) :
    (∑ e ∈ SingleWeak.candidatePairs K role, probability T K B role e.1 e.2) =
      ∑ p, ∑ A, probability T K B role p A := by
  rw [← Fintype.sum_prod_type (f := fun e : V × V => probability T K B role e.1 e.2)]
  apply sum_subset (subset_univ _)
  intro e _ he
  exact probability_zero_off T K B role he

lemma Gamma_expected_candidates (T K B : SimpleGraph V) (role : V → Fin 4) :
    (sampleLaw T K B).expect (fun w => ((Gamma T K B role w).edgeFinset.card:ℝ)) =
      ∑ e ∈ SingleWeak.candidatePairs K role, (sampleLaw T K B).prob (fun w => Good T K B role w e.1 e.2) := by
  rw [Gamma_expected_edges,← Fintype.sum_prod_type (f := fun e : V × V =>
    (sampleLaw T K B).prob (fun w => Good T K B role w e.1 e.2))]
  symm
  apply sum_subset (subset_univ _)
  intro e _ he
  apply FiniteLaw.prob_eq_false
  intro w h
  have hr := raw_roles h.1
  exact he (mem_filter.mpr ⟨mem_univ _,hr.2.2,hr.1,hr.2.1⟩)

/-- A fixed (conservative) Jensen consequence with the exact actual list law.
The repetition bill includes both middle and centre coincidences. -/
theorem density_with_bill (T K B : SimpleGraph V) (hTK : T ≤ K) (role : V → Fin 4)
    (D A L m U : ℝ) (hD : 0 < D) (hA : 0 < A) (hL : 0 ≤ L) (hm : 0 < m) (hU : 0 ≤ U)
    (hmin : ∀ p, 0 < K.degree p → m ≤ K.degree p)
    (hcap : SingleWeak.OffBMesocap K (B.edgeFinset : Set (Sym2 V)) U)
    (hcard : ((SingleWeak.candidatePairs K role).card:ℝ) ≤ D*L)
    (hsum : A*L ≤ ∑ e ∈ SingleWeak.candidatePairs K role, probability T K B role e.1 e.2) :
    SingleWeak.rawDensity D A * L ≤
      (sampleLaw T K B).expect (fun w => ((Gamma T K B role w).edgeFinset.card:ℝ)) +
      D*L*(SingleWeak.middleCount:ℝ)^2*((U+1)/m) := by
  let I := SingleWeak.candidatePairs K role
  have hraw := SingleWeak.density_power I (fun e => probability T K B role e.1 e.2)
    D A L SingleWeak.middleCount hD hA hL
    (fun e _ => (stepLaw T K B e.1).prob_nonneg _) (fun e _ => (stepLaw T K B e.1).prob_le_one _) hcard hsum
  have hinc (e : V × V) (he : e ∈ I) : probability T K B role e.1 e.2 ^ SingleWeak.middleCount ≤
      (sampleLaw T K B).prob (fun w => Good T K B role w e.1 e.2) + (SingleWeak.middleCount:ℝ)^2*((U+1)/m) := by
    have hadj := (mem_filter.mp he).2.1
    rw [← raw_probability]
    exact raw_le_good_add T K B hTK role e.1 e.2 U m hU hm
      (hmin e.1 ((K.degree_pos_iff_exists_adj _).mpr ⟨e.2,hadj⟩)) hcap
  have hbound := sum_le_sum hinc
  rw [sum_add_distrib] at hbound
  have hcost : (∑ _e ∈ I, (SingleWeak.middleCount:ℝ)^2*((U+1)/m)) ≤ D*L*(SingleWeak.middleCount:ℝ)^2*((U+1)/m) := by
    have hh := mul_le_mul_of_nonneg_right hcard (show 0 ≤ (SingleWeak.middleCount:ℝ)^2*((U+1)/m) by positivity)
    simpa [mul_assoc] using hh
  rw [Gamma_expected_candidates]
  exact hraw.trans (hbound.trans (add_le_add le_rfl hcost))

end MixedCoverage
