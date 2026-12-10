import Submission.Proof.SingleWeakProbability

/-! A fixed positive list density, independent of the mesocap. We use an
elementary truncation form of Jensen, sacrificing only a fixed constant. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype
variable {V : Type*} [Fintype V]

lemma gamma_edges_eq_sum (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : V → V) :
    (gamma G K C H role B).edgeFinset.card =
      ∑ p : V, ∑ A : V, if (centers G K C H role B p A).Nonempty then 1 else 0 := by
  let Γ := gamma G K C H role B
  let P := univ.filter fun v => role v = 0
  let Q := univ.filter fun v => role v = 2
  have hPQ : Γ.IsBipartiteWith (P : Set V) Q := by simpa [P,Q] using gamma_bipartite G K C H role B
  have hc (A : V) : (if role A = 2 then Γ.degree A else 0) =
      ∑ p : V, if (centers G K C H role B p A).Nonempty then 1 else 0 := by
    by_cases hA : role A = 2
    · have hn : Γ.neighborFinset A = univ.filter fun p => (centers G K C H role B p A).Nonempty := by
        ext p
        simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
        rw [Γ.adj_comm]
        exact gamma_at_Q G K C H role B hA
      rw [if_pos hA,← Γ.card_neighborFinset_eq_degree,hn,card_eq_sum_ones,sum_filter]
    · have hn (p : V) : ¬ (centers G K C H role B p A).Nonempty := by
        rintro ⟨b,hb⟩
        exact hA ((mem_centers G K C H role B _ _ _).1 hb).2.2.2.1
      simp [hA,hn]
  calc
    _ = ∑ A ∈ Q, Γ.degree A := (Γ.isBipartiteWith_sum_degrees_eq_card_edges' hPQ).symm
    _ = ∑ A : V, if role A = 2 then Γ.degree A else 0 := by simp only [Q,sum_filter]
    _ = ∑ A : V, ∑ p : V, if (centers G K C H role B p A).Nonempty then 1 else 0 := sum_congr rfl (fun A _ => hc A)
    _ = _ := sum_comm

lemma gamma_expected_edges (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) :
    (middleLaw K).expect (fun B => ((gamma G K C H role B).edgeFinset.card : ℝ)) =
      ∑ p : V, ∑ A : V, (middleLaw K).prob (fun B => (centers G K C H role B p A).Nonempty) := by
  have he (B : V → V) : ((gamma G K C H role B).edgeFinset.card : ℝ) =
      ∑ p : V, ∑ A : V, if (centers G K C H role B p A).Nonempty then (1 : ℝ) else 0 := by
    exact_mod_cast gamma_edges_eq_sum G K C H role B
  simp_rw [he,FiniteLaw.expect_sum]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro A _
  unfold FiniteLaw.expect FiniteLaw.prob
  apply sum_congr rfl
  intro B _
  by_cases h : (centers G K C H role B p A).Nonempty <;> simp [h]

/-- The density floor is paid by actual square counts and the degree cap.
There is no assumed Gamma-density premise here. -/
theorem coloredCells_le_expected_edges (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) {M : ℝ} (hM : 0 ≤ M) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M) :
    (coloredCells G K C H role : ℝ) ≤ C*M *
      (middleLaw K).expect (fun B => ((gamma G K C H role B).edgeFinset.card : ℝ)) := by
  rw [gamma_expected_edges]
  unfold coloredCells
  push_cast
  calc
    _ ≤ ∑ p : V, ∑ A : V, (C : ℝ)*(possibleMiddles G K C H role p A).card :=
      sum_le_sum (fun p _ => sum_le_sum (fun A _ => by exact_mod_cast center_sum_le G K hKG C H role p A))
    _ = ∑ p : V, ∑ A : V, (C : ℝ)*(K.degree p : ℝ)*
        (middleLaw K).prob (fun B => (centers G K C H role B p A).Nonempty) := by
      simp_rw [← gamma_incidence_mass G K C H role, mul_assoc]
    _ ≤ ∑ p : V, ∑ A : V, (C : ℝ)*M*
        (middleLaw K).prob (fun B => (centers G K C H role B p A).Nonempty) := by
      apply sum_le_sum
      intro p _
      apply sum_le_sum
      intro A _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdeg p) (Nat.cast_nonneg _))
        ((middleLaw K).prob_nonneg _)
    _ = _ := by simp only [mul_sum]


noncomputable def candidatePairs (K : SimpleGraph V) (role : V → Fin 4) : Finset (V × V) :=
  univ.filter fun e => K.Adj e.1 e.2 ∧ role e.1 = 0 ∧ role e.2 = 2

lemma incidence_zero_off_candidate (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    {p A : V} (h : (p,A) ∉ candidatePairs K role) : incidenceProbability G K C H role p A = 0 := by
  have he : possibleMiddles G K C H role p A = ∅ := by
    apply not_nonempty_iff_eq_empty.1
    rintro ⟨z,hz⟩
    obtain ⟨b,hb⟩ := (mem_filter.1 hz).2
    have hi := (mem_centers G K C H role (fun _ => z) p A b).1 hb
    exact h (mem_filter.2 ⟨mem_univ _,hi.1.2.2.1,hi.2.1,hi.2.2.2.1⟩)
  simp [incidenceProbability,he]

lemma probability_sum_candidates (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) :
    (∑ e ∈ candidatePairs K role, incidenceProbability G K C H role e.1 e.2) =
      ∑ p : V, ∑ A : V, incidenceProbability G K C H role p A := by
  rw [← Fintype.sum_prod_type (f := fun e : V × V => incidenceProbability G K C H role e.1 e.2)]
  apply sum_subset (subset_univ _)
  intro e _ he
  exact incidence_zero_off_candidate G K C H role he

lemma candidatePairs_card (K : SimpleGraph V) (role : V → Fin 4) {M : ℝ}
    (hdeg : ∀ p, (K.degree p : ℝ) ≤ M) :
    ((candidatePairs K role).card : ℝ) ≤ (Fintype.card V : ℝ)*M := by
  have hc : (candidatePairs K role).card ≤ ∑ p : V, K.degree p := by
    calc
      _ ≤ (univ.filter (fun e : V × V => K.Adj e.1 e.2)).card := by
        apply card_le_card
        intro e he
        exact mem_filter.2 ⟨mem_univ _,(mem_filter.1 he).2.1⟩
      _ = _ := by
        simp only [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
        apply sum_congr rfl
        intro p _
        have he : K.neighborFinset p = univ.filter (K.Adj p) := by ext x; simp
        rw [← K.card_neighborFinset_eq_degree p,he]
        simp only [card_eq_sum_ones,sum_filter]
  calc
    _ ≤ ∑ p : V, (K.degree p : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _p : V, M := sum_le_sum (fun p _ => hdeg p)
    _ = _ := by simp

lemma coloredCells_le_probability_sum (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) {M : ℝ} (hM : 0 ≤ M) (hdeg : ∀ p, (K.degree p : ℝ) ≤ M) :
    (coloredCells G K C H role : ℝ) ≤ C*M *
      ∑ e ∈ candidatePairs K role, incidenceProbability G K C H role e.1 e.2 := by
  have h := coloredCells_le_expected_edges G K hKG C H role hM hdeg
  rw [gamma_expected_edges] at h
  simp only [gamma_incidence_prob] at h
  rw [probability_sum_candidates]
  exact h

noncomputable def rawDensity (D a : ℝ) : ℝ := (a/2)*(a/(2*D))^middleCount
lemma rawDensity_pos {D a : ℝ} (hD : 0 < D) (ha : 0 < a) : 0 < rawDensity D a := by
  unfold rawDensity; positivity

/-- A finite first-moment truncation proves the required fixed-width Jensen
consequence without using any favorable dependence on u or n. -/
lemma density_power {α : Type*} (I : Finset α) (f : α → ℝ) (D a L : ℝ) (t : ℕ)
    (hD : 0 < D) (ha : 0 < a) (hL : 0 ≤ L)
    (h0 : ∀ i ∈ I, 0 ≤ f i) (h1 : ∀ i ∈ I, f i ≤ 1)
    (hcard : (I.card : ℝ) ≤ D*L) (hsum : a*L ≤ ∑ i ∈ I, f i) :
    (a/2)*(a/(2*D))^t*L ≤ ∑ i ∈ I, f i^t := by
  let θ := a/(2*D)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let J := I.filter fun i => θ ≤ f i
  have hpoint (i : α) (hi : i ∈ I) : f i ≤ θ + if θ ≤ f i then 1 else 0 := by
    split_ifs with h
    · linarith [h1 i hi]
    · linarith
  have hbound : (∑ i ∈ I, f i) ≤ (I.card : ℝ)*θ + J.card := by
    have hh := sum_le_sum hpoint
    have hJsum : (∑ i ∈ I, if θ ≤ f i then (1 : ℝ) else 0) = J.card := by
      rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one]
      rfl
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,hJsum] using hh
  have hsmall : (I.card : ℝ)*θ ≤ a*L/2 := by
    have hh := mul_le_mul_of_nonneg_right hcard hθ.le
    have he : D*L*θ = a*L/2 := by dsimp [θ]; field_simp
    simpa only [he] using hh
  have hJ : a*L/2 ≤ J.card := by linarith
  calc
    _ = (a*L/2)*θ^t := by ring
    _ ≤ (J.card : ℝ)*θ^t := mul_le_mul_of_nonneg_right hJ (pow_nonneg hθ.le _)
    _ = ∑ _i ∈ J, θ^t := by simp
    _ ≤ ∑ i ∈ J, f i^t := sum_le_sum (fun i hi => pow_le_pow_left₀ hθ.le (mem_filter.1 hi).2 _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => pow_nonneg (h0 i hi) _)

lemma list_expected_edges_candidates (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) :
    (listLaw K).expect (fun B => ((listGamma G K C H role B).edgeFinset.card : ℝ)) =
      ∑ e ∈ candidatePairs K role, (listLaw K).prob (fun B => GoodIncidence G K C H role B e.1 e.2) := by
  rw [listGamma_expected_edges,← Fintype.sum_prod_type (f := fun e : V × V =>
    (listLaw K).prob (fun B => GoodIncidence G K C H role B e.1 e.2))]
  symm
  apply sum_subset (subset_univ _)
  intro e _ he
  have hn (B : Lists V) : ¬ GoodIncidence G K C H role B e.1 e.2 := by
    intro h
    have hr := raw_roles G K C H role B h.1
    exact he (mem_filter.2 ⟨mem_univ _,hr.2.2,hr.1,hr.2.1⟩)
  simp [FiniteLaw.prob,hn]

/-- The repetition bill is explicit; active-degree floors are used only
for role-0 black anchors. The expected density has no assumed input oracle. -/
theorem list_density_with_bill (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (D a L m : ℝ) (hD : 0 < D) (ha : 0 < a) (hL : 0 ≤ L) (hm : 0 < m)
    (hmin : ∀ p, role p = 0 → 0 < K.degree p → m ≤ K.degree p)
    (hcard : ((candidatePairs K role).card : ℝ) ≤ D*L)
    (hsum : a*L ≤ ∑ e ∈ candidatePairs K role, incidenceProbability G K C H role e.1 e.2) :
    rawDensity D a * L ≤
      (listLaw K).expect (fun B => ((listGamma G K C H role B).edgeFinset.card : ℝ)) +
      D*L*(middleCount : ℝ)^2*H/m := by
  let I := candidatePairs K role
  let h := fun e : V × V => incidenceProbability G K C H role e.1 e.2
  have h0 (e : V × V) (_ : e ∈ I) : 0 ≤ h e := by dsimp [h,incidenceProbability]; positivity
  have h1 (e : V × V) (_ : e ∈ I) : h e ≤ 1 := by
    dsimp [h]
    rw [← neighbor_possible_probability]
    exact (neighborLaw K e.1).prob_le_one _
  have hraw := density_power I h D a L middleCount hD ha hL h0 h1 hcard hsum
  have hinc (e : V × V) (he : e ∈ I) : h e ^ middleCount ≤
      (listLaw K).prob (fun B => GoodIncidence G K C H role B e.1 e.2) + (middleCount : ℝ)^2*H/m := by
    have hr := (mem_filter.1 he).2
    have hp : 0 < K.degree e.1 := (K.degree_pos_iff_exists_adj _).2 ⟨e.2,hr.1⟩
    rw [← raw_probability]
    exact raw_probability_le_good_add G K hKG C H role e.1 e.2 hm (hmin e.1 hr.2.1 hp)
  have hbound := sum_le_sum hinc
  rw [sum_add_distrib] at hbound
  have hcost : (∑ _e ∈ I, (middleCount : ℝ)^2*H/m) ≤ D*L*(middleCount : ℝ)^2*H/m := by
    have hh := mul_le_mul_of_nonneg_right hcard (show (0 : ℝ) ≤ (middleCount : ℝ)^2*H/m by positivity)
    simpa [mul_assoc,div_eq_mul_inv] using hh
  rw [list_expected_edges_candidates]
  exact hraw.trans (hbound.trans (add_le_add le_rfl hcost))

lemma black_active_degree_floor (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (hC : 0 < C)
    (χ : V → Bool) (t : ℝ)
    (hcore : ∀ p A, χ p = false → K.Adj p A → t ≤ (edgeCellCount G K C H p A : ℝ)) :
    ∀ p, χ p = false → 0 < K.degree p → t/(C : ℝ) ≤ K.degree p := by
  intro p hpX hp
  obtain ⟨A,hpA⟩ := (K.degree_pos_iff_exists_adj p).1 hp
  have hc := edgeCellCount_le G K hKG C H p A
  have hl : (linkNeighbors (K.neighborFinset p) (rootPool G K C H p) A).card ≤ K.degree p := by
    rw [← K.card_neighborFinset_eq_degree]
    exact card_le_card (filter_subset _ _)
  have hh : (edgeCellCount G K C H p A : ℝ) ≤ (K.degree p : ℝ)*C := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_right C hl)
  apply (div_le_iff₀ (show (0 : ℝ) < C by exact_mod_cast hC)).2
  exact (hcore p A hpX hpA).trans hh

end SingleWeak
