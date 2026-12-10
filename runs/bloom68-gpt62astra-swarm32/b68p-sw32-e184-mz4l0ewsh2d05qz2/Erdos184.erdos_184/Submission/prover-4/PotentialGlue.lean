import FormalConjecturesUtil

/-! # Amortization by decreasing weights on the degrees

A cycle of total mass at least one is paid for by the decrease of a bounded
potential on degrees.  At a graph with no such cycle, a Pósa endpoint block has
bounded total mass; a linear-cost retirement step on this block then suffices.
-/

set_option maxHeartbeats 1000000

namespace Erdos184Aux
open SimpleGraph Finset Filter
open scoped Classical
universe u

/-- Weight carried by a vertex of degree `d`. -/
noncomputable def degWeight (p : ℝ) (d : ℕ) : ℝ := ((d : ℝ) + 1) ^ (-p)

lemma degWeight_nonneg (p : ℝ) (d : ℕ) : 0 ≤ degWeight p d := by
  exact Real.rpow_nonneg (by positivity) _

lemma degWeight_le_one {p : ℝ} (hp : 0 ≤ p) (d : ℕ) : degWeight p d ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hp)

/-- Potential available at a vertex of degree `d`. -/
noncomputable def degBank (p : ℝ) (d : ℕ) : ℝ := ∑ j ∈ range (d+1), degWeight p j

noncomputable def totalBank {V : Type*} [Fintype V] (p : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ v, degBank p (G.degree v)

lemma degBank_nonneg (p : ℝ) (d : ℕ) : 0 ≤ degBank p d := sum_nonneg fun i _ ↦ degWeight_nonneg p i

lemma degBank_mono (p : ℝ) : Monotone (degBank p) := by
  intro i j h
  apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right h 1))
  exact fun k _ _ ↦ degWeight_nonneg p k

lemma degBank_fall (p : ℝ) {a b : ℕ} (hab : b < a) :
    degBank p b + degWeight p a ≤ degBank p a := by
  cases a with
  | zero => omega
  | succ a =>
    have h := degBank_mono p (Nat.le_of_lt_succ hab)
    simpa only [degBank, sum_range_succ _ (a+1)] using add_le_add_left h (degWeight p (a+1))

lemma degBank_le {p : ℝ} (hp : 1 < p) (d : ℕ) : degBank p d ≤ ∑' j, degWeight p j := by
  have h := (summable_nat_add_iff (f := fun j : ℕ ↦ (j:ℝ)^(-p)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  have hs : Summable (fun j : ℕ ↦ ((j:ℝ) + 1)^(-p)) := by simpa [Nat.cast_add] using h
  exact hs.sum_le_tsum _ (fun i _ ↦ degWeight_nonneg p i)

lemma totalBank_le {V : Type*} [Fintype V] {p : ℝ} (hp : 1 < p) (G : SimpleGraph V) :
    totalBank p G ≤ (∑' j, degWeight p j) * Fintype.card V :=
  calc _ ≤ ∑ _v : V, ∑' j, degWeight p j := sum_le_sum fun _ _ ↦ degBank_le hp _
       _ = _ := by simp [mul_comm]

lemma totalBank_induce_le {V : Type*} [Fintype V] (p : ℝ) (G : SimpleGraph V)
    (Z : Set V) (H : SimpleGraph Z) (hle : H ≤ G.induce Z) : totalBank p H ≤ totalBank p G := by
  classical
  have hdeg (v : Z) : H.degree v ≤ G.degree v := by
    refine (degree_le_of_le hle).trans ?_
    change ((G.induce Z).neighborFinset v).card ≤ (G.neighborFinset v.val).card
    rw [← card_map (f := Function.Embedding.subtype (fun v ↦ v ∈ Z)), map_neighborFinset_induce]
    exact card_le_card inter_subset_left
  calc totalBank p H ≤ ∑ v : Z, degBank p (G.degree v.val) := sum_le_sum fun v _ ↦ degBank_mono p (hdeg v)
       _ = ∑ v ∈ Z.toFinset, degBank p (G.degree v) := (sum_subtype (p := (· ∈ Z)) Z.toFinset (fun v ↦ Set.mem_toFinset) (fun v ↦ degBank p (G.degree v))).symm
       _ ≤ _ := sum_le_univ_sum_of_nonneg fun v ↦ degBank_nonneg p _

lemma cycle_residual_degree_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {v x : V}
    {P : G.Walk v v} (hc : P.IsCycle) (hx : x ∈ P.support) :
    (G \ P.toSubgraph.spanningCoe).degree x < G.degree x := by
  classical
  have hne : (P.toSubgraph.neighborSet x).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [hc.ncard_neighborSet_toSubgraph_eq_two hx]; decide)
  obtain ⟨y, hy⟩ := hne
  have ha : P.toSubgraph.Adj x y := hy
  apply card_lt_card
  refine lt_of_le_of_ne ?_ ?_
  · intro z hz
    simp only [mem_neighborFinset, sdiff_adj] at hz ⊢
    exact hz.1
  · intro h
    have hz : y ∈ G.neighborFinset x := by simpa using ha.adj_sub
    rw [← h] at hz
    exact ((sdiff_adj ..).mp ((mem_neighborFinset ..).mp hz)).2 ha

lemma cycle_residual_edgecount_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    {P : G.Walk v v} (hc : P.IsCycle) :
    (G \ P.toSubgraph.spanningCoe).edgeFinset.card < G.edgeFinset.card := by
  apply card_lt_card (edgeFinset_ssubset_edgeFinset.mpr <| lt_of_le_of_ne sdiff_le ?_)
  intro h
  have hl := cycle_residual_degree_lt hc P.start_mem_support
  classical
  have he := congrArg (fun K : SimpleGraph V ↦ K.degree v) h
  apply hl.ne
  convert! he using 2

lemma cycle_residual_bank {V : Type*} [Fintype V] (p : ℝ) {G : SimpleGraph V} {v : V}
    {P : G.Walk v v} (hc : P.IsCycle) :
    totalBank p (G \ P.toSubgraph.spanningCoe) +
      ∑ x ∈ P.support.toFinset, degWeight p (G.degree x) ≤ totalBank p G := by
  classical
  let S := P.support.toFinset
  let R := G \ P.toSubgraph.spanningCoe
  have hs : ∑ x ∈ S, degWeight p (G.degree x) = ∑ x, if x ∈ S then degWeight p (G.degree x) else 0 := by
    rw [← sum_filter]; simp
  rw [show P.support.toFinset = S from rfl, hs]
  unfold totalBank
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    have hl := cycle_residual_degree_lt (x := x) hc (List.mem_toFinset.mp hx)
    apply degBank_fall p
    convert! hl using 2
  · rw [if_neg hx, add_zero]
    apply degBank_mono p
    convert! degree_le_of_le (v := x) (G := R) (H := G) sdiff_le using 2

/-- Local Pósa witness. Its neighbor condition is stated on the original graph,
so a retired vertex has no incidence to be paid for outside `B`. -/
def PosaProperty : Prop := ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V), ∃ (S B : Finset V), S.Nonempty ∧ S ⊆ B ∧ B.card ≤ 3*S.card ∧
    (∀ v ∈ S, ∀ x, G.Adj v x → x ∈ B) ∧
    (S.card ≤ 1 ∨ ∃ (v : V) (P : G.Walk v v), P.IsCycle ∧ S ⊆ P.support.toFinset)

/-- Local retirement: `X` vertices, together with *all* their incidences, can
be dealt with at a bounded cost per removed vertex, on a low-mass block. -/
def RetireProperty (C : {V : Type u} → [Fintype V] → SimpleGraph V → ℕ)
    (p κ : ℝ) (K : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (S B : Finset V),
    S.Nonempty → S ⊆ B → B.card ≤ 3 * S.card → (∀ v ∈ S, ∀ x, G.Adj v x → x ∈ B) →
    (S.card ≤ 1 ∨ (∑ x ∈ S, degWeight p (G.degree x)) ≤ κ) →
    ∃ (X : Finset V) (H : SimpleGraph ((↑X : Set V)ᶜ : Set V)), X.Nonempty ∧
      H ≤ G.induce ((↑X : Set V)ᶜ) ∧ C G ≤ C H + K * X.card

noncomputable def normalizedEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := G.edgeFinset.card

/-- The two legal recursive steps imply a bound on the minimum decomposition
cost that is uniform and linear, including in the order of the vertex type. -/
theorem linear_of_retire (C : {V : Type u} → [Fintype V] → SimpleGraph V → ℕ)
    {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) (K : ℕ)
    (hEmpty : ∀ {V : Type u} [Fintype V] [IsEmpty V] (G : SimpleGraph V), C G = 0)
    (hCycle : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) (P : G.Walk v v),
      P.IsCycle → C G ≤ C (G \ P.toSubgraph.spanningCoe) + 1)
    (hPosa : PosaProperty.{u}) (hRet : RetireProperty C p κ K) :
    ∃ L : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (C G : ℝ) ≤ L * Fintype.card V := by
  classical
  have hinv : 0 ≤ κ⁻¹ := inv_nonneg.mpr hκ.le
  have hmain : ∀ n m, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → normalizedEdgeCount G = m →
      (C G : ℝ) ≤ (K : ℝ) * n + κ⁻¹ * totalBank p G := by
    intro n
    induction n using Nat.strong_induction_on with | h n ih =>
    intro m
    induction m using Nat.strong_induction_on with | h m im =>
    intro V _ _ G hn hm
    cases isEmpty_or_nonempty V with
    | inl hV =>
      have hzero : totalBank p G = 0 := by simp [totalBank]
      simp [hEmpty G, ← hn, hzero]
    | inr hV =>
      by_cases hHeavy : ∃ (v : V) (P : G.Walk v v), P.IsCycle ∧
          κ ≤ ∑ x ∈ P.support.toFinset, degWeight p (G.degree x)
      · obtain ⟨v, P, hP, hpP⟩ := hHeavy
        let H := G \ P.toSubgraph.spanningCoe
        have hfall : normalizedEdgeCount H < m := by
          rw [← hm]
          unfold normalizedEdgeCount
          convert! cycle_residual_edgecount_lt (G := G) hP using 3
        have hrec := im _ hfall H hn rfl
        have hcost : (C G : ℝ) ≤ C H + 1 := by exact_mod_cast hCycle G v P hP
        have hdrop : totalBank p H + κ ≤ totalBank p G := by
          refine (add_le_add (le_refl _) hpP).trans ?_
          convert! cycle_residual_bank p hP using 4
        have hpay := mul_le_mul_of_nonneg_left hdrop hinv
        rw [mul_add, inv_mul_cancel₀ hκ.ne'] at hpay
        linarith
      · obtain ⟨S, B, hSn, hSB, hBn, hNB, hSc⟩ := hPosa G
        have hmass : S.card ≤ 1 ∨ (∑ x ∈ S, degWeight p (G.degree x)) ≤ κ := by
          rcases hSc with h | ⟨v, P, hP, hs⟩
          · exact .inl h
          · right
            have hlt : (∑ x ∈ P.support.toFinset, degWeight p (G.degree x)) < κ :=
              lt_of_not_ge (fun h ↦ hHeavy ⟨v, P, hP, h⟩)
            exact (sum_le_sum_of_subset_of_nonneg hs fun i _ _ ↦ degWeight_nonneg p _).trans hlt.le
        obtain ⟨X, H, hXn, hH, hc⟩ := hRet G S B hSn hSB hBn hNB hmass
        let Z : Set V := (X : Set V)ᶜ
        have hcard : Fintype.card Z + X.card = n := by
          have hx : Fintype.card (↑X : Set V) = X.card := by convert! Fintype.card_coe X using 1
          rw [Fintype.card_compl_set, hx, Nat.sub_add_cancel X.card_le_univ, hn]
        have hsm : Fintype.card Z < n := by have := X.card_pos.mpr hXn; omega
        have hrec := ih _ hsm _ H rfl rfl
        have hbank : κ⁻¹ * totalBank p H ≤ κ⁻¹ * totalBank p G := by
          gcongr
          convert! totalBank_induce_le p G Z H hH using 2
        have hcost : (C G : ℝ) ≤ C H + (K:ℝ)*X.card := by exact_mod_cast hc
        have hc' : (Fintype.card Z : ℝ) + X.card = n := by exact_mod_cast hcard
        rw [← hc', mul_add]
        exact hcost.trans <| calc
          _ ≤ ((K:ℝ) * Fintype.card Z + κ⁻¹ * totalBank p H) + (K:ℝ)*X.card := by
            gcongr
          _ ≤ _ := by rw [add_right_comm]; gcongr
  refine ⟨K + κ⁻¹ * ∑' j, degWeight p j, ?_⟩
  intro V _ _ G
  refine (hmain _ _ G rfl rfl).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (totalBank_le hp G) hinv)

end Erdos184Aux
