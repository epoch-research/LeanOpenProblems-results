import FormalConjecturesUtil

/-!
# Exact Finite Jiang-Seiver Regularization Lemma

This file formalizes a completely elementary, finite version of the Jiang-Seiver regularization
lemma (using finite strong induction on the number of vertices, with no logarithms or asymptotics)
and deduces the Turán upper bound reduction `extremalNumber_le_of_almostRegular`.
-/

open Filter SimpleGraph Finset

namespace Erdos571

/-- For any `0 < ε`, there exists a natural number `p ≥ 4` such that `((p : ℝ) / 2) ^ ε ≥ 8`. -/
private lemma exists_param_p {ε : ℝ} (hε0 : 0 < ε) :
    ∃ p : ℕ, 4 ≤ p ∧ 8 ≤ ((p : ℝ) / 2) ^ ε := by
  let k : ℕ := max 1 ⌈3 / ε⌉₊
  refine ⟨2 ^ (k + 1), ?_, ?_⟩
  · have hk1 : 1 ≤ k := le_max_left 1 _
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have hk3 : 3 / ε ≤ (k : ℝ) := by
      calc
        3 / ε ≤ (⌈3 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (k : ℝ) := by exact_mod_cast le_max_right 1 ⌈3 / ε⌉₊
    have h3 : (3 : ℝ) ≤ (k : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hk3 hε0.le
      rwa [div_mul_cancel₀ _ hε0.ne'] at this
    have hp_div : ((2 ^ (k + 1) : ℕ) : ℝ) / 2 = (2 : ℝ) ^ k := by
      push_cast
      rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hp_div, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h3

/-- For any weight function `f : V → ℕ` on a finite type `V` and `s ≤ Fintype.card V`, there exists
a finset `B : Finset V` of cardinality `s` consisting of `s` elements of maximum `f`-value. -/
private lemma exists_top_subset {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ) : ∀ s : ℕ, s ≤ Fintype.card V →
      ∃ B : Finset V, B.card = s ∧ ∀ x ∈ B, ∀ y ∉ B, f y ≤ f x := by
  intro s
  induction s with
  | zero =>
    intro _
    exact ⟨∅, by simp, by simp⟩
  | succ s ih =>
    intro hs
    obtain ⟨B, hBcard, hBmax⟩ := ih (Nat.le_of_succ_le hs)
    have hne : (univ \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ B),
        Finset.card_univ, hBcard]
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image (univ \ B) f hne
    have hv₀_notMem : v₀ ∉ B := (Finset.mem_sdiff.mp hv₀_mem).2
    refine ⟨insert v₀ B, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hv₀_notMem, hBcard]
    · intro x hx y hy
      have hy_notMem : y ∉ B := fun h => hy (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hv₀_max y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notMem⟩)
      · exact hBmax x hxB y hy_notMem

/-- Deleting a vertex `v ∈ S` from the induced subgraph `G.induce S` reduces the number of edges
by exactly the degree of `v` in `G.induce S`. -/
private lemma card_edgeFinset_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    #(G.induce (S : Set V)).edgeFinset =
      #(G.induce ((S.erase v : Finset V) : Set V)).edgeFinset +
        (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
  rw [← G.card_filter_edgeFinset_toFinset_subset S,
    ← G.card_filter_edgeFinset_toFinset_subset (S.erase v)]
  set E := {e ∈ G.edgeFinset | e.toFinset ⊆ S}
  have hpart := Finset.card_filter_add_card_filter_not (s := E) (p := fun e => v ∉ e)
  have h1 : E.filter (fun e => v ∉ e) = {e ∈ G.edgeFinset | e.toFinset ⊆ S.erase v} := by
    ext e
    simp only [E, Finset.mem_filter, Finset.subset_erase, Sym2.mem_toFinset]
    tauto
  have h2 : #(E.filter (fun e => ¬ v ∉ e)) = (G.induce (S : Set V)).degree ⟨v, hv⟩ := by
    have hdeg : (G.induce (S : Set V)).degree ⟨v, hv⟩ = #(G.neighborFinset v ∩ S) := by
      have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := (S : Set V)) ⟨v, hv⟩)
      rw [Finset.card_map, Finset.toFinset_coe, SimpleGraph.card_neighborFinset_eq_degree] at hmap
      convert hmap
    rw [hdeg]
    symm
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact SimpleGraph.mem_edgeFinset.mpr hw.1
      · intro z hz
        rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hv
        · exact hw.2
      · simp
    · intro w₁ _ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
      · exact h
      · exact h₂.trans h₁
    · intro e he
      rw [Finset.mem_filter, not_not] at he
      obtain ⟨heE, hve⟩ := he
      obtain ⟨heG, heS⟩ := Finset.mem_filter.mp heE
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      refine ⟨w, Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
      · rw [SimpleGraph.mem_neighborFinset]
        exact SimpleGraph.mem_edgeFinset.mp heG
      · exact heS (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right v w))
  rw [h1, h2] at hpart
  omega

/-- Iterative minimum-degree core extraction: from any vertex subset `S₀`, repeatedly deleting
vertices of induced degree `< δ` produces a subset `S ⊆ S₀` of minimum degree `≥ δ` while losing
at most `(S₀.card - S.card) * δ` edges. -/
private lemma exists_minDegree_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) :
    ∀ S₀ : Finset V, ∃ S ⊆ S₀,
      (∀ v : ↑(S : Set V), δ ≤ (G.induce (S : Set V)).degree v) ∧
      #(G.induce (S₀ : Set V)).edgeFinset ≤
        #(G.induce (S : Set V)).edgeFinset + (S₀.card - S.card) * δ := by
  intro S₀
  generalize hk : S₀.card = k
  induction k using Nat.strong_induction_on generalizing S₀ with
  | h k ih =>
    subst hk
    by_cases hall : ∀ v : ↑(S₀ : Set V), δ ≤ (G.induce (S₀ : Set V)).degree v
    · exact ⟨S₀, Finset.Subset.rfl, hall, by simp⟩
    · push Not at hall
      obtain ⟨⟨v, hv⟩, hdeg_lt⟩ := hall
      let S₁ := S₀.erase v
      have hS₁_card : S₁.card = S₀.card - 1 := Finset.card_erase_of_mem hv
      have hS₁_lt : S₁.card < S₀.card := by
        have hpos : 0 < S₀.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      obtain ⟨S, hS_sub, hS_deg, hS_edges⟩ := ih S₁.card hS₁_lt S₁ rfl
      refine ⟨S, hS_sub.trans (Finset.erase_subset v S₀), hS_deg, ?_⟩
      have herase := card_edgeFinset_induce_erase G S₀ hv
      have hScard_le : S.card ≤ S₁.card := Finset.card_le_card hS_sub
      have hsub_eq : S₀.card - S.card = (S₁.card - S.card) + 1 := by
        have hpos : 0 < S₀.card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      change #(G.induce ((S₀.erase v : Finset V) : Set V)).edgeFinset ≤
        #(G.induce (S : Set V)).edgeFinset + (S₁.card - S.card) * δ at hS_edges
      rw [herase, hsub_eq, add_mul, one_mul]
      omega

/-- The sum of degrees in `G` over a vertex set `B` is at most twice the number of edges incident
to `B`. -/
private lemma sum_degree_le_twice_card_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    ∑ x ∈ B, G.degree x ≤ 2 * #(G.edgeFinset.filter (fun e => ∃ v ∈ B, v ∈ e)) := by
  set E_B := G.edgeFinset.filter (fun e => ∃ v ∈ B, v ∈ e)
  have hdeg : ∀ x ∈ B, G.degree x = ∑ e ∈ E_B, if x ∈ e then 1 else 0 := by
    intro x hx
    rw [← G.card_incidenceFinset_eq_degree x, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [E_B, Finset.mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, hxe⟩
      exact ⟨⟨he, x, hx, hxe⟩, hxe⟩
    · rintro ⟨⟨he, _⟩, hxe⟩
      exact ⟨he, hxe⟩
  calc
    ∑ x ∈ B, G.degree x
      = ∑ x ∈ B, ∑ e ∈ E_B, if x ∈ e then 1 else 0 := Finset.sum_congr rfl hdeg
    _ = ∑ e ∈ E_B, ∑ x ∈ B, if x ∈ e then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _e ∈ E_B, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        have hsub : B.filter (fun x => x ∈ e) ⊆ e.toFinset := by
          intro x hx
          exact Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
        calc
          #(B.filter (fun x => x ∈ e)) ≤ #e.toFinset := Finset.card_le_card hsub
          _ ≤ 2 := by
            induction e using Sym2.ind with
            | _ a b =>
              rw [Sym2.toFinset_mk_eq]
              exact Finset.card_le_two
    _ = 2 * #E_B := by simp [mul_comm]

/-- Edges incident to `B` and edges inside `univ \ B` partition `G.edgeFinset`. -/
private lemma card_incident_add_card_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    #(G.edgeFinset.filter (fun e => ∃ v ∈ B, v ∈ e)) +
      #(G.induce ((univ \ B : Finset V) : Set V)).edgeFinset = #G.edgeFinset := by
  rw [← G.card_filter_edgeFinset_toFinset_subset (univ \ B)]
  have hcompl :
      {e ∈ G.edgeFinset | e.toFinset ⊆ univ \ B} =
        G.edgeFinset.filter (fun e => ¬ (∃ v ∈ B, v ∈ e)) := by
    ext e
    simp only [Finset.mem_filter, Finset.subset_iff, Sym2.mem_toFinset, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_exists, not_and]
    tauto
  rw [hcompl]
  exact Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
    (p := fun e => ∃ v ∈ B, v ∈ e)

/-- Partitioning a finset `R` with `R.card < m * (s + 1)` into `m` parts each of size `≤ s + 1`. -/
private lemma exists_partition_bounded {V : Type*} [DecidableEq V]
    (R : Finset V) {m s : ℕ} (hm : 0 < m) (hR : R.card < m * (s + 1)) :
    ∃ B : Fin m → Finset V,
      (∀ v ∈ R, ∃ j : Fin m, v ∈ B j) ∧ (∀ j : Fin m, (B j).card ≤ s + 1) := by
  let φ : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let I : Fin m → Finset (Fin R.card) :=
    fun j => Finset.univ.filter (fun i : Fin R.card => i.val % m = j.val)
  let B : Fin m → Finset V := fun j => (I j).image (fun i => (φ.symm i).val)
  refine ⟨B, ?_, ?_⟩
  · intro v hv
    let i : Fin R.card := φ ⟨v, hv⟩
    refine ⟨⟨i.val % m, Nat.mod_lt _ hm⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨i, ?_, ?_⟩
    · simp [I]
    · simp [i]
  · intro j
    calc
      (B j).card ≤ (I j).card := Finset.card_image_le
      _ ≤ s + 1 := by
        let q : Fin R.card → Fin (s + 1) := fun i =>
          ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (by
            have hi : i.val < R.card := i.isLt
            linarith)⟩
        have hq_inj : Set.InjOn q (I j : Set (Fin R.card)) := by
          intro i₁ hi₁ i₂ hi₂ heq
          have hmod₁ : i₁.val % m = j.val := (Finset.mem_filter.mp hi₁).2
          have hmod₂ : i₂.val % m = j.val := (Finset.mem_filter.mp hi₂).2
          have hdiv : i₁.val / m = i₂.val / m := congrArg Fin.val heq
          apply Fin.ext
          have h1 := Nat.div_add_mod i₁.val m
          have h2 := Nat.div_add_mod i₂.val m
          rw [← h1, ← h2, hdiv, hmod₁, hmod₂]
        calc
          (I j).card = ((I j).image q).card := (Finset.card_image_of_injOn hq_inj).symm
          _ ≤ (Finset.univ : Finset (Fin (s + 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = s + 1 := Finset.card_fin (s + 1)

/-- The cardinality of the subtype of a finset coerced to a set equals the finset cardinality. -/
private lemma fintype_card_coe_set {V : Type*} (s : Finset V) :
    Fintype.card ↥(s : Set V) = s.card := by
  convert Fintype.card_coe s
  rfl

/-- Lifting an induced subgraph of an induced subgraph back to an induced subgraph of `G`. -/
private def iso_induce_induce {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (T : Finset ↥(A : Set V)) :
    ((G.induce (A : Set V)).induce (T : Set ↥(A : Set V))) ≃g
      G.induce ((T.map (Function.Embedding.subtype (· ∈ (A : Set V))) : Finset V) : Set V) where
  toFun x := ⟨x.1.1, by
    change x.1.1 ∈ T.map (Function.Embedding.subtype (· ∈ (A : Set V)))
    exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    let hyA : y.1 ∈ (A : Set V) := by
      have hy : y.1 ∈ T.map (Function.Embedding.subtype (· ∈ (A : Set V))) := y.2
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hy
      rw [← hx]
      exact x.2
    ⟨⟨y.1, hyA⟩, by
      have hy : y.1 ∈ T.map (Function.Embedding.subtype (· ∈ (A : Set V))) := y.2
      obtain ⟨x, hxT, hx⟩ := Finset.mem_map.mp hy
      have : (⟨y.1, hyA⟩ : ↥(A : Set V)) = x := Subtype.ext hx.symm
      rw [this]
      exact hxT⟩
  left_inv x := by cases x with | mk x hx => cases x; rfl
  right_inv y := by cases y; rfl
  map_rel_iff' := Iff.rfl

/-- Exact Finite Jiang-Seiver Regularization Lemma: any graph on `n ≥ 1` vertices with at least
`c * n ^ (1 + ε)` edges (for suitable `p, c`) contains a nonempty `(80 * p)`-almost-regular induced
subgraph `G[S]` with minimum degree `δ ≥ (c / 20) * |S| ^ ε`. -/
theorem jiang_seiver_regularization
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε c : ℝ} {p : ℕ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp4 : 4 ≤ p) (hp8 : 8 ≤ ((p : ℝ) / 2) ^ ε)
    (hc20 : 20 ≤ c) (hcp : (4 * (p : ℝ)) ^ (1 - ε) ≤ 2 * c)
    (hV : 0 < Fintype.card V)
    (hE : c * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ)) :
    ∃ (S : Finset V) (δ : ℕ), S.Nonempty ∧
      (∀ v : ↑(S : Set V), δ ≤ (G.induce (S : Set V)).degree v ∧
        (G.induce (S : Set V)).degree v ≤ (80 * p) * δ) ∧
      (c / 20) * (S.card : ℝ) ^ ε ≤ (δ : ℝ) := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    subst hn
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
    have hc_pos : (0 : ℝ) < c := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    -- Step 1: deduce `4 * p ≤ Fintype.card V` from `#G.edgeFinset ≤ n^2 / 2`.
    have h4p_le_n : 4 * p ≤ Fintype.card V := by
      have hdeg_sum : 2 * #G.edgeFinset ≤ Fintype.card V * Fintype.card V := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc
          ∑ v : V, G.degree v ≤ ∑ _v : V, Fintype.card V :=
            Finset.sum_le_sum fun v _ => (G.degree_lt_card_verts v).le
          _ = Fintype.card V * Fintype.card V := by simp
      have hdeg_sum_R : 2 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        have := (Nat.cast_le (α := ℝ)).mpr hdeg_sum
        push_cast at this
        linarith [sq (Fintype.card V : ℝ)]
      have hsplit : (Fintype.card V : ℝ) ^ 2 =
          (Fintype.card V : ℝ) ^ (1 + ε) * (Fintype.card V : ℝ) ^ (1 - ε) := by
        rw [← Real.rpow_add hn_pos]
        have : (1 + ε) + (1 - ε) = (2 : ℝ) := by ring
        rw [this, Real.rpow_two]
      have h2c_le : 2 * c ≤ (Fintype.card V : ℝ) ^ (1 - ε) := by
        have h1 : (2 * c) * (Fintype.card V : ℝ) ^ (1 + ε) ≤
            (Fintype.card V : ℝ) ^ (1 - ε) * (Fintype.card V : ℝ) ^ (1 + ε) := by
          calc
            (2 * c) * (Fintype.card V : ℝ) ^ (1 + ε)
              = 2 * (c * (Fintype.card V : ℝ) ^ (1 + ε)) := by ring
            _ ≤ 2 * (#G.edgeFinset : ℝ) := by linarith
            _ ≤ (Fintype.card V : ℝ) ^ 2 := hdeg_sum_R
            _ = (Fintype.card V : ℝ) ^ (1 - ε) * (Fintype.card V : ℝ) ^ (1 + ε) := by
                rw [hsplit, mul_comm]
        exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hn_pos _)
      have hrpow_le : (4 * (p : ℝ)) ^ (1 - ε) ≤ (Fintype.card V : ℝ) ^ (1 - ε) :=
        hcp.trans h2c_le
      have h4p_R : 4 * (p : ℝ) ≤ (Fintype.card V : ℝ) :=
        (Real.rpow_le_rpow_iff (by positivity) hn_pos.le (by linarith : 0 < 1 - ε)).mp hrpow_le
      exact_mod_cast h4p_R
    -- Step 2: set `s := n / (2 * p)` and establish arithmetic bounds.
    let s : ℕ := Fintype.card V / (2 * p)
    have h2p_pos : 0 < 2 * p := by omega
    have hs_ge2 : 2 ≤ s := (Nat.le_div_iff_mul_le h2p_pos).mpr (by omega)
    have hs_le_n : s ≤ Fintype.card V := Nat.div_le_self _ _
    have hn_le_4ps : Fintype.card V ≤ 4 * p * s := by
      have hdiv := Nat.div_add_mod (Fintype.card V) (2 * p)
      change 2 * p * s + Fintype.card V % (2 * p) = Fintype.card V at hdiv
      have hmod := Nat.mod_lt (Fintype.card V) h2p_pos
      have : 2 * p ≤ 2 * p * s := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    -- Step 3: choose `B₁` of size `s` with maximum degrees.
    obtain ⟨B₁, hB₁_card, hB₁_max⟩ := exists_top_subset (fun v => G.degree v) s hs_le_n
    set E_B₁ := G.edgeFinset.filter (fun e => ∃ v ∈ B₁, v ∈ e)
    -- Step 4: split into Type 1 and Type 2 depending on `#E_B₁`.
    by_cases htype : (#E_B₁ : ℝ) ≤ (c / 2) * (Fintype.card V : ℝ) ^ (1 + ε)
    · -- Type 1: few edges incident to `B₁`, extract a high-min-degree core in `univ \ B₁`.
      have hn_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
      have hn_rpow_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) ^ ε :=
        Real.one_le_rpow hn_ge1 hε0.le
      set x : ℝ := (c / 10) * (Fintype.card V : ℝ) ^ ε
      have hx_ge2 : 2 ≤ x := by
        have h1 : (2 : ℝ) ≤ c / 10 := by linarith
        calc
          (2 : ℝ) = 2 * 1 := by ring
          _ ≤ (c / 10) * (Fintype.card V : ℝ) ^ ε :=
              mul_le_mul h1 hn_rpow_ge1 (by norm_num) (by linarith)
      let δ : ℕ := ⌊x⌋₊
      have hδ_le : (δ : ℝ) ≤ (c / 10) * (Fintype.card V : ℝ) ^ ε :=
        Nat.floor_le (by linarith)
      have hδ_ge : (c / 20) * (Fintype.card V : ℝ) ^ ε ≤ (δ : ℝ) := by
        have hfl := Nat.sub_one_lt_floor x
        change x - 1 < (δ : ℝ) at hfl
        have : (c / 20) * (Fintype.card V : ℝ) ^ ε = x / 2 := by simp [x]; ring
        linarith
      obtain ⟨S, hS_sub, hS_minDeg, hS_edges⟩ :=
        exists_minDegree_subset G δ (univ \ B₁)
      have hpow_split : (Fintype.card V : ℝ) ^ (1 + ε) =
          (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ε := by
        rw [Real.rpow_add hn_pos, Real.rpow_one]
      have hS_edges_pos : (0 : ℝ) < (#(G.induce (S : Set V)).edgeFinset : ℝ) := by
        have hpart := card_incident_add_card_induce_sdiff G B₁
        have hpart_R : (#E_B₁ : ℝ) + (#(G.induce ((univ \ B₁ : Finset V) : Set V)).edgeFinset : ℝ) =
            (#G.edgeFinset : ℝ) := by exact_mod_cast hpart
        have hS_edges_R :
            (#(G.induce ((univ \ B₁ : Finset V) : Set V)).edgeFinset : ℝ) ≤
              (#(G.induce (S : Set V)).edgeFinset : ℝ) +
                (((univ \ B₁).card - S.card : ℕ) : ℝ) * (δ : ℝ) := by
          exact_mod_cast hS_edges
        have hcard_diff_le : (((univ \ B₁).card - S.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
          have : (univ \ B₁).card - S.card ≤ Fintype.card V :=
            (Nat.sub_le _ _).trans ((Finset.card_le_univ _))
          exact_mod_cast this
        have hloss : (((univ \ B₁).card - S.card : ℕ) : ℝ) * (δ : ℝ) ≤
            (c / 10) * (Fintype.card V : ℝ) ^ (1 + ε) := by
          calc
            (((univ \ B₁).card - S.card : ℕ) : ℝ) * (δ : ℝ)
              ≤ (Fintype.card V : ℝ) * ((c / 10) * (Fintype.card V : ℝ) ^ ε) :=
                mul_le_mul hcard_diff_le hδ_le (Nat.cast_nonneg _) hn_pos.le
            _ = (c / 10) * (Fintype.card V : ℝ) ^ (1 + ε) := by
                rw [hpow_split]; ring
        have hmain_pos : (0 : ℝ) < c * (Fintype.card V : ℝ) ^ (1 + ε) :=
          mul_pos hc_pos (Real.rpow_pos_of_pos hn_pos _)
        have hhalf : (c / 2) * (Fintype.card V : ℝ) ^ (1 + ε) =
            (1 / 2) * (c * (Fintype.card V : ℝ) ^ (1 + ε)) := by ring
        have htenth : (c / 10) * (Fintype.card V : ℝ) ^ (1 + ε) =
            (1 / 10) * (c * (Fintype.card V : ℝ) ^ (1 + ε)) := by ring
        linarith
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        subst hS_empty
        have hempty : #(G.induce ((∅ : Finset V) : Set V)).edgeFinset = 0 := by
          rw [← G.card_filter_edgeFinset_toFinset_subset ∅]
          apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro e he
          simp only [Finset.subset_empty]
          intro hto
          induction e using Sym2.ind with
          | _ a b =>
            have : a ∈ (s(a, b)).toFinset := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)
            rw [hto] at this
            exact Finset.notMem_empty a this
        rw [hempty] at hS_edges_pos
        norm_num at hS_edges_pos
      refine ⟨S, δ, hS_ne, ?_, ?_⟩
      · intro v
        refine ⟨hS_minDeg v, ?_⟩
        have hv_notB₁ : v.1 ∉ B₁ := (Finset.mem_sdiff.mp (hS_sub v.2)).2
        have hdeg_le_G : (G.induce (S : Set V)).degree v ≤ G.degree v.1 :=
          (SimpleGraph.Copy.induce G (S : Set V)).degree_le v
        have hmul_le : s * (G.induce (S : Set V)).degree v ≤ 2 * #E_B₁ := by
          calc
            s * (G.induce (S : Set V)).degree v
              = ∑ _x ∈ B₁, (G.induce (S : Set V)).degree v := by
                rw [Finset.sum_const, smul_eq_mul, hB₁_card]
            _ ≤ ∑ x ∈ B₁, G.degree x :=
                Finset.sum_le_sum fun x hx => hdeg_le_G.trans (hB₁_max x hx v.1 hv_notB₁)
            _ ≤ 2 * #E_B₁ := sum_degree_le_twice_card_incident G B₁
        have hmul_R : (s : ℝ) * ((G.induce (S : Set V)).degree v : ℝ) ≤
            c * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ε := by
          have h1 : (s : ℝ) * ((G.induce (S : Set V)).degree v : ℝ) ≤ 2 * (#E_B₁ : ℝ) := by
            exact_mod_cast hmul_le
          calc
            (s : ℝ) * ((G.induce (S : Set V)).degree v : ℝ)
              ≤ 2 * (#E_B₁ : ℝ) := h1
            _ ≤ 2 * ((c / 2) * (Fintype.card V : ℝ) ^ (1 + ε)) := by linarith
            _ = c * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ε := by
                rw [hpow_split]; ring
        have hn_le_4ps_R : (Fintype.card V : ℝ) ≤ 4 * (p : ℝ) * (s : ℝ) := by
          exact_mod_cast hn_le_4ps
        have hs_pos_R : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        have hdeg_R : ((G.induce (S : Set V)).degree v : ℝ) ≤
            4 * (p : ℝ) * c * (Fintype.card V : ℝ) ^ ε := by
          have hstep : (s : ℝ) * ((G.induce (S : Set V)).degree v : ℝ) ≤
              (s : ℝ) * (4 * (p : ℝ) * c * (Fintype.card V : ℝ) ^ ε) := by
            have hce_nonneg : 0 ≤ c * (Fintype.card V : ℝ) ^ ε := by positivity
            calc
              (s : ℝ) * ((G.induce (S : Set V)).degree v : ℝ)
                ≤ (Fintype.card V : ℝ) * (c * (Fintype.card V : ℝ) ^ ε) := by linarith
              _ ≤ (4 * (p : ℝ) * (s : ℝ)) * (c * (Fintype.card V : ℝ) ^ ε) :=
                  mul_le_mul_of_nonneg_right hn_le_4ps_R hce_nonneg
              _ = (s : ℝ) * (4 * (p : ℝ) * c * (Fintype.card V : ℝ) ^ ε) := by ring
          exact le_of_mul_le_mul_left hstep hs_pos_R
        have hdeg_80 : ((G.induce (S : Set V)).degree v : ℝ) ≤ ((80 * p * δ : ℕ) : ℝ) := by
          push_cast
          have h20 : c * (Fintype.card V : ℝ) ^ ε ≤ 20 * (δ : ℝ) := by linarith
          calc
            ((G.induce (S : Set V)).degree v : ℝ)
              ≤ 4 * (p : ℝ) * (c * (Fintype.card V : ℝ) ^ ε) := by linarith
            _ ≤ 4 * (p : ℝ) * (20 * (δ : ℝ)) :=
                mul_le_mul_of_nonneg_left h20 (by positivity)
            _ = 80 * (p : ℝ) * (δ : ℝ) := by ring
        exact_mod_cast hdeg_80
      · have hScard_le : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by
          exact_mod_cast Finset.card_le_univ S
        have hrpow : (S.card : ℝ) ^ ε ≤ (Fintype.card V : ℝ) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hScard_le hε0.le
        calc
          (c / 20) * (S.card : ℝ) ^ ε
            ≤ (c / 20) * (Fintype.card V : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ ≤ (δ : ℝ) := hδ_ge
    · -- Type 2: many edges incident to `B₁`, partition `univ \ B₁` and recurse.
      push Not at htype
      set m : ℕ := 2 * p
      have hm_pos : 0 < m := by omega
      have hR_card : (univ \ B₁).card < m * (s + 1) := by
        have h1 : (univ \ B₁).card ≤ Fintype.card V := Finset.card_le_univ _
        have hdiv := Nat.div_add_mod (Fintype.card V) m
        have hmod := Nat.mod_lt (Fintype.card V) hm_pos
        change m * s + Fintype.card V % m = Fintype.card V at hdiv
        have hmul : m * (s + 1) = m * s + m := by ring
        omega
      obtain ⟨B, hB_cover, hB_card⟩ := exists_partition_bounded (univ \ B₁) hm_pos hR_card
      let A : Fin m → Finset V := fun j => B₁ ∪ B j
      -- Every edge in `E_B₁` lies inside `A j` for some `j : Fin m`.
      have hcover_edges :
          E_B₁ ⊆ Finset.univ.biUnion (fun j : Fin m => {e ∈ G.edgeFinset | e.toFinset ⊆ A j}) := by
        intro e he
        obtain ⟨heG, u, huB₁, hue⟩ := Finset.mem_filter.mp he
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hue
        refine Finset.mem_biUnion.mpr ?_
        by_cases hw : w ∈ B₁
        · refine ⟨⟨0, hm_pos⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨heG, ?_⟩⟩
          intro z hz
          rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_union_left _ huB₁
          · exact Finset.mem_union_left _ hw
        · obtain ⟨j, hj⟩ := hB_cover w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
          refine ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨heG, ?_⟩⟩
          intro z hz
          rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_union_left _ huB₁
          · exact Finset.mem_union_right _ hj
      have hsum_ge :
          #E_B₁ ≤ ∑ j : Fin m, #(G.induce (A j : Set V)).edgeFinset := by
        calc
          #E_B₁ ≤ #(Finset.univ.biUnion
              (fun j : Fin m => {e ∈ G.edgeFinset | e.toFinset ⊆ A j})) :=
            Finset.card_le_card hcover_edges
          _ ≤ ∑ j : Fin m, #{e ∈ G.edgeFinset | e.toFinset ⊆ A j} := Finset.card_biUnion_le
          _ = ∑ j : Fin m, #(G.induce (A j : Set V)).edgeFinset :=
            Finset.sum_congr rfl fun j _ => G.card_filter_edgeFinset_toFinset_subset (A j)
      -- Pigeonhole: find `j : Fin m` with many induced edges.
      have hex_j : ∃ j : Fin m,
          (c / (4 * (p : ℝ))) * (Fintype.card V : ℝ) ^ (1 + ε) <
            (#(G.induce (A j : Set V)).edgeFinset : ℝ) := by
        by_contra hall
        push Not at hall
        have hsum_le :
            (∑ j : Fin m, (#(G.induce (A j : Set V)).edgeFinset : ℝ)) ≤
              (c / 2) * (Fintype.card V : ℝ) ^ (1 + ε) := by
          calc
            (∑ j : Fin m, (#(G.induce (A j : Set V)).edgeFinset : ℝ))
              ≤ ∑ _j : Fin m, ((c / (4 * (p : ℝ))) * (Fintype.card V : ℝ) ^ (1 + ε)) :=
                Finset.sum_le_sum fun j _ => hall j
            _ = (m : ℝ) * ((c / (4 * (p : ℝ))) * (Fintype.card V : ℝ) ^ (1 + ε)) := by
                simp
            _ = (c / 2) * (Fintype.card V : ℝ) ^ (1 + ε) := by
                have hm_cast : (m : ℝ) = 2 * (p : ℝ) := by simp [m]
                rw [hm_cast]
                field_simp [hp_pos.ne']
                ring
        have hsum_ge_R : (#E_B₁ : ℝ) ≤ ∑ j : Fin m, (#(G.induce (A j : Set V)).edgeFinset : ℝ) := by
          exact_mod_cast hsum_ge
        linarith
      obtain ⟨j, hj_edges⟩ := hex_j
      -- Size bounds on `A j`.
      have hAj_le_2s1 : (A j).card ≤ 2 * s + 1 := by
        calc
          (A j).card ≤ B₁.card + (B j).card := Finset.card_union_le B₁ (B j)
          _ ≤ s + (s + 1) := by have := hB_card j; omega
          _ = 2 * s + 1 := by omega
      have h2s1_mul_p : (2 * s + 1) * p ≤ 2 * Fintype.card V := by
        have hmul : (2 * p) * s ≤ Fintype.card V := Nat.mul_div_le (Fintype.card V) (2 * p)
        nlinarith
      have hAj_mul_p : (A j).card * p ≤ 2 * Fintype.card V :=
        (Nat.mul_le_mul_right p hAj_le_2s1).trans h2s1_mul_p
      have hAj_lt_n : (A j).card < Fintype.card V := by
        have h4 : (2 * s + 1) * 4 ≤ (2 * s + 1) * p := Nat.mul_le_mul_left _ hp4
        omega
      have hAj_pos : 0 < (A j).card := by
        by_contra h0
        have hAempty : A j = ∅ := Finset.card_eq_zero.mp (by omega)
        have hempty : #(G.induce (A j : Set V)).edgeFinset = 0 := by
          rw [← G.card_filter_edgeFinset_toFinset_subset (A j), hAempty]
          apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro e _
          simp only [Finset.subset_empty]
          intro hto
          induction e using Sym2.ind with
          | _ a b =>
            have : a ∈ (s(a, b)).toFinset := Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)
            rw [hto] at this
            exact Finset.notMem_empty a this
        rw [hempty] at hj_edges
        have hpos : (0 : ℝ) < (c / (4 * (p : ℝ))) * (Fintype.card V : ℝ) ^ (1 + ε) := by
          positivity
        linarith
      -- Show `c * |A j| ^ (1 + ε) ≤ #(G.induce (A j)).edgeFinset`.
      have hAj_edges :
          c * (Fintype.card ↥(A j : Set V) : ℝ) ^ (1 + ε) ≤
            (#(G.induce (A j : Set V)).edgeFinset : ℝ) := by
        rw [fintype_card_coe_set]
        have hscale : ((p : ℝ) / 2) * ((A j).card : ℝ) ≤ (Fintype.card V : ℝ) := by
          have : ((A j).card : ℝ) * (p : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by
            exact_mod_cast hAj_mul_p
          linarith
        have hrpow_scale :
            (((p : ℝ) / 2) * ((A j).card : ℝ)) ^ (1 + ε) ≤ (Fintype.card V : ℝ) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hscale (by linarith)
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at hrpow_scale
        have hp_rpow : 4 * (p : ℝ) ≤ ((p : ℝ) / 2) ^ (1 + ε) := by
          rw [Real.rpow_add (by positivity), Real.rpow_one]
          have := mul_le_mul_of_nonneg_left hp8 (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2)
          linarith
        have h4p_scale :
            (4 * (p : ℝ)) * ((A j).card : ℝ) ^ (1 + ε) ≤ (Fintype.card V : ℝ) ^ (1 + ε) := by
          calc
            (4 * (p : ℝ)) * ((A j).card : ℝ) ^ (1 + ε)
              ≤ ((p : ℝ) / 2) ^ (1 + ε) * ((A j).card : ℝ) ^ (1 + ε) :=
                mul_le_mul_of_nonneg_right hp_rpow (by positivity)
            _ ≤ (Fintype.card V : ℝ) ^ (1 + ε) := hrpow_scale
        have hmul_c := mul_le_mul_of_nonneg_left h4p_scale
          (by positivity : (0 : ℝ) ≤ c / (4 * (p : ℝ)))
        have hlhs : (c / (4 * (p : ℝ))) * ((4 * (p : ℝ)) * ((A j).card : ℝ) ^ (1 + ε)) =
            c * ((A j).card : ℝ) ^ (1 + ε) := by
          field_simp [hp_pos.ne']
        linarith
      -- Apply the induction hypothesis to `G.induce (A j)`.
      have hcard_lt : Fintype.card ↥(A j : Set V) < Fintype.card V := by
        rw [fintype_card_coe_set]
        exact hAj_lt_n
      have hcard_pos : 0 < Fintype.card ↥(A j : Set V) := by
        rw [fintype_card_coe_set]
        exact hAj_pos
      obtain ⟨T, δ, hT_ne, hT_deg, hT_δ⟩ :=
        ih (Fintype.card ↥(A j : Set V)) hcard_lt (G.induce (A j : Set V)) hcard_pos hAj_edges rfl
      -- Lift `T` back to a finset `S : Finset V` via `iso_induce_induce`.
      let emb : ↥(A j : Set V) ↪ V := Function.Embedding.subtype (· ∈ (A j : Set V))
      let S : Finset V := T.map emb
      let e := iso_induce_induce G (A j) T
      refine ⟨S, δ, hT_ne.map, ?_, ?_⟩
      · intro v
        have hdeg_eq : (G.induce (S : Set V)).degree v =
            ((G.induce (A j : Set V)).induce (T : Set ↥(A j : Set V))).degree (e.symm v) := by
          have h := e.degree_eq (e.symm v)
          rw [e.apply_symm_apply] at h
          exact h
        rw [hdeg_eq]
        exact hT_deg (e.symm v)
      · have hScard : S.card = T.card := Finset.card_map emb
        rw [hScard]
        exact hT_δ

/-- Exact Finite Jiang-Seiver Regularization reduction for extremal numbers:
to prove `extremalNumber n H ≤ C * n ^ (1 + ε)` for `0 < ε < 1`, it suffices to prove
that for every `K ≥ 1` there exist `δ₀` and `C_reg > 0` such that every `H`-free
`K`-almost-regular graph `G` with minimum degree `δ ≥ δ₀` satisfies `δ ≤ C_reg * |V(G)| ^ ε`. -/
theorem extremalNumber_le_of_almostRegular
    {W : Type*} (H : SimpleGraph W) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hreg : ∀ K : ℕ, 1 ≤ K → ∃ δ₀ : ℕ, ∃ C_reg : ℝ, 0 < C_reg ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (δ : ℕ), H.Free G → δ₀ ≤ δ →
        (∀ v : V, δ ≤ G.degree v ∧ G.degree v ≤ K * δ) →
        (δ : ℝ) ≤ C_reg * (Fintype.card V : ℝ) ^ ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨p, hp4, hp8⟩ := exists_param_p hε0
  obtain ⟨δ₀, C_reg, hCreg_pos, hreg_K⟩ := hreg (80 * p) (by omega)
  let C : ℝ :=
    max (max 20 ((4 * (p : ℝ)) ^ (1 - ε) / 2)) (max (20 * (δ₀ : ℝ)) (20 * C_reg + 1))
  have hC20 : 20 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC_pos : 0 < C := by linarith
  have hCp : (4 * (p : ℝ)) ^ (1 - ε) ≤ 2 * C := by
    have : (4 * (p : ℝ)) ^ (1 - ε) / 2 ≤ C :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hCδ₀ : 20 * (δ₀ : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCCreg : 20 * C_reg < C := by
    have : 20 * C_reg + 1 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun n => ?_⟩
  have hnonneg : 0 ≤ C * (n : ℝ) ^ (1 + ε) := by positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [SimpleGraph.extremalNumber_le_iff_of_nonneg H hnonneg]
  intro G _ hfree
  by_contra hlt
  push Not at hlt
  have hE_pos : 0 < #G.edgeFinset := by
    have : (0 : ℝ) < (#G.edgeFinset : ℝ) := lt_of_le_of_lt hnonneg hlt
    exact_mod_cast this
  have hn_pos : 0 < Fintype.card (Fin n) := by
    by_contra h0
    have hn0 : n = 0 := by simpa using h0
    subst hn0
    have hempty : G.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ a _ => exact Fin.elim0 a
    rw [hempty, Finset.card_empty] at hE_pos
    exact lt_irrefl 0 hE_pos
  have hE_le : C * (Fintype.card (Fin n) : ℝ) ^ (1 + ε) ≤ (#G.edgeFinset : ℝ) := by
    simpa [Fintype.card_fin] using hlt.le
  obtain ⟨S, δ, hS_ne, hS_deg, hS_δ⟩ :=
    jiang_seiver_regularization G hε0 hε1 hp4 hp8 hC20 hCp hn_pos hE_le
  have hS_free : H.Free (G.induce (S : Set (Fin n))) := by
    intro hcont
    exact hfree (hcont.trans ⟨SimpleGraph.Copy.induce G (S : Set (Fin n))⟩)
  have hS_card_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.one_le_card.mpr hS_ne
  have hS_rpow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) ^ ε :=
    Real.one_le_rpow hS_card_ge1 hε0.le
  have hδ₀_le_δ : δ₀ ≤ δ := by
    have : (δ₀ : ℝ) ≤ (δ : ℝ) := by
      calc
        (δ₀ : ℝ) ≤ C / 20 := by linarith
        _ = (C / 20) * 1 := by ring
        _ ≤ (C / 20) * (S.card : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hS_rpow_ge1 (by positivity)
        _ ≤ (δ : ℝ) := hS_δ
    exact_mod_cast this
  have hδ_le := hreg_K ↥(S : Set (Fin n)) (G.induce (S : Set (Fin n))) δ
    hS_free hδ₀_le_δ hS_deg
  rw [fintype_card_coe_set] at hδ_le
  have hS_rpow_pos : (0 : ℝ) < (S.card : ℝ) ^ ε := by
    have : (0 : ℝ) < (S.card : ℝ) := by linarith
    exact Real.rpow_pos_of_pos this ε
  have hC_le_Creg : C / 20 ≤ C_reg :=
    le_of_mul_le_mul_right (hS_δ.trans hδ_le) hS_rpow_pos
  linarith

end Erdos571
