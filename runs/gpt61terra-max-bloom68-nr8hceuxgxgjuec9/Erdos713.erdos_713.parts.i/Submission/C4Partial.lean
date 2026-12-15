import FormalConjecturesUtil

/-!
Partial development toward ex(n,C₄) ~ 1/2 n^(3/2).
This file is independent of Submission.Spec.  All remaining hypotheses in
conditional theorems are explicit and no global axioms are introduced.
-/

open Filter SimpleGraph Finset
open scoped BigOperators Topology LinearAlgebra.Projectivization Classical

namespace C4Investigation

abbrev C4 : SimpleGraph (Fin 4) := cycleGraph 4

lemma c4_bipartite : C4.IsBipartite := by
  apply (chromaticNumber_le_two_iff_isBipartite).mp
  rw [chromaticNumber_cycleGraph_of_even 4 (by decide) (by decide)]

lemma c4_not_acyclic : ¬ C4.IsAcyclic := by
  intro h
  exact h (cycleGraph.cycle 1) cycleGraph.isCycle_cycle

lemma c4_edges : C4.edgeFinset.card = 4 := by
  decide

/-- Four distinct vertices spanning a (possibly chorded) 4-cycle give a copy. -/
theorem c4_copy_of_common_neighbors {V : Type*} (G : SimpleGraph V)
    {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hay : G.Adj a y)
    (hbx : G.Adj b x) (hby : G.Adj b y) : Nonempty (C4.Copy G) := by
  let f : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hax.ne, hay.ne, hbx.ne, hby.ne, hax.ne.symm, hay.ne.symm,
        hbx.ne.symm, hby.ne.symm, hab.symm, hxy.symm]
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try { exfalso; revert hij; decide }
  all_goals norm_num [f]
  all_goals first | exact hax | exact hay | exact hbx | exact hby | exact hax.symm | exact hay.symm | exact hbx.symm | exact hby.symm

/-- A C4-free graph has at most one common neighbor of any two distinct vertices. -/
theorem common_neighbor_unique {V : Type*} {G : SimpleGraph V} (hfree : C4.Free G)
    {a b x y : V} (hab : a ≠ b)
    (hax : G.Adj a x) (hay : G.Adj a y)
    (hbx : G.Adj b x) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  exact hfree (c4_copy_of_common_neighbors G hab hxy hax hay hbx hby)

/-- Conversely, unique common neighbors preclude a non-induced C4 copy. -/
theorem c4_free_of_common_neighbor_unique {V : Type*} {G : SimpleGraph V}
    (h : ∀ ⦃a b x y⦄, a ≠ b → G.Adj a x → G.Adj a y →
      G.Adj b x → G.Adj b y → x = y) : C4.Free G := by
  rintro ⟨f⟩
  have hf : ∀ {i j : Fin 4}, C4.Adj i j → G.Adj (f i) (f j) := f.toHom.map_adj
  have h02 : f 0 ≠ f 2 := fun heq => by
    exact (by decide : (0 : Fin 4) ≠ 2) (f.injective heq)
  have h13 : f 1 ≠ f 3 := fun heq => by
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective heq)
  apply h13
  apply h h02
  all_goals (apply hf; decide)

/-- Points of the projective plane over a field. -/
abbrev Point (F : Type*) [Field F] := ℙ F (Fin 3 → F)

noncomputable instance pointFintype (F : Type*) [Field F] [Fintype F] : Fintype (Point F) :=
  Fintype.ofFinite (Point F)

/-- The Erdős–Rényi orthogonal-polarity graph (loops are removed). -/
def polarityGraph (F : Type*) [Field F] : SimpleGraph (Point F) where
  Adj a b := a ≠ b ∧ Projectivization.orthogonal a b
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

theorem polarityGraph_c4_free (F : Type*) [Field F] : C4.Free (polarityGraph F) := by
  apply c4_free_of_common_neighbor_unique
  intro a b x y hab hax hay hbx hby
  exact (Configuration.ofField.eq_or_eq_of_orthogonal hax.2 hbx.2 hay.2 hby.2).resolve_left hab

/-- The projective plane has q²+q+1 points. -/
theorem point_card (F : Type*) [Field F] [Fintype F] :
    Fintype.card (Point F) = (Fintype.card F) ^ 2 + Fintype.card F + 1 := by
  have h := Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F)
  simpa [Finset.sum_range_succ, Nat.card_eq_fintype_card, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using h

/-- The abstract order of the projective plane of `F` is |F|. -/
theorem point_order (F : Type*) [Field F] [Fintype F] :
    Configuration.ProjectivePlane.order (Point F) (Point F) = Fintype.card F := by
  classical
  have h := Configuration.ProjectivePlane.card_points (Point F) (Point F)
  rw [point_card F] at h
  rcases lt_trichotomy (Configuration.ProjectivePlane.order (Point F) (Point F))
      (Fintype.card F) with hlt | heq | hgt
  · nlinarith
  · exact heq
  · nlinarith

/-- Every projective point is orthogonal to exactly q+1 projective points. -/
theorem orthogonal_card (F : Type*) [Field F] [Fintype F] (v : Point F) :
    Fintype.card {w : Point F // Projectivization.orthogonal v w} = Fintype.card F + 1 := by
  classical
  have h := Configuration.ProjectivePlane.lineCount_eq (Point F) v
  rw [point_order F] at h
  simpa [Configuration.lineCount, Configuration.ofField.mem_iff, Nat.card_eq_fintype_card] using h

/-- Deleting the possible self-loop removes at most one of the q+1 incidences. -/
theorem polarityGraph_min_degree (F : Type*) [Field F] [Fintype F] (v : Point F) :
    Fintype.card F ≤ (polarityGraph F).degree v := by
  classical
  let N := Finset.univ.filter (fun w : Point F => Projectivization.orthogonal v w)
  have hN : N.card = Fintype.card F + 1 := by
    simpa [N, Fintype.card_subtype] using orthogonal_card F v
  have hn : (polarityGraph F).neighborFinset v = N.erase v := by
    ext w
    rw [(polarityGraph F).mem_neighborFinset v w, Finset.mem_erase]
    change (v ≠ w ∧ Projectivization.orthogonal v w) ↔ (w ≠ v ∧ w ∈ N)
    simp [N, eq_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
  by_cases hv : v ∈ N
  · have := Finset.card_erase_add_one hv
    omega
  · rw [Finset.erase_eq_of_notMem hv, hN]
    omega

/-- A polarity graph has at least q(q²+q+1)/2 edges, with no parity assumption. -/
theorem polarityGraph_edges_lower (F : Type*) [Field F] [Fintype F] :
    Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1) ≤
      2 * (polarityGraph F).edgeFinset.card := by
  classical
  have hsum : (∑ v : Point F, Fintype.card F) ≤ ∑ v : Point F, (polarityGraph F).degree v :=
    Finset.sum_le_sum fun v _ => polarityGraph_min_degree F v
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  simpa [point_card, Nat.mul_comm] using hsum

/-- The lower bound at q²+q+1 works for every finite field of order q. -/
theorem extremal_lower_of_field (F : Type*) [Field F] [Fintype F] :
    Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1) ≤
      2 * extremalNumber (Fintype.card F ^ 2 + Fintype.card F + 1) C4 := by
  classical
  have h := card_edgeFinset_le_extremalNumber (polarityGraph_c4_free F)
  rw [point_card F] at h
  exact (polarityGraph_edges_lower F).trans (Nat.mul_le_mul_left 2 h)

/-- Every prime-power order supports a finite field, hence a polarity graph. -/
theorem extremal_lower_of_prime_power {q : ℕ} (hq : IsPrimePow q) :
    q * (q ^ 2 + q + 1) ≤ 2 * extremalNumber (q ^ 2 + q + 1) C4 := by
  have hfield : Nonempty (Field (Fin q)) := Fintype.nonempty_field_iff.mpr (by simpa using hq)
  let : Field (Fin q) := Classical.choice hfield
  simpa using extremal_lower_of_field (Fin q)

/-- In particular, the construction applies at every prime order. -/
theorem extremal_lower_of_prime {p : ℕ} (hp : p.Prime) :
    p * (p ^ 2 + p + 1) ≤ 2 * extremalNumber (p ^ 2 + p + 1) C4 :=
  extremal_lower_of_prime_power hp.isPrimePow


/-- Counting ordered paths of length two: distinct centers give disjoint sets
    of endpoint pairs, since a C4-free graph has unique common neighbors. -/
theorem sum_degree_offDiag_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : C4.Free G) :
    (∑ v : V, (G.degree v * G.degree v - G.degree v)) ≤
      Fintype.card V * Fintype.card V - Fintype.card V := by
  classical
  let pairs (v : V) := (G.neighborFinset v).offDiag
  have hdis : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint pairs := by
    intro v _ w _ hvw
    apply Finset.disjoint_left.mpr
    intro ab hv hw
    obtain ⟨hva, hvb, hab⟩ := Finset.mem_offDiag.mp hv
    obtain ⟨hwa, hwb, _⟩ := Finset.mem_offDiag.mp hw
    have heq : v = w := common_neighbor_unique hfree hab
      ((G.mem_neighborFinset v ab.1).mp hva).symm
      ((G.mem_neighborFinset w ab.1).mp hwa).symm
      ((G.mem_neighborFinset v ab.2).mp hvb).symm
      ((G.mem_neighborFinset w ab.2).mp hwb).symm
    exact hvw heq
  have hsub : (Finset.univ.biUnion pairs) ⊆ (Finset.univ : Finset V).offDiag := by
    intro ab hab
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hab
    exact Finset.offDiag_mono (Finset.subset_univ _) hv
  calc
    (∑ v : V, (G.degree v * G.degree v - G.degree v)) =
        (Finset.univ.biUnion pairs).card := by
      rw [Finset.card_biUnion hdis]
      apply Finset.sum_congr rfl
      intro v _
      simp [pairs, Finset.offDiag_card, G.card_neighborFinset_eq_degree]
    _ ≤ ((Finset.univ : Finset V).offDiag).card := Finset.card_le_card hsub
    _ = Fintype.card V * Fintype.card V - Fintype.card V := by
      simp [Finset.offDiag_card]

/-- A cast-friendly form of d(d-1), valid including d = 0. -/
lemma cast_mul_self_sub (d : ℕ) :
    ((d * d - d : ℕ) : ℝ) = (d : ℝ) ^ 2 - (d : ℝ) := by
  have h : d ≤ d * d := by
    by_cases hd : d = 0
    · simp [hd]
    · have hd' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      nlinarith
  rw [Nat.cast_sub h]
  push_cast
  ring

/-- Reiman's quadratic inequality for a C4-free graph. -/
theorem c4_free_quadratic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : C4.Free G) :
    (2 * (G.edgeFinset.card : ℝ)) ^ 2 ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 2 - Fintype.card V +
        2 * (G.edgeFinset.card : ℝ)) := by
  classical
  have hcount := sum_degree_offDiag_le G hfree
  have hcountR :
      (∑ v : V, (((G.degree v * G.degree v - G.degree v : ℕ) : ℝ))) ≤
        (((Fintype.card V * Fintype.card V - Fintype.card V : ℕ) : ℝ)) := by
    exact_mod_cast hcount
  simp only [cast_mul_self_sub] at hcountR
  rw [Finset.sum_sub_distrib] at hcountR
  have hdegrees : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hdegrees] at hcountR
  have hsum_sq : (∑ v : V, (G.degree v : ℝ) ^ 2) ≤
      (Fintype.card V : ℝ) ^ 2 - Fintype.card V + 2 * (G.edgeFinset.card : ℝ) := by
    linarith
  have hcauchy : (∑ v : V, (G.degree v : ℝ)) ^ 2 ≤
      (∑ v : V, (G.degree v : ℝ) ^ 2) * (Fintype.card V : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => (G.degree v : ℝ)) (fun _ => (1 : ℝ))
  rw [hdegrees] at hcauchy
  have hm := mul_le_mul_of_nonneg_right hsum_sq (show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _)
  nlinarith

/-- An elementary root bound for the preceding quadratic inequality. -/
lemma quadratic_root_bound {x y : ℝ} (hx : 0 ≤ x)
    (h : y ^ 2 ≤ x - 1 + y) : y ≤ Real.sqrt x + 1 := by
  by_contra hn
  have hgt : Real.sqrt x + 1 < y := lt_of_not_ge hn
  have hsqrt := Real.sq_sqrt hx
  have hsqrtnonneg := Real.sqrt_nonneg x
  have hp : 0 < (y - (Real.sqrt x + 1)) * (y + Real.sqrt x) := by
    exact mul_pos (by linarith) (by linarith)
  nlinarith

/-- An elementary upper bound with the sharp n^(3/2)/2 leading term. -/
theorem c4_free_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : C4.Free G) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 *
      (Real.sqrt (Fintype.card V : ℝ) + 1) := by
  classical
  let N : ℝ := Fintype.card V
  let M : ℝ := G.edgeFinset.card
  by_cases hN : N = 0
  · have hv : Fintype.card V = 0 := by
      dsimp [N] at hN
      exact_mod_cast hN
    have hm := card_edgeFinset_le_card_choose_two (G := G)
    rw [hv] at hm
    have hm0 : G.edgeFinset.card = 0 := by simpa using hm
    simp [N, hN, hm0]
  · have hNpos : 0 < N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hN)
    have hquad : (2 * M) ^ 2 ≤ N * (N ^ 2 - N + 2 * M) :=
      c4_free_quadratic G hfree
    have hmul : (2 * M) ^ 2 ≤ (N - 1 + 2 * M / N) * N ^ 2 := by
      have hid : (N - 1 + 2 * M / N) * N ^ 2 = N * (N ^ 2 - N + 2 * M) := by
        field_simp
      rw [hid]
      exact hquad
    have hy : (2 * M / N) ^ 2 ≤ N - 1 + 2 * M / N := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hNpos)]
      exact hmul
    have hb := quadratic_root_bound hNpos.le hy
    have hb' := (div_le_iff₀ hNpos).mp hb
    dsimp [N, M] at hb' ⊢
    nlinarith

/-- The corresponding upper bound for the extremal number. -/
theorem extremal_upper (n : ℕ) :
    (extremalNumber n C4 : ℝ) ≤ (n : ℝ) / 2 * (Real.sqrt n + 1) := by
  classical
  have hnonneg : 0 ≤ (n : ℝ) / 2 * (Real.sqrt n + 1) := by positivity
  have h := (extremalNumber_le_iff_of_nonneg (V := Fin n) C4 hnonneg).2
    (fun G _ hfree => by
      have hbound := c4_free_edges_le G hfree
      simp only [Fintype.card_fin] at hbound
      convert hbound using 1
      · rfl
      · apply congrArg (fun x : ℕ => (x : ℝ))
        apply congrArg Finset.card
        ext e
        simp only [mem_edgeFinset])
  simpa using h


/-- Padding a C4-free graph by isolated vertices preserves C4-freeness. -/
theorem c4_free_map {V W : Type*} (G : SimpleGraph V) (hfree : C4.Free G)
    (f : V ↪ W) : C4.Free (G.map f) := by
  apply c4_free_of_common_neighbor_unique
  intro a b x y hab hax hay hbx hby
  obtain ⟨a', x', hax', rfl, rfl⟩ := (SimpleGraph.map_adj f G a x).mp hax
  obtain ⟨b', y', hby', rfl, rfl⟩ := (SimpleGraph.map_adj f G b y).mp hby
  have hab' : a' ≠ b' := fun h => hab (congrArg f h)
  have hay' : G.Adj a' y' := SimpleGraph.map_adj_apply.mp hay
  have hbx' : G.Adj b' x' := SimpleGraph.map_adj_apply.mp hbx
  exact congrArg f (common_neighbor_unique hfree hab' hax' hay' hbx' hby')

lemma c4_ne_bot : C4 ≠ ⊥ := by
  intro h
  have hadj : C4.Adj 0 1 := by decide
  rw [h] at hadj
  exact hadj

/-- Unlike extremal numbers of patterns with isolated vertices, ex(n,C4) is
    monotone: isolated vertices can always be added to a C4-free graph. -/
theorem extremal_mono {m n : ℕ} (h : m ≤ n) :
    extremalNumber m C4 ≤ extremalNumber n C4 := by
  classical
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin m) c4_ne_bot
  have hG' := isExtremal_free_iff.mp hG
  simp only [Fintype.card_fin] at hG'
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  have hlower := card_edgeFinset_le_extremalNumber (c4_free_map G hG'.1 f)
  have hcard : (G.map f).edgeFinset.card = G.edgeFinset.card := by
    have hm := card_edgeFinset_map f G
    convert hm using 1; congr 1; ext e; simp only [mem_edgeFinset]
  rw [hcard] at hlower
  simp only [Fintype.card_fin] at hlower
  rw [← hG'.2]
  convert hlower using 1


/-- Bertrand's postulate supplies a field order within a fixed factor of √n.
    This gives a uniform n^(3/2) lower bound, though not the sharp constant. -/
theorem extremal_lower_all (n : ℕ) (hn : 64 ≤ n) :
    (n : ℝ) * Real.sqrt n / 128 ≤ (extremalNumber n C4 : ℝ) := by
  have hs8 : 8 ≤ n.sqrt := by
    apply Nat.le_sqrt'.2
    omega
  have ht : 0 < n.sqrt / 4 := by omega
  obtain ⟨p, hp, hpgt, hple⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n.sqrt / 4) (by omega)
  have hslarge : 2 * p ≤ n.sqrt := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hsq := Nat.sqrt_le n
  have hslarge_sq := Nat.mul_self_le_mul_self hslarge
  have hsize : p ^ 2 + p + 1 ≤ n := by nlinarith
  have hlt := Nat.lt_succ_sqrt n
  have hsplus : n.sqrt + 1 ≤ 4 * p := by omega
  have hplus_sq := Nat.mul_self_le_mul_self hsplus
  have hn_nat : n ≤ 16 * p ^ 2 := by nlinarith
  have hnR : (n : ℝ) ≤ 16 * (p : ℝ) ^ 2 := by exact_mod_cast hn_nat
  have hsqrtR : Real.sqrt (n : ℝ) ≤ 4 * (p : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hm := extremal_mono hsize
  have hl := (extremal_lower_of_prime hp).trans (Nat.mul_le_mul_left 2 hm)
  have hlR : (p : ℝ) * ((p : ℝ) ^ 2 + p + 1) ≤ 2 * (extremalNumber n C4 : ℝ) := by
    exact_mod_cast hl
  have hprod : (n : ℝ) * Real.sqrt (n : ℝ) ≤
      (16 * (p : ℝ) ^ 2) * (4 * (p : ℝ)) := by
    gcongr
  have hpos : 0 ≤ (p : ℝ) * ((p : ℝ) + 1) := by positivity
  nlinarith


lemma nat_rpow_three_halves (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  by_cases hn : n = 0
  · simp [hn]
  · have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have he : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [he, Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Unconditional Θ(n^(3/2)) growth.  This is strictly weaker than a
    positive asymptotic equivalent, whose leading constant is not proved here. -/
theorem c4_theta : Asymptotics.IsTheta atTop
    (fun n : ℕ => (extremalNumber n C4 : ℝ)) (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr hnR
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hdiff : 0 ≤ (n : ℝ) * (Real.sqrt n - 1) := mul_nonneg hn0 (by linarith)
    have hb := extremal_upper n
    simp only [nat_rpow_three_halves, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (extremalNumber n C4 : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (mul_nonneg hn0 (Real.sqrt_nonneg _)), one_mul]
    nlinarith
  · apply Asymptotics.IsBigO.of_bound 128
    filter_upwards [eventually_ge_atTop (64 : ℕ)] with n hn
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hb := extremal_lower_all n hn
    simp only [nat_rpow_three_halves, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (extremalNumber n C4 : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (mul_nonneg hn0 (Real.sqrt_nonneg _))]
    nlinarith


/-- A precise analytic reduction: if prime powers p(n) fit in n vertices and
    p(n)/√n tends to one, then the exact C4 power law follows.  No gap
    assertion is assumed implicitly: each hypothesis is explicit. -/
theorem c4_equivalent_of_approximating_prime_powers (p : ℕ → ℕ)
    (hprimepow : ∀ᶠ n in atTop, IsPrimePow (p n))
    (hsize : ∀ᶠ n in atTop, p n ^ 2 + p n + 1 ≤ n)
    (happrox : Tendsto (fun n : ℕ => (p n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let R (n : ℕ) : ℝ := (extremalNumber n C4 : ℝ) /
    ((1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)))
  have hterm : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [nat_rpow_three_halves]
    exact ne_of_gt (mul_pos (by norm_num) (mul_pos hnpos (Real.sqrt_pos.2 hnpos)))
  apply (Asymptotics.isEquivalent_iff_tendsto_one hterm).2
  have hlo : Tendsto (fun n : ℕ => ((p n : ℝ) / Real.sqrt (n : ℝ)) ^ 3) atTop (𝓝 1) := by
    simpa using happrox.pow 3
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := hs.inv_tendsto_atTop
    change Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) at h
    simpa only [one_div] using h
  have hup : Tendsto (fun n : ℕ => 1 + 1 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    simpa using hi.const_add 1
  have hleft : ∀ᶠ n : ℕ in atTop, ((p n : ℝ) / Real.sqrt (n : ℝ)) ^ 3 ≤ R n := by
    filter_upwards [hprimepow, hsize, eventually_ge_atTop (1 : ℕ)] with n hp hpn hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
    have hsq := Real.sq_sqrt hnpos.le
    have hmono := extremal_mono hpn
    have hnat := (extremal_lower_of_prime_power hp).trans (Nat.mul_le_mul_left 2 hmono)
    have hlower : (p n : ℝ) ^ 3 ≤ 2 * (extremalNumber n C4 : ℝ) := by
      have hr : (p n : ℝ) * ((p n : ℝ) ^ 2 + (p n : ℝ) + 1) ≤
          2 * (extremalNumber n C4 : ℝ) := by exact_mod_cast hnat
      have hp_nonneg : (0 : ℝ) ≤ p n := Nat.cast_nonneg _
      nlinarith
    have hden : 0 < (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
    have hid : (n : ℝ) * Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) ^ 3 := by
      calc
        (n : ℝ) * Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ) ^ 2) * Real.sqrt (n : ℝ) :=
          congrArg (fun x : ℝ => x * Real.sqrt (n : ℝ)) hsq.symm
        _ = _ := by ring
    dsimp [R]
    rw [div_pow, div_le_div_iff₀ (pow_pos hspos 3) hden, hid]
    have hm := mul_le_mul_of_nonneg_right hlower (le_of_lt (pow_pos hspos 3))
    nlinarith
  have hright : ∀ᶠ n : ℕ in atTop, R n ≤ 1 + 1 / Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
    have hden : 0 < (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
    have hb := extremal_upper n
    dsimp [R]
    rw [div_le_iff₀ hden]
    have heq : (1 + 1 / Real.sqrt (n : ℝ)) *
        ((1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ))) =
          (n : ℝ) / 2 * (Real.sqrt (n : ℝ) + 1) := by
      field_simp
    rw [heq]
    exact hb
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup hleft hright
  change Tendsto (fun n : ℕ => (extremalNumber n C4 : ℝ) /
    ((1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 1)
  simpa only [R, nat_rpow_three_halves] using hlim

/-- The prime-field specialization of the approximation reduction. -/
theorem c4_equivalent_of_approximating_primes (p : ℕ → ℕ)
    (hprime : ∀ᶠ n in atTop, (p n).Prime)
    (hsize : ∀ᶠ n in atTop, p n ^ 2 + p n + 1 ≤ n)
    (happrox : Tendsto (fun n : ℕ => (p n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply c4_equivalent_of_approximating_prime_powers p ?_ hsize happrox
  filter_upwards [hprime] with n hp
  exact hp.isPrimePow

/-- The original existential conclusion, conditional only on the displayed
    prime-approximation hypotheses. -/
theorem c4_power_valid_of_approximating_primes (p : ℕ → ℕ)
    (hprime : ∀ᶠ n in atTop, (p n).Prime)
    (hsize : ∀ᶠ n in atTop, p n ^ 2 + p n + 1 ≤ n)
    (happrox : Tendsto (fun n : ℕ => (p n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1)) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n C4 : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  exact ⟨3 / 2, 1 / 2, by norm_num, by norm_num,
    c4_equivalent_of_approximating_primes p hprime hsize happrox⟩


/-- The natural square root, even after subtracting two, is asymptotic to √n. -/
theorem truncated_sqrt_ratio :
    Tendsto (fun n : ℕ => ((n.sqrt - 2 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := hs.inv_tendsto_atTop
    change Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) at h
    simpa only [one_div] using h
  have hlow : Tendsto (fun n : ℕ => 1 - 3 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    have h := hi.const_mul 3
    have h' := h.const_sub 1
    convert h' using 1 <;> simp [div_eq_mul_inv]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
    have hs2 : 2 ≤ n.sqrt := (Nat.le_sqrt'.2 (by omega))
    have hk : ((n.sqrt - 2 : ℕ) : ℝ) = (n.sqrt : ℝ) - 2 := by
      rw [Nat.cast_sub hs2]
      norm_num
    have hslt := Real.real_sqrt_lt_nat_sqrt_succ (a := n)
    have hl : Real.sqrt (n : ℝ) - 3 ≤ ((n.sqrt - 2 : ℕ) : ℝ) := by linarith
    have heq : 1 - 3 / Real.sqrt (n : ℝ) =
        (Real.sqrt (n : ℝ) - 3) / Real.sqrt (n : ℝ) := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hl hspos.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
    apply (div_le_one hspos).2
    have hk : ((n.sqrt - 2 : ℕ) : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast Nat.sub_le n.sqrt 2
    exact hk.trans Real.nat_sqrt_le_real_sqrt

/-- A one-sided relative gap condition for prime powers suffices for the full
    C4 equivalent.  It asks for a prime power q(k) ≤ k with q(k)/k → 1. -/
theorem c4_equivalent_of_prime_power_gap_sequence (q : ℕ → ℕ)
    (hqpow : ∀ᶠ k in atTop, IsPrimePow (q k))
    (hqle : ∀ᶠ k in atTop, q k ≤ k)
    (hqclose : Tendsto (fun k : ℕ => (q k : ℝ) / (k : ℝ)) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let k (n : ℕ) := n.sqrt - 2
  let p (n : ℕ) := q (k n)
  have hsNat : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.sqrt_le_sqrt h)
    intro t
    exact ⟨t ^ 2, by simp⟩
  have hk : Tendsto k atTop atTop := (tendsto_sub_atTop_nat 2).comp hsNat
  have hpow : ∀ᶠ n in atTop, IsPrimePow (p n) := by
    exact hk.eventually hqpow
  have hsize : ∀ᶠ n in atTop, p n ^ 2 + p n + 1 ≤ n := by
    filter_upwards [hk.eventually hqle, hsNat.eventually_ge_atTop 2] with n hle hs2
    change q (n.sqrt - 2) ≤ n.sqrt - 2 at hle
    have hplus : p n + 1 ≤ n.sqrt := by dsimp [p, k]; omega
    have hplus_sq := Nat.mul_self_le_mul_self hplus
    have hsq := Nat.sqrt_le n
    nlinarith
  have hratio : Tendsto (fun n : ℕ => (p n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    have hq : Tendsto (fun n : ℕ => (q (k n) : ℝ) / (k n : ℝ)) atTop (𝓝 1) :=
      hqclose.comp hk
    have hprod := hq.mul truncated_sqrt_ratio
    have heq : (fun n : ℕ => ((q (k n) : ℝ) / (k n : ℝ)) *
        (((n.sqrt - 2 : ℕ) : ℝ) / Real.sqrt (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => (p n : ℝ) / Real.sqrt (n : ℝ)) := by
      filter_upwards [hk.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)] with n hkpos hn
      have hk0 : (k n : ℝ) ≠ 0 := by exact_mod_cast (show k n ≠ 0 by omega)
      have hs0 : Real.sqrt (n : ℝ) ≠ 0 := by
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        exact ne_of_gt (Real.sqrt_pos.2 hnpos)
      dsimp [k, p] at *
      field_simp
    have hprod' : Tendsto (fun n : ℕ => ((q (k n) : ℝ) / (k n : ℝ)) *
        (((n.sqrt - 2 : ℕ) : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 1) := by simpa using hprod
    exact Tendsto.congr' heq hprod'
  exact c4_equivalent_of_approximating_prime_powers p hpow hsize hratio

/-- The prime case of the preceding prime-power sequence criterion. -/
theorem c4_equivalent_of_prime_gap_sequence (q : ℕ → ℕ)
    (hqprime : ∀ᶠ k in atTop, (q k).Prime)
    (hqle : ∀ᶠ k in atTop, q k ≤ k)
    (hqclose : Tendsto (fun k : ℕ => (q k : ℝ) / (k : ℝ)) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply c4_equivalent_of_prime_power_gap_sequence q ?_ hqle hqclose
  filter_upwards [hqprime] with k hp
  exact hp.isPrimePow

/-- One-sided relative prime gaps: for every ε>0, eventually each x has
    a prime p ≤ x with x-p ≤ εx.  This is a consequence of the prime number
    theorem, but is NOT proved or postulated in this file. -/
def RelativePrimeGap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x : ℝ) - p ≤ ε * x

/-- The analogous, a priori weaker condition allows arbitrary prime powers.
    Like the prime-gap condition, it is not proved or postulated here. -/
def RelativePrimePowerGap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ x ∧ (x : ℝ) - q ≤ ε * x

/-- Relative gaps for primes also give relative gaps for prime powers. -/
theorem relative_prime_power_gaps_of_relative_prime_gaps (hgap : RelativePrimeGap) :
    RelativePrimePowerGap := by
  intro ε hε
  filter_upwards [hgap ε hε] with x hx
  obtain ⟨p, hp, hpx, hdist⟩ := hx
  exact ⟨p, hp.isPrimePow, hpx, hdist⟩

/-- A pure number-theory hypothesis sufficient for the exact C4 equivalent.
    `Nat.findGreatest` turns the short-interval hypothesis into a coherent
    sequence of prime powers. -/
theorem c4_equivalent_of_relative_prime_power_gaps (hgap : RelativePrimePowerGap) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  let q (k : ℕ) := Nat.findGreatest IsPrimePow k
  have hqpow : ∀ᶠ k in atTop, IsPrimePow (q k) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact Nat.findGreatest_spec hk Nat.prime_two.isPrimePow
  have hqle : ∀ᶠ k in atTop, q k ≤ k := by
    filter_upwards with k
    exact Nat.findGreatest_le k
  have hqclose : Tendsto (fun k : ℕ => (q k : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      let ε : ℝ := (1 - a) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      filter_upwards [hgap ε hε, eventually_ge_atTop (1 : ℕ)] with k hkg hk
      obtain ⟨r, hr, hrle, hrdiff⟩ := hkg
      have hrq : r ≤ q k := Nat.le_findGreatest hrle hr
      have hrqR : (r : ℝ) ≤ q k := by exact_mod_cast hrq
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      have hgap' : (k : ℝ) - (q k : ℝ) ≤ ε * (k : ℝ) := by linarith
      apply (lt_div_iff₀ hkpos).2
      dsimp [ε] at hgap'
      nlinarith
    · intro a ha
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      have hle : (q k : ℝ) ≤ k := by exact_mod_cast Nat.findGreatest_le k
      have hr : (q k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).2 hle
      linarith
  exact c4_equivalent_of_prime_power_gap_sequence q hqpow hqle hqclose

/-- Relative gaps for primes are one sufficient way to establish the full
    equivalent; no necessity claim is made. -/
theorem c4_equivalent_of_relative_prime_gaps (hgap : RelativePrimeGap) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent_of_relative_prime_power_gaps
    (relative_prime_power_gaps_of_relative_prime_gaps hgap)

/-- Conditional `Fin 4` power-law witness from relative prime-power gaps. -/
theorem c4_power_valid_of_relative_prime_power_gaps (hgap : RelativePrimePowerGap) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n C4 : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num,
    c4_equivalent_of_relative_prime_power_gaps hgap⟩

/-- Conditional `Fin 4` witness matching the specification's existential
    conclusion.  The short-prime-gap assumption is an explicit hypothesis. -/
theorem c4_power_valid_of_relative_prime_gaps (hgap : RelativePrimeGap) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n C4 : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num,
    c4_equivalent_of_relative_prime_gaps hgap⟩


/-- Number of points in a projective plane of order p. -/
def planeSize (p : ℕ) : ℕ := p ^ 2 + p + 1

lemma planeSize_sqrt_lower (p : ℕ) : (p : ℝ) ≤ Real.sqrt (planeSize p : ℝ) := by
  apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
  simp only [planeSize, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg _]

lemma planeSize_sqrt_upper (p : ℕ) : Real.sqrt (planeSize p : ℝ) ≤ (p : ℝ) + 1 := by
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · simp only [planeSize, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg _]

/-- The ratio at any prime-power projective-plane size is within O(1/p) of 1. -/
theorem prime_power_plane_ratio_bounds {p : ℕ} (hp : IsPrimePow p) :
    1 - 1 / ((p : ℝ) + 1) ≤
      (extremalNumber (planeSize p) C4 : ℝ) /
        ((1 / 2 : ℝ) * ((planeSize p : ℝ) * Real.sqrt (planeSize p : ℝ))) ∧
    (extremalNumber (planeSize p) C4 : ℝ) /
        ((1 / 2 : ℝ) * ((planeSize p : ℝ) * Real.sqrt (planeSize p : ℝ))) ≤
      1 + 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp_nonneg : (0 : ℝ) ≤ p := hp_pos.le
  have hNpos : (0 : ℝ) < planeSize p := by
    have : 0 < planeSize p := by simp [planeSize]
    exact_mod_cast this
  have hSpos : 0 < Real.sqrt (planeSize p : ℝ) := Real.sqrt_pos.2 hNpos
  have hden : 0 < (1 / 2 : ℝ) * ((planeSize p : ℝ) * Real.sqrt (planeSize p : ℝ)) := by
    positivity
  have hl : (p : ℝ) * (planeSize p : ℝ) ≤ 2 * (extremalNumber (planeSize p) C4 : ℝ) := by
    exact_mod_cast extremal_lower_of_prime_power hp
  have hu := extremal_upper (planeSize p)
  have hlo : (p : ℝ) / ((p : ℝ) + 1) ≤ (p : ℝ) / Real.sqrt (planeSize p : ℝ) :=
    div_le_div_of_nonneg_left hp_nonneg hSpos (planeSize_sqrt_upper p)
  have hright : (p : ℝ) / Real.sqrt (planeSize p : ℝ) ≤
      (extremalNumber (planeSize p) C4 : ℝ) /
        ((1 / 2 : ℝ) * ((planeSize p : ℝ) * Real.sqrt (planeSize p : ℝ))) := by
    rw [div_le_div_iff₀ hSpos hden]
    have hm := mul_le_mul_of_nonneg_right hl hSpos.le
    nlinarith
  have hleft : (extremalNumber (planeSize p) C4 : ℝ) /
        ((1 / 2 : ℝ) * ((planeSize p : ℝ) * Real.sqrt (planeSize p : ℝ))) ≤
      (Real.sqrt (planeSize p : ℝ) + 1) / Real.sqrt (planeSize p : ℝ) := by
    rw [div_le_div_iff₀ hden hSpos]
    have hm := mul_le_mul_of_nonneg_right hu hSpos.le
    nlinarith
  have hinv : 1 / Real.sqrt (planeSize p : ℝ) ≤ 1 / (p : ℝ) :=
    one_div_le_one_div_of_le hp_pos (planeSize_sqrt_lower p)
  have hloeq : 1 - 1 / ((p : ℝ) + 1) = (p : ℝ) / ((p : ℝ) + 1) := by
    field_simp
    ring
  have hupeq : (Real.sqrt (planeSize p : ℝ) + 1) / Real.sqrt (planeSize p : ℝ) =
      1 + 1 / Real.sqrt (planeSize p : ℝ) := by field_simp
  constructor
  · rw [hloeq]
    exact hlo.trans hright
  · calc
      _ ≤ (Real.sqrt (planeSize p : ℝ) + 1) / Real.sqrt (planeSize p : ℝ) := hleft
      _ = 1 + 1 / Real.sqrt (planeSize p : ℝ) := hupeq
      _ ≤ 1 + 1 / (p : ℝ) := by linarith

/-- The p²+p+1 vertex subsequence has the sharp asymptotic for every prime
    power sequence tending to infinity, without any gap hypothesis. -/
theorem c4_equivalent_along_prime_powers (p : ℕ → ℕ)
    (hppow : ∀ᶠ i in atTop, IsPrimePow (p i)) (hptop : Tendsto p atTop atTop) :
    Asymptotics.IsEquivalent atTop
      (fun i : ℕ => (extremalNumber (planeSize (p i)) C4 : ℝ))
      (fun i : ℕ => (1 / 2 : ℝ) * (planeSize (p i) : ℝ) ^ (3 / 2 : ℝ)) := by
  have hterm : ∀ᶠ i : ℕ in atTop,
      (1 / 2 : ℝ) * (planeSize (p i) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards with i
    have hnpos : (0 : ℝ) < planeSize (p i) := by
      have hh : 0 < planeSize (p i) := by simp [planeSize]
      exact_mod_cast hh
    rw [nat_rpow_three_halves]
    positivity
  apply (Asymptotics.isEquivalent_iff_tendsto_one hterm).2
  have hpR : Tendsto (fun i : ℕ => (p i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hptop
  have hpRplus : Tendsto (fun i : ℕ => (p i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hpR
  have hi : Tendsto (fun i : ℕ => 1 / (p i : ℝ)) atTop (𝓝 0) := by
    have h := hpR.inv_tendsto_atTop
    change Tendsto (fun i : ℕ => (p i : ℝ)⁻¹) atTop (𝓝 0) at h
    simpa only [one_div] using h
  have hi1 : Tendsto (fun i : ℕ => 1 / ((p i : ℝ) + 1)) atTop (𝓝 0) := by
    have h := hpRplus.inv_tendsto_atTop
    change Tendsto (fun i : ℕ => ((p i : ℝ) + 1)⁻¹) atTop (𝓝 0) at h
    simpa only [one_div] using h
  have hlo : Tendsto (fun i : ℕ => 1 - 1 / ((p i : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using hi1.const_sub 1
  have hup : Tendsto (fun i : ℕ => 1 + 1 / (p i : ℝ)) atTop (𝓝 1) := by
    simpa using hi.const_add 1
  change Tendsto (fun i : ℕ => (extremalNumber (planeSize (p i)) C4 : ℝ) /
    ((1 / 2 : ℝ) * (planeSize (p i) : ℝ) ^ (3 / 2 : ℝ))) atTop (𝓝 1)
  simp only [nat_rpow_three_halves]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · filter_upwards [hppow] with i hp
    exact (prime_power_plane_ratio_bounds hp).1
  · filter_upwards [hppow] with i hp
    exact (prime_power_plane_ratio_bounds hp).2

/-- The prime case of the prime-power subsequence theorem. -/
theorem c4_equivalent_along_primes (p : ℕ → ℕ)
    (hpprime : ∀ᶠ i in atTop, (p i).Prime) (hptop : Tendsto p atTop atTop) :
    Asymptotics.IsEquivalent atTop
      (fun i : ℕ => (extremalNumber (planeSize (p i)) C4 : ℝ))
      (fun i : ℕ => (1 / 2 : ℝ) * (planeSize (p i) : ℝ) ^ (3 / 2 : ℝ)) := by
  apply c4_equivalent_along_prime_powers p ?_ hptop
  filter_upwards [hpprime] with i hp
  exact hp.isPrimePow

/-- A concrete subsequence given by powers of two. -/
theorem c4_equivalent_dyadic_plane_subsequence :
    Asymptotics.IsEquivalent atTop
      (fun i : ℕ => (extremalNumber (planeSize (2 ^ (i + 1))) C4 : ℝ))
      (fun i : ℕ => (1 / 2 : ℝ) * (planeSize (2 ^ (i + 1)) : ℝ) ^ (3 / 2 : ℝ)) := by
  apply c4_equivalent_along_prime_powers
  · filter_upwards with i
    exact Nat.prime_two.isPrimePow.pow (by omega)
  · exact (tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

/-- A concrete subsequence given by the increasing list of primes. -/
theorem c4_equivalent_nth_prime_subsequence :
    Asymptotics.IsEquivalent atTop
      (fun i : ℕ => (extremalNumber (planeSize (Nat.nth Nat.Prime i)) C4 : ℝ))
      (fun i : ℕ => (1 / 2 : ℝ) * (planeSize (Nat.nth Nat.Prime i) : ℝ) ^ (3 / 2 : ℝ)) := by
  apply c4_equivalent_along_primes
  · exact Filter.Eventually.of_forall Nat.prime_nth_prime
  · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop


/-- Strict growth of the Chebyshev θ function witnesses a prime in the
    corresponding real interval. -/
theorem exists_prime_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ y) (h : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  classical
  by_contra hnone
  have heq : (Nat.floor y).primesLE = (Nat.floor x).primesLE := by
    ext p
    simp only [Nat.mem_primesLE, Nat.le_floor_iff hx, Nat.le_floor_iff hy]
    constructor
    · rintro ⟨hpy, hp⟩
      have hpx : (p : ℝ) ≤ x := by
        by_contra! hxp
        exact hnone ⟨p, hp, hxp, hpy⟩
      exact ⟨hpx, hp⟩
    · rintro ⟨hpx, hp⟩
      exact ⟨hpx.trans hxy, hp⟩
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, heq] at h
  exact (lt_irrefl _) h

/-- The standard Chebyshev form of the prime number theorem implies the
    relative prime-gap hypothesis used in the C4 proof.  The asymptotic of θ
    is a hypothesis here, not a theorem asserted by this development. -/
theorem relative_prime_gaps_of_theta_asymptotic
    (htheta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    RelativePrimeGap := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδε : δ ≤ ε := by
    have := min_le_left (ε / 2) (1 / 2)
    dsimp [δ]
    linarith
  let η : ℝ := δ / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hscale : 0 < 1 - δ := by linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => (1 - δ) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hscale hn
  have hthetaN : Tendsto (fun n : ℕ => Chebyshev.theta (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    htheta.comp hn
  have hthetaY : Tendsto (fun n : ℕ => Chebyshev.theta ((1 - δ) * (n : ℝ)) /
      ((1 - δ) * (n : ℝ))) atTop (𝓝 1) := htheta.comp hy
  have hbelow : ∀ᶠ n : ℕ in atTop, 1 - η < Chebyshev.theta (n : ℝ) / (n : ℝ) :=
    hthetaN.eventually_const_lt (by linarith)
  have habove : ∀ᶠ n : ℕ in atTop, Chebyshev.theta ((1 - δ) * (n : ℝ)) /
      ((1 - δ) * (n : ℝ)) < 1 + η := hthetaY.eventually_lt_const (by linarith)
  filter_upwards [hbelow, habove, eventually_ge_atTop (1 : ℕ)] with n hnlo hnhi hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hypos : 0 < (1 - δ) * (n : ℝ) := mul_pos hscale hnpos
  have hlo : (1 - η) * (n : ℝ) < Chebyshev.theta (n : ℝ) :=
    (lt_div_iff₀ hnpos).mp hnlo
  have hhi : Chebyshev.theta ((1 - δ) * (n : ℝ)) < (1 + η) * ((1 - δ) * (n : ℝ)) :=
    (div_lt_iff₀ hypos).mp hnhi
  have hsep : (1 + η) * ((1 - δ) * (n : ℝ)) < (1 - η) * (n : ℝ) := by
    dsimp [η]
    have hh : 0 < (n : ℝ) * (δ / 2 + δ ^ 2 / 4) := mul_pos hnpos (by positivity)
    nlinarith
  have ht : Chebyshev.theta ((1 - δ) * (n : ℝ)) < Chebyshev.theta (n : ℝ) :=
    hhi.trans (hsep.trans hlo)
  have hyN : (1 - δ) * (n : ℝ) ≤ (n : ℝ) := by nlinarith
  obtain ⟨p, hp, hplow, hphigh⟩ := exists_prime_of_theta_lt hypos.le hnpos.le hyN ht
  have hp_le : p ≤ n := by exact_mod_cast hphigh
  have hδN := mul_le_mul_of_nonneg_right hδε hnpos.le
  refine ⟨p, hp, hp_le, ?_⟩
  nlinarith

/-- The C4 power law conditional on the standard θ(x) ~ x form of PNT. -/
theorem c4_equivalent_of_theta_asymptotic
    (htheta : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent_of_relative_prime_gaps (relative_prime_gaps_of_theta_asymptotic htheta)


/-- Little-o gaps between consecutive primes imply the preceding-prime
    interval property.  The denominator is the prime value p_k, not its index. -/
theorem relative_prime_gaps_of_nth_prime_gap_littleO
    (hgap : Asymptotics.IsLittleO atTop
      (fun k : ℕ => (primeGap k : ℝ))
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ))) : RelativePrimeGap := by
  intro ε hε
  let idx (n : ℕ) := n.primeCounting - 1
  have hi : Tendsto idx atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp Nat.tendsto_primeCounting
  have hsmall := hi.eventually (hgap.bound hε)
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with n hsmalln hn
  have hcpos : 0 < n.primeCounting := Nat.pos_of_ne_zero (by
    intro heq
    have hnle := Nat.primeCounting_eq_zero_iff.mp heq
    omega)
  have hidx : idx n + 1 = n.primeCounting := by dsimp [idx]; omega
  have hilt : idx n < n.primeCounting := by omega
  have hp_le : Nat.nth Nat.Prime (idx n) ≤ n := by
    have hnth : Nat.nth Nat.Prime (idx n) < n + 1 := by
      apply Nat.nth_lt_of_lt_count
      exact hilt
    omega
  have hpnext_gt : n < Nat.nth Nat.Prime (idx n + 1) := by
    have hnth := Nat.le_nth_count Nat.infinite_setOfPred_prime (n + 1)
    change n + 1 ≤ Nat.nth Nat.Prime n.primeCounting at hnth
    rw [hidx]
    omega
  have hprime : (Nat.nth Nat.Prime (idx n)).Prime := Nat.prime_nth_prime _
  have hprime_le_next : Nat.nth Nat.Prime (idx n) ≤ Nat.nth Nat.Prime (idx n + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have hgapcast : (primeGap (idx n) : ℝ) =
      (Nat.nth Nat.Prime (idx n + 1) : ℝ) - (Nat.nth Nat.Prime (idx n) : ℝ) := by
    simpa only [primeGap] using (Nat.cast_sub hprime_le_next :
      ((Nat.nth Nat.Prime (idx n + 1) - Nat.nth Nat.Prime (idx n) : ℕ) : ℝ) = _)
  have hbound : (primeGap (idx n) : ℝ) ≤ ε * (Nat.nth Nat.Prime (idx n) : ℝ) := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (primeGap (idx n) : ℝ) from Nat.cast_nonneg _),
      abs_of_nonneg (show (0 : ℝ) ≤ (Nat.nth Nat.Prime (idx n) : ℝ) from Nat.cast_nonneg _)]
      using hsmalln
  have hp_leR : (Nat.nth Nat.Prime (idx n) : ℝ) ≤ n := by exact_mod_cast hp_le
  have hnext_leR : (n : ℝ) ≤ Nat.nth Nat.Prime (idx n + 1) := by
    exact_mod_cast (Nat.le_of_lt hpnext_gt)
  refine ⟨Nat.nth Nat.Prime (idx n), hprime, hp_le, ?_⟩
  calc
    (n : ℝ) - (Nat.nth Nat.Prime (idx n) : ℝ) ≤ (primeGap (idx n) : ℝ) := by
      rw [hgapcast]
      linarith
    _ ≤ ε * (Nat.nth Nat.Prime (idx n) : ℝ) := hbound
    _ ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hp_leR hε.le

/-- The exact C4 equivalent follows from the standard `primeGap k = o(p_k)`
    statement, where `p_k = Nat.nth Nat.Prime k`. -/
theorem c4_equivalent_of_nth_prime_gap_littleO
    (hgap : Asymptotics.IsLittleO atTop
      (fun k : ℕ => (primeGap k : ℝ))
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ))) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent_of_relative_prime_gaps (relative_prime_gaps_of_nth_prime_gap_littleO hgap)

/-- The specification's existential conclusion under the explicit little-o
    prime-gap hypothesis, with witnesses 3/2 and 1/2. -/
theorem c4_power_valid_of_nth_prime_gap_littleO
    (hgap : Asymptotics.IsLittleO atTop
      (fun k : ℕ => (primeGap k : ℝ))
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ))) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n C4 : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num,
    c4_equivalent_of_nth_prime_gap_littleO hgap⟩

/-- Conversely, preceding-prime relative gaps control consecutive prime gaps.
    Thus `RelativePrimeGap` is exactly the usual `gap(p_k)=o(p_k)` assertion. -/
theorem nth_prime_gap_littleO_of_relative_prime_gaps (hgap : RelativePrimeGap) :
    Asymptotics.IsLittleO atTop (fun k : ℕ => (primeGap k : ℝ))
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  let δ : ℝ := min (c / 4) (1 / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδsmall : δ ≤ 1 / 4 := min_le_right _ _
  have hδc : δ ≤ c / 4 := min_le_left _ _
  let pk (k : ℕ) := Nat.nth Nat.Prime k
  let x (k : ℕ) := pk (k + 1) - 1
  have hpktop : Tendsto pk atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hnexttop : Tendsto (fun k : ℕ => pk (k + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).2 hpktop
  have hxtop : Tendsto x atTop atTop := (tendsto_sub_atTop_nat 1).comp hnexttop
  have hpRtop : Tendsto (fun k : ℕ => (pk k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hpktop
  have hscale : Tendsto (fun k : ℕ => (c / 2) * (pk k : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) hpRtop
  filter_upwards [hxtop.eventually (hgap δ hδ), hscale.eventually_ge_atTop (1 : ℝ)] with k hk hscale_k
  obtain ⟨r, hr, hrle, hrdiff⟩ := hk
  have hpnextpos : 1 ≤ pk (k + 1) := (Nat.prime_nth_prime (k + 1)).one_le
  have hprevlt : pk k < pk (k + 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)
  have hrlt : r < pk (k + 1) := by dsimp [x] at hrle; omega
  have hrlepk : r ≤ pk k := Nat.le_nth_of_lt_nth_succ hrlt hr
  have hrleR : (r : ℝ) ≤ pk k := by exact_mod_cast hrlepk
  have hx_nonneg : (0 : ℝ) ≤ x k := Nat.cast_nonneg _
  have hp_nonneg : (0 : ℝ) ≤ pk k := Nat.cast_nonneg _
  have hdist : (x k : ℝ) - (pk k : ℝ) ≤ δ * (x k : ℝ) := by linarith
  have hx2pk : (x k : ℝ) ≤ 2 * (pk k : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hδsmall hx_nonneg
    nlinarith
  have hδx : δ * (x k : ℝ) ≤ 2 * δ * (pk k : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hx2pk hδ.le
    nlinarith
  have hδp : 2 * δ * (pk k : ℝ) ≤ (c / 2) * (pk k : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hδc hp_nonneg
    nlinarith
  have hxcast : (x k : ℝ) = (pk (k + 1) : ℝ) - 1 := by
    dsimp [x]
    rw [Nat.cast_sub hpnextpos]
    norm_num
  have hgapcast : (primeGap k : ℝ) = (pk (k + 1) : ℝ) - (pk k : ℝ) := by
    simpa only [primeGap, pk] using (Nat.cast_sub hprevlt.le :
      ((pk (k + 1) - pk k : ℕ) : ℝ) = _)
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (show (0 : ℝ) ≤ (primeGap k : ℝ) from Nat.cast_nonneg _),
    abs_of_nonneg (show (0 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) from Nat.cast_nonneg _)]
  change (primeGap k : ℝ) ≤ c * (pk k : ℝ)
  rw [hgapcast]
  nlinarith

/-- Exact equivalence between the two useful formulations of the number-theory
    input.  Neither side is asserted unconditionally in this file. -/
theorem relative_prime_gap_iff_nth_prime_gap_littleO :
    RelativePrimeGap ↔ Asymptotics.IsLittleO atTop
      (fun k : ℕ => (primeGap k : ℝ))
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)) :=
  ⟨nth_prime_gap_littleO_of_relative_prime_gaps, relative_prime_gaps_of_nth_prime_gap_littleO⟩


/-- Two asymptotically equivalent positive multiples of powers along an
    unbounded positive sequence must have identical exponents and coefficients. -/
theorem power_equiv_unique_along_tendsto (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : Asymptotics.IsEquivalent atTop
      (fun i : ℕ => c * (s i) ^ a) (fun i : ℕ => d * (s i) ^ b)) :
    a = b ∧ c = d := by
  have hden : ∀ᶠ i : ℕ in atTop, d * (s i) ^ b ≠ 0 := by
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    exact ne_of_gt (mul_pos hd (Real.rpow_pos_of_pos hi b))
  have hlim0 := (Asymptotics.isEquivalent_iff_tendsto_one hden).1 h
  change Tendsto (fun i : ℕ => (c * (s i) ^ a) / (d * (s i) ^ b)) atTop (𝓝 1) at hlim0
  have heq : (fun i : ℕ => (c * (s i) ^ a) / (d * (s i) ^ b)) =ᶠ[atTop]
      (fun i : ℕ => (c / d) * (s i) ^ (a - b)) := by
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    rw [Real.rpow_sub hi]
    have hdne : d ≠ 0 := ne_of_gt hd
    have hpne : (s i) ^ b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hi b)
    field_simp
  have hlim : Tendsto (fun i : ℕ => (c / d) * (s i) ^ (a - b)) atTop (𝓝 1) :=
    Tendsto.congr' heq hlim0
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hpow : Tendsto (fun i : ℕ => (s i) ^ (a - b)) atTop (𝓝 0) := by
        have he : a - b = -(b - a) := by ring
        rw [he]
        exact (tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp hs
      have hz : Tendsto (fun i : ℕ => (c / d) * (s i) ^ (a - b)) atTop (𝓝 0) := by
        simpa using hpow.const_mul (c / d)
      have hc' := tendsto_nhds_unique hlim hz
      norm_num at hc'
    · exact heq
    · have hpow : Tendsto (fun i : ℕ => (s i) ^ (a - b)) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hgt)).comp hs
      have hinf : Tendsto (fun i : ℕ => (c / d) * (s i) ^ (a - b)) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos hc hd) hpow
      exact False.elim ((not_tendsto_nhds_of_tendsto_atTop hinf 1) hlim)
  refine ⟨hab, ?_⟩
  have hconst : Tendsto (fun i : ℕ => (c / d) * (s i) ^ (a - b)) atTop (𝓝 (c / d)) := by
    simp [hab]
  have hcd : c / d = 1 := tendsto_nhds_unique hconst hlim
  exact (div_eq_one_iff_eq (ne_of_gt hd)).mp hcd

/-- The prime-plane size sequence tends to infinity. -/
theorem prime_plane_sizes_tendsto :
    Tendsto (fun i : ℕ => planeSize (Nat.nth Nat.Prime i)) atTop atTop := by
  have hp : Tendsto (fun i : ℕ => Nat.nth Nat.Prime i) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  apply tendsto_atTop_mono (fun i => ?_) hp
  dsimp [planeSize]
  omega

/-- Unconditionally, any positive power equivalent for ex(n,C4), if it exists,
    has the uniquely forced exponent 3/2 and coefficient 1/2. -/
theorem c4_power_parameters_unique {α c : ℝ} (hc : 0 < c)
    (h : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α)) :
    α = 3 / 2 ∧ c = 1 / 2 := by
  have hsub : Asymptotics.IsEquivalent atTop
      (fun i : ℕ => (extremalNumber (planeSize (Nat.nth Nat.Prime i)) C4 : ℝ))
      (fun i : ℕ => c * (planeSize (Nat.nth Nat.Prime i) : ℝ) ^ α) := by
    simpa only [Function.comp_def] using h.comp_tendsto prime_plane_sizes_tendsto
  have hpower := hsub.symm.trans c4_equivalent_nth_prime_subsequence
  have htop : Tendsto (fun i : ℕ => (planeSize (Nat.nth Nat.Prime i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp prime_plane_sizes_tendsto
  exact power_equiv_unique_along_tendsto _ htop hc (by norm_num) hpower

/-- For C4, the existential power law in the specification is exactly the
    single concrete asymptotic equivalent. -/
theorem c4_power_law_iff_standard_equivalent :
    (∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n C4 : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α)) ↔
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  constructor
  · rintro ⟨α, c, _, hc, h⟩
    obtain ⟨rfl, rfl⟩ := c4_power_parameters_unique hc h
    exact h
  · intro h
    exact ⟨3 / 2, 1 / 2, by norm_num, by norm_num, h⟩


/-- C4 extremal number normalized by its conjectured (indeed classically known)
    sharp leading term, with the usual totalized division at n = 0. -/
noncomputable def normalizedC4 (n : ℕ) : ℝ :=
  (extremalNumber n C4 : ℝ) / ((1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))

lemma normalizedC4_nonneg (n : ℕ) : 0 ≤ normalizedC4 n := by
  rw [normalizedC4, nat_rpow_three_halves]
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma normalizedC4_upper {n : ℕ} (hn : 0 < n) :
    normalizedC4 n ≤ 1 + 1 / Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hden : 0 < (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
  rw [normalizedC4, nat_rpow_three_halves, div_le_iff₀ hden]
  have heq : (1 + 1 / Real.sqrt (n : ℝ)) *
      ((1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ))) =
        (n : ℝ) / 2 * (Real.sqrt (n : ℝ) + 1) := by field_simp
  rw [heq]
  exact extremal_upper n

/-- The upper comparison tends to one. -/
theorem normalizedC4_upper_aux_tendsto :
    Tendsto (fun n : ℕ => 1 + 1 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h := hs.inv_tendsto_atTop
    change Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) at h
    simpa only [one_div] using h
  simpa using hi.const_add 1

/-- The normalized extremal number is bounded above on the tail. -/
theorem normalizedC4_bounded_above : IsBoundedUnder (· ≤ ·) atTop normalizedC4 := by
  apply isBoundedUnder_of_eventually_le (a := 2)
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    normalizedC4_upper_aux_tendsto.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)]
    with n hn hnup
  exact (normalizedC4_upper (by omega)).trans (le_of_lt hnup)

/-- It is also bounded below by zero. -/
theorem normalizedC4_bounded_below : IsBoundedUnder (· ≥ ·) atTop normalizedC4 :=
  isBoundedUnder_of ⟨0, normalizedC4_nonneg⟩

/-- The limsup of 2 ex(n,C4) / n^(3/2) is unconditionally one.
    This is weaker than convergence and therefore does not solve the power-law
    equivalence in the specification. -/
theorem c4_normalized_limsup : limsup normalizedC4 atTop = 1 := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop normalizedC4 :=
    isCoboundedUnder_le_of_le atTop normalizedC4_nonneg
  have hbd : IsBoundedUnder (· ≤ ·) atTop normalizedC4 := normalizedC4_bounded_above
  have hterm : ∀ᶠ i : ℕ in atTop,
      (1 / 2 : ℝ) * (planeSize (Nat.nth Nat.Prime i) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards with i
    have hnpos : (0 : ℝ) < planeSize (Nat.nth Nat.Prime i) := by
      have hh : 0 < planeSize (Nat.nth Nat.Prime i) := by simp [planeSize]
      exact_mod_cast hh
    rw [nat_rpow_three_halves]
    positivity
  have hsub := (Asymptotics.isEquivalent_iff_tendsto_one hterm).1
    c4_equivalent_nth_prime_subsequence
  change Tendsto (fun i : ℕ => normalizedC4 (planeSize (Nat.nth Nat.Prime i))) atTop (𝓝 1) at hsub
  apply le_antisymm
  · apply (limsup_le_iff hco hbd).2
    intro y hy
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      normalizedC4_upper_aux_tendsto.eventually_lt_const hy] with n hn hny
    exact lt_of_le_of_lt (normalizedC4_upper (by omega)) hny
  · apply (le_limsup_iff hco hbd).2
    intro y hy
    have he : ∀ᶠ i : ℕ in atTop, y < normalizedC4 (planeSize (Nat.nth Nat.Prime i)) :=
      hsub.eventually_const_lt hy
    exact prime_plane_sizes_tendsto.frequently he.frequently


/-- The Bertrand-based lower bound in normalized form. -/
theorem normalizedC4_lower {n : ℕ} (hn : 64 ≤ n) : (1 / 64 : ℝ) ≤ normalizedC4 n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hden : 0 < (1 / 2 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) := by positivity
  rw [normalizedC4, nat_rpow_three_halves, le_div_iff₀ hden]
  have h := extremal_lower_all n hn
  nlinarith

/-- The normalized liminf is positive and no larger than the sharp limsup. -/
theorem c4_normalized_liminf_bounds :
    (1 / 64 : ℝ) ≤ liminf normalizedC4 atTop ∧ liminf normalizedC4 atTop ≤ 1 := by
  constructor
  · apply le_liminf_of_le normalizedC4_bounded_above.isCoboundedUnder_ge
    filter_upwards [eventually_ge_atTop (64 : ℕ)] with n hn
    exact normalizedC4_lower hn
  · calc
      liminf normalizedC4 atTop ≤ limsup normalizedC4 atTop :=
        liminf_le_limsup normalizedC4_bounded_above normalizedC4_bounded_below
      _ = 1 := c4_normalized_limsup

/-- The remaining graph-theoretic statement is exactly the lower-liminf bound;
    the opposite inequality follows from the unconditional sharp limsup. -/
theorem c4_equivalent_iff_liminf_lower_bound :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n C4 : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ↔
      1 ≤ liminf normalizedC4 atTop := by
  have hterm : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [nat_rpow_three_halves]
    positivity
  constructor
  · intro h
    have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hterm).1 h
    change Tendsto normalizedC4 atTop (𝓝 1) at hlim
    rw [hlim.liminf_eq]
  · intro h
    apply (Asymptotics.isEquivalent_iff_tendsto_one hterm).2
    change Tendsto normalizedC4 atTop (𝓝 1)
    exact tendsto_of_le_liminf_of_limsup_le h (by rw [c4_normalized_limsup])
      normalizedC4_bounded_above normalizedC4_bounded_below

/-- Thus the original existential conclusion for C4 is equivalent to the
    single remaining lower-liminf inequality. -/
theorem c4_power_law_iff_liminf_lower_bound :
    (∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n C4 : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α)) ↔
      1 ≤ liminf normalizedC4 atTop :=
  c4_power_law_iff_standard_equivalent.trans c4_equivalent_iff_liminf_lower_bound

end C4Investigation
