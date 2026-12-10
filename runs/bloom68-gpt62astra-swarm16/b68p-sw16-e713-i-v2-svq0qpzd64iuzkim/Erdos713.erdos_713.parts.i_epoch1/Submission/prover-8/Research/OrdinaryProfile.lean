import Submission.Research.FamilyProfile

/-!
# The ordinary extremal profile for a pair of forbidden graphs

`exPair n` counts **unordered edges** on `Fin n`. The forbidden graphs are
Mathlib's usual `cycleGraph 4` and the original anti-Fano graph `Fano.H`.
Both are forbidden as ordinary (not necessarily induced) subgraphs. On treating
adjacency as an incidence relation, the edge count doubles, and an oriented
anti-Fano assignment may still exist: its images must then collide across roles.
-/

namespace Erdos713.OrdinaryProfile

open SimpleGraph FanoChart Trim
open scoped Classical

variable {V : Type*}

/-- The forbidden family in ordinary, unrestricted simple-graph hosts. -/
def PairFree (G : SimpleGraph V) : Prop := (cycleGraph 4).Free G ∧ Fano.H.Free G

/-- The ordinary rectangle obstruction agrees with the incidence one: the four
cross-inequalities needed for an injective cycle come from looplessness. -/
theorem c4Free_iff_noC4 (G : SimpleGraph V) : (cycleGraph 4).Free G ↔ NoC4 G.Adj := by
  constructor
  · intro h p r l k hpl hpk hrl hrk
    by_contra! hfail
    obtain ⟨hpr, hlk⟩ := hfail
    let f : Fin 4 → V := ![p, l, r, k]
    apply h
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact hpl | exact hpk | exact hrl | exact hrk
        | exact hpl.symm | exact hpk.symm | exact hrl.symm | exact hrk.symm
        | exfalso; revert hij; decide
    · change Function.Injective ![p, l, r, k]
      simp only [Matrix.vecCons, Fin.cons_injective_iff]
      simp [hpl.ne, hpk.ne, hrl.ne', hrk.ne, hpr, hlk, Function.Injective, eq_iff_true_of_subsingleton]
  · rintro h ⟨f⟩
    have adj {i j : Fin 4} (e : (cycleGraph 4).Adj i j) : G.Adj (f i) (f j) := f.toHom.map_rel' e
    exact (h (adj (i := 0) (j := 1) (by decide)) (adj (i := 0) (j := 3) (by decide))
      (adj (i := 2) (j := 1) (by decide)) (adj (i := 2) (j := 3) (by decide))).elim
      (f.injective.ne (by decide)) (f.injective.ne (by decide))

/-- These are the very same role labels and positive edges as in the original graph. -/
theorem sides_eq_endpoints : Fano.sides = AntiWitness.endpoints := by
  funext j; fin_cases j <;> rfl

/-- Two disjoint role embeddings carrying the required incidences give an ordinary copy.
There is no requirement on the pattern's nonedges or on any same-side host edges. -/
def copy_of_disjoint_roles {G : SimpleGraph V} (p : Fin 7 ↪ V) (l : Fin 8 ↪ V)
    (he : ∀ i j, AntiWitness.Edge i j → G.Adj (p i) (l j)) (hd : ∀ i j, p i ≠ l j) :
    Fano.H.Copy G where
  toHom := ⟨Sum.elim p l, by
    have edge {i j} (e : i ∈ Fano.sides j) : G.Adj (p i) (l j) :=
      he i j (by rwa [AntiWitness.Edge, ← sides_eq_endpoints])
    rintro (i | j) (i' | j') e
    · exact False.elim e
    · exact edge e
    · exact (edge e).symm
    · exact False.elim e⟩
  injective' := p.injective.sumElim l.injective hd

/-- Even in a nonsymmetric subrelation of adjacency, a positive assignment folds
if the ordinary host forbids `H`. -/
theorem positive_roles_collide {G : SimpleGraph V} (hG : Fano.H.Free G)
    {J : V → V → Prop} (hJ : J ≤ G.Adj) (p : Fin 7 ↪ V) (l : Fin 8 ↪ V)
    (he : ∀ i j, AntiWitness.Edge i j → J (p i) (l j)) : ∃ i j, p i = l j := by
  by_contra! hd
  exact hG ⟨copy_of_disjoint_roles p l (fun i j e ↦ hJ _ _ (he i j e)) hd⟩

theorem occurrence_collides {G : SimpleGraph V} (hG : Fano.H.Free G)
    {J : V → V → Prop} (hJ : J ≤ G.Adj) (F : AntiWitness.Occurrence J) :
    ∃ i j, F.pts i = F.lines j :=
  positive_roles_collide hG hJ F.pts F.lines (fun _ _ ↦ F.incident)

/-- Incidences of ordinary adjacency count every unordered edge twice. -/
theorem incidences_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    incidences G.Adj = 2 * G.edgeFinset.card := by
  have eq (p : V) : neighbors G.Adj p = G.neighborFinset p := by ext; simp
  simpa only [incidences, Trim.degree, eq, card_neighborFinset_eq_degree] using
    G.sum_degrees_eq_twice_card_edges

/-- The three incidence interfaces for an admissible ordinary graph on any finite
vertex set. The subrelation is arbitrary; it need not be symmetric. -/
theorem PairFree.incidence_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : PairFree G) :
    NoC4 G.Adj ∧
    (∀ ⦃J : V → V → Prop⦄, J ≤ G.Adj → ∀ F : AntiWitness.Occurrence J, ∃ i j, F.pts i = F.lines j) ∧
    incidences G.Adj = 2 * G.edgeFinset.card :=
  ⟨(c4Free_iff_noC4 G).mp h.1, fun _ hJ F ↦ occurrence_collides h.2 hJ F, incidences_adj G⟩

/-- The maximum of the ordinary edge count, simultaneously forbidding both targets. -/
noncomputable def exPair (n : ℕ) : ℕ :=
  (Finset.univ.filter (PairFree (V := Fin n))).sup fun G ↦ G.edgeFinset.card

private theorem pairFree_bot : PairFree (⊥ : SimpleGraph V) := by
  constructor
  · rintro ⟨f⟩
    exact f.toHom.map_rel' (by decide : (cycleGraph 4).Adj 0 1)
  · rintro ⟨f⟩
    exact f.toHom.map_rel' (show Fano.H.Adj (.inl 0) (.inr 0) from (by decide : 0 ∈ Fano.sides 0))

theorem exPair_attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), PairFree G ∧ G.edgeFinset.card = exPair n := by
  let S := Finset.univ.filter (PairFree (V := Fin n))
  have hs : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairFree_bot⟩⟩
  obtain ⟨G, hG, hmax⟩ := S.exists_mem_eq_sup hs (fun G ↦ G.edgeFinset.card)
  exact ⟨G, (Finset.mem_filter.mp hG).2, hmax.symm⟩

theorem card_edges_le_exPair {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : PairFree G) : G.edgeFinset.card ≤ exPair n := by
  unfold exPair
  convert! Finset.le_sup (f := fun A : SimpleGraph (Fin n) ↦ A.edgeFinset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)

/-- One may exhibit a candidate graph on any finite vertex type of the right size. -/
theorem card_edges_le_exPair_of_card [Fintype V] {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = n) (hG : PairFree G) : G.edgeFinset.card ≤ exPair n := by
  let e := Fintype.equivFinOfCardEq hV
  let iso := SimpleGraph.Iso.map e G
  rw [iso.card_edgeFinset_eq]
  apply card_edges_le_exPair
  exact ⟨(free_congr_right iso).mp hG.1, (free_congr_right iso).mp hG.2⟩

/-- Extremal adjacency viewed on two copies of the same labels. Collision of exact
occurrences is inherited by every subrelation, including an asymmetric degree trimming. -/
theorem exPair_system_attained (n : ℕ) : ∃ I : Fin n → Fin n → Prop, NoC4 I ∧
    (∀ ⦃J : Fin n → Fin n → Prop⦄, J ≤ I → ∀ F : AntiWitness.Occurrence J,
      ∃ i j, F.pts i = F.lines j) ∧ incidences I = 2 * exPair n := by
  obtain ⟨G, hG, he⟩ := exPair_attained n
  obtain ⟨hI, hfold, hcount⟩ := hG.incidence_spec
  exact ⟨G.Adj, hI, hfold, by rw [hcount, he]⟩

/-- Deleting the loops from affine polarity preserves the unique-common-line bound. -/
theorem polarity_c4Free (K : Type*) [Field K] : (cycleGraph 4).Free (Fano.polarity K) :=
  (c4Free_iff_noC4 _).2 ((FamilyProfile.affine_noC4 K).mono fun _ _ h ↦ h.2)

theorem polarity_pairFree (K : Type*) [Field K] [CharP K 2] : PairFree (Fano.polarity K) :=
  ⟨polarity_c4Free K, Fano.H_free⟩

/-- A finite characteristic-two field supplies an admissible ordinary graph on `q²`
vertices of minimum degree at least `q-1`. -/
theorem exPair_field_lower (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    Fintype.card K ^ 2 * (Fintype.card K - 1) ≤ 2 * exPair (Fintype.card K ^ 2) := by
  have hd := Finset.sum_le_sum (s := Finset.univ) (fun (p : K × K) _ ↦ Fano.degree_ge p)
  rw [sum_degrees_eq_twice_card_edges] at hd
  have he := card_edges_le_exPair_of_card (n := Fintype.card K ^ 2) (by simp [sq]) (polarity_pairFree K)
  simpa [sq] using hd.trans (Nat.mul_le_mul_left 2 he)

theorem exPair_dyadic_lower (k : ℕ) :
    (2 ^ k) ^ 2 * (2 ^ k - 1) ≤ 2 * exPair ((2 ^ k) ^ 2) := by
  by_cases hk : k = 0
  · simp [hk]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := Fintype.ofFinite (GaloisField 2 k)
  simpa [← Nat.card_eq_fintype_card, GaloisField.card 2 k hk] using exPair_field_lower (GaloisField 2 k)

/-- The universal square-order upper bound, with ordinary edges counted twice. -/
theorem exPair_square_upper (q : ℕ) : 2 * exPair (q ^ 2) ≤ q ^ 3 + q ^ 2 := by
  obtain ⟨I, hI, _, he⟩ := exPair_system_attained (q ^ 2)
  rw [← he]
  exact FamilyProfile.incidences_le_cube_add_sq hI (Fintype.card_fin _) (Fintype.card_fin _)

/-- To obtain a gap at square size `q²`, it suffices to bound a capped relation
in which every exact anti-Fano occurrence folds. Neither symmetry after trimming
nor an a priori degree bound on the extremal graph is required. -/
theorem exPair_square_lt_of_capped {q : ℕ} (hq : 2 ^ 200 ≤ q)
    (hcap : ∀ J : Fin (q ^ 2) → Fin (q ^ 2) → Prop, NoC4 J →
      (∀ p, Trim.degree J p ≤ q) → (∀ l, Trim.degree (transpose J) l ≤ q) →
      (∀ F : AntiWitness.Occurrence J, ∃ i j, F.pts i = F.lines j) →
      (incidences J : ℝ) < (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3) :
    2 * (exPair (q ^ 2) : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3 := by
  obtain ⟨I, hI, hfold, he⟩ := exPair_system_attained (q ^ 2)
  have he' : (incidences I : ℝ) = 2 * (exPair (q ^ 2) : ℝ) := by exact_mod_cast he
  rw [← he']
  by_contra! hd
  obtain ⟨_, _, J, hJI, hJ, hp, hl, hret, _⟩ :=
    trim (E := (q : ℝ) ^ 3 - incidences I) hI (Fintype.card_fin _) (Fintype.card_fin _)
      (by rw [sub_sub_cancel])
  exact (hcap J hJ hp hl (hfold hJI)).not_ge <|
    RigidityNums.trimmed_density (by exact_mod_cast hq) hd (by simpa only [sub_sub_cancel] using hret)

section Asymptotics

open Filter Asymptotics
open scoped Topology

/-- Normalize twice the number of unordered edges by the square-order scale. -/
noncomputable def squareProfile (q : ℕ) : ℝ := 2 * (exPair (q ^ 2) : ℝ) / (q : ℝ) ^ 3

theorem squareProfile_le {q : ℕ} (hq : 0 < q) : squareProfile q ≤ 1 + 1 / (q : ℝ) := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    squareProfile q ≤ ((q : ℝ) ^ 3 + (q : ℝ) ^ 2) / (q : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (by exact_mod_cast exPair_square_upper q) (by positivity)
    _ = _ := by field_simp

private theorem squareProfile_ge_of_lower {q : ℕ} (hq : 0 < q)
    (h : q ^ 2 * (q - 1) ≤ 2 * exPair (q ^ 2)) : 1 - 1 / (q : ℝ) ≤ squareProfile q := by
  have hpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : (q : ℝ) ^ 2 * ((q : ℝ) - 1) ≤ 2 * (exPair (q ^ 2) : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt hq), Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
  calc
    1 - 1 / (q : ℝ) = (q : ℝ) ^ 2 * ((q : ℝ) - 1) / (q : ℝ) ^ 3 := by field_simp
    _ ≤ squareProfile q := div_le_div_of_nonneg_right hr (by positivity)

/-- Deleting loops costs at most one neighbor per vertex, hence at most `1/q`
after normalization. The two-sided squeeze gives limit one. -/
theorem tendsto_squareProfile_dyadic :
    Tendsto (fun k : ℕ ↦ squareProfile (2 ^ k)) atTop (𝓝 1) := by
  have hd : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hl : Tendsto (fun k : ℕ ↦ 1 - 1 / (2 : ℝ) ^ k) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hd.const_div_atTop 1)
  have hu : Tendsto (fun k : ℕ ↦ 1 + 1 / (2 : ℝ) ^ k) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hd.const_div_atTop 1)
  apply hl.squeeze' hu
  · exact .of_forall fun k ↦ by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (squareProfile_ge_of_lower (q := 2 ^ k) (by positivity) (exPair_dyadic_lower k))
  · exact .of_forall fun k ↦ by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (squareProfile_le (q := 2 ^ k) (by positivity))

/-- Restrict a candidate power law for ordinary edges to squares and normalize. -/
theorem squareProfile_equiv_of_power {a c : ℝ}
    (h : (fun n : ℕ ↦ (exPair n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a)) :
    squareProfile ~[atTop] (fun q : ℕ ↦ (2 * c) * (q : ℝ) ^ (2 * a - 3)) := by
  have hs := h.comp_tendsto (tendsto_pow_atTop (α := ℕ) (by decide : 2 ≠ 0))
  have h₂ := (IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul hs
  have hd := h₂.div (IsEquivalent.refl (u := fun q : ℕ ↦ (q : ℝ) ^ 3))
  apply hd.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
  change 2 * (c * ((q ^ 2 : ℕ) : ℝ) ^ a) / (q : ℝ) ^ 3 = _
  rw [Nat.cast_pow, Real.rpow_sub (by exact_mod_cast hq), Real.rpow_mul (Nat.cast_nonneg q)]
  simp only [Real.rpow_ofNat]
  ring

/-- Any positive power law for *unordered* edges would have coefficient `1/2`,
not `1`, and exponent `3/2`. -/
theorem power_parameters {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ ↦ (exPair n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a)) :
    a = 3 / 2 ∧ c = 1 / 2 := by
  have hd : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hdr : Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd
  have hlim : Tendsto (fun k : ℕ ↦ (2 * c) * ((2 ^ k : ℕ) : ℝ) ^ (2 * a - 3)) atTop (𝓝 1) :=
    ((squareProfile_equiv_of_power h).comp_tendsto hd).tendsto_nhds tendsto_squareProfile_dyadic
  have hexp : 2 * a - 3 = 0 := by
    rcases lt_trichotomy (2 * a - 3) 0 with hn | hz | hp
    · have hzero := ((tendsto_rpow_neg_atTop (neg_pos.mpr hn)).comp hdr).const_mul (2 * c)
      simp only [Function.comp_apply, neg_neg, mul_zero] at hzero
      exact False.elim (one_ne_zero (tendsto_nhds_unique hlim hzero))
    · exact hz
    · exact False.elim (not_tendsto_nhds_of_tendsto_atTop
        (Tendsto.const_mul_atTop (show 0 < 2 * c by positivity) ((tendsto_rpow_atTop hp).comp hdr)) 1 hlim)
  have hc' : Tendsto (fun _ : ℕ ↦ 2 * c) atTop (𝓝 1) := by
    simpa only [hexp, Real.rpow_zero, mul_one] using hlim
  have hcoeff : 2 * c = 1 := tendsto_nhds_unique tendsto_const_nhds hc'
  exact ⟨by linarith only [hexp], by linarith only [hcoeff]⟩

theorem tendsto_squareProfile_of_power {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ ↦ (exPair n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a)) :
    Tendsto squareProfile atTop (𝓝 1) := by
  obtain ⟨ha, hc'⟩ := power_parameters hc h
  apply (squareProfile_equiv_of_power h).symm.tendsto_nhds
  have hz : 2 * a - 3 = 0 := by linarith only [ha]
  have hc₂ : 2 * c = 1 := by linarith only [hc']
  simpa only [hz, hc₂, Real.rpow_zero, mul_one] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))

/-- A uniform deficit along any diverging subsequence suffices. -/
theorem not_exists_power_of_subsequence {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    {b : ℝ} (hb : b < 1) (hgap : ∀ᶠ k in atTop, squareProfile (Q k) ≤ b) :
    ¬ ∃ a c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (exPair n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a) := by
  rintro ⟨a, c, hc, h⟩
  exact hb.not_ge (le_of_tendsto ((tendsto_squareProfile_of_power hc h).comp hQ) hgap)

/-- Conditional on the offscale gap, the ordinary two-graph family has no
positive pure power asymptotic. This says nothing about a single forbidden graph. -/
theorem not_exists_power_of_lacunary_upper (gap : ∀ k : ℕ, let q := 3 * 2 ^ (k + 200)
    2 * (exPair (q ^ 2) : ℝ) < (1 - 1 / (2 : ℝ) ^ 200) * (q : ℝ) ^ 3) :
    ¬ ∃ a c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (exPair n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a) := by
  let Q (k : ℕ) := 3 * 2 ^ (k + 200)
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℕ) ^ (k + 200)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2)).comp (tendsto_add_atTop_nat 200)
  have hQ : Tendsto Q atTop atTop := tendsto_atTop_mono (fun k ↦ by dsimp [Q]; omega) hpow
  apply not_exists_power_of_subsequence hQ (b := 1 - 1 / (2 : ℝ) ^ 200) (by norm_num)
  refine .of_forall fun k ↦ (div_le_iff₀ ?_).mpr (gap k).le
  dsimp [Q]
  positivity

/-- Direct cap-to-obstruction interface at the specified offscale orders. -/
theorem not_exists_power_of_lacunary_capped_bound (gap : ∀ k : ℕ, let q := 3 * 2 ^ (k + 200)
    ∀ J : Fin (q ^ 2) → Fin (q ^ 2) → Prop, NoC4 J →
      (∀ p, Trim.degree J p ≤ q) → (∀ l, Trim.degree (transpose J) l ≤ q) →
      (∀ F : AntiWitness.Occurrence J, ∃ i j, F.pts i = F.lines j) →
      (incidences J : ℝ) < (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3) :
    ¬ ∃ a c : ℝ, 0 < c ∧ (fun n : ℕ ↦ (exPair n : ℝ)) ~[atTop] (fun n ↦ c * (n : ℝ) ^ a) :=
  not_exists_power_of_lacunary_upper fun k ↦
    exPair_square_lt_of_capped (RigidityNums.family_parameters (k := k) (K := 200) rfl).1 (gap k)

end Asymptotics

end Erdos713.OrdinaryProfile
