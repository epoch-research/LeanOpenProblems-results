import Submission.EG184.CyclePack184

/-! # Nested threshold cores in an active dyadic piece

All thresholds are compared by multiplication in `ℕ`: a degree `r` survives at
scale `X` when `s ≤ X * r`. Thus no rounding loss is needed, either in the
core or in the estimates on its exterior.
-/

namespace EG184Work

open SimpleGraph Filter
open scoped Classical

universe u

section Cores

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Number of neighbors of `v` in `S`, also defined for `v` outside `S`. -/
noncomputable def coreDegreeInto (S : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v ∩ S).card

theorem coreDegreeInto_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    coreDegreeInto G S v ≤ coreDegreeInto G T v :=
  Finset.card_le_card (Finset.inter_subset_inter_left h)

theorem coreDegreeInto_eq_induce_degree (S : Finset V) (v : (S : Set V)) :
    coreDegreeInto G S v = (G.induce (S : Set V)).degree v := by
  simpa only [coreDegreeInto, Finset.card_map, Finset.toFinset_coe, card_neighborFinset_eq_degree,
    ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    using (congrArg Finset.card (map_neighborFinset_induce (G := G) v)).symm

/-- The largest induced vertex set with the internal degree condition at `s/X`.
It is the union of all sets satisfying that condition, including the empty set. -/
noncomputable def thresholdCore (s X : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ S : Finset V, v ∈ S ∧ ∀ w ∈ S, s ≤ X * coreDegreeInto G S w

theorem subset_thresholdCore {s X : ℕ} {S : Finset V}
    (h : ∀ w ∈ S, s ≤ X * coreDegreeInto G S w) : S ⊆ thresholdCore G s X := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hv, h⟩

theorem thresholdCore_internal {s X : ℕ} {v : V} (hv : v ∈ thresholdCore G s X) :
    s ≤ X * coreDegreeInto G (thresholdCore G s X) v := by
  obtain ⟨S, hvS, hS⟩ := (Finset.mem_filter.mp hv).2
  exact (hS v hvS).trans (Nat.mul_le_mul_left X
    (coreDegreeInto_mono G (subset_thresholdCore G hS) v))

theorem thresholdCore_mono (s : ℕ) {X Y : ℕ} (h : X ≤ Y) :
    thresholdCore G s X ⊆ thresholdCore G s Y :=
  subset_thresholdCore G fun _ hv ↦
    (thresholdCore_internal G hv).trans (Nat.mul_le_mul_right _ h)

/-- Otherwise we could insert `v` without violating any internal degree condition. -/
theorem thresholdCore_outside {s X : ℕ} {v : V} (hv : v ∉ thresholdCore G s X) :
    X * coreDegreeInto G (thresholdCore G s X) v < s := by
  by_contra! h
  let H := thresholdCore G s X
  have hsup : H ⊆ insert v H := Finset.subset_insert _ _
  have hgood (w) (hw : w ∈ insert v H) : s ≤ X * coreDegreeInto G (insert v H) w := by
    apply le_trans _ (Nat.mul_le_mul_left X (coreDegreeInto_mono G hsup w))
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact h
    · exact thresholdCore_internal G hw
  exact hv (subset_thresholdCore G hgood (Finset.mem_insert_self _ _))

/-- Count on the ambient edge type, to allow single-vertex deletions without relabeling. -/
private noncomputable def coreEdges (S : Finset V) : ℕ := (G.edgeFinset ∩ S.sym2).card

private theorem coreEdges_eq_induced (S : Finset V) :
    coreEdges G S = (G.induce (S : Set V)).edgeFinset.card := by
  rw [coreEdges, ← filter_edgeFinset_toFinset_subset (G := G),
    card_filter_edgeFinset_toFinset_subset]

/-- Only edges to neighbors in the current set can be charged to `v`. -/
private theorem coreEdges_erase_le {S : Finset V} {v : V} (hv : v ∈ S) :
    coreEdges G S ≤ coreDegreeInto G S v + coreEdges G (S.erase v) := by
  have hsplit := Finset.sym2_insert v (S.erase v)
  rw [Finset.insert_erase hv] at hsplit
  have hsub : G.edgeFinset ∩ S.image (fun w ↦ s(v, w)) ⊆
      (G.neighborFinset v ∩ S).image (fun w ↦ s(v, w)) := by
    intro e he
    obtain ⟨heG, heS⟩ := Finset.mem_inter.mp he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp heS
    exact Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v w).mpr ((G.mem_edgeSet).mp (mem_edgeFinset.mp heG)), hw⟩, rfl⟩
  unfold coreEdges coreDegreeInto
  rw [hsplit, Finset.inter_union_distrib_left]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_le_card hsub).trans Finset.card_image_le) _)

/-- Peeling estimate on *every* subset disjoint from the maximal core, even the empty set. -/
theorem thresholdCore_induced_le {s X : ℕ} (S : Finset V)
    (hS : Disjoint S (thresholdCore G s X)) :
    X * (G.induce (S : Set V)).edgeFinset.card ≤ s * S.card := by
  rw [← coreEdges_eq_induced]
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [coreEdges]
    have hbad : ¬ ∀ v ∈ S, s ≤ X * coreDegreeInto G S v := by
      intro h
      obtain ⟨w, hw⟩ := hne
      exact Finset.disjoint_left.mp hS hw (subset_thresholdCore G h hw)
    push Not at hbad
    obtain ⟨v, hv, hdeg⟩ := hbad
    have hrem := ih (S.erase v) (Finset.erase_ssubset hv) (hS.mono_left (Finset.erase_subset v S))
    calc
      X * coreEdges G S ≤ X * (coreDegreeInto G S v + coreEdges G (S.erase v)) :=
        Nat.mul_le_mul_left _ (coreEdges_erase_le G hv)
      _ ≤ s + s * (S.erase v).card := by rw [Nat.mul_add]; exact Nat.add_le_add hdeg.le hrem
      _ = s * S.card := by rw [← Finset.card_erase_add_one hv, Nat.mul_succ, Nat.add_comm]

/-- Initial size needed for the telescoping ratio argument. The strict inequality
uses simplicity: a member of a nonempty core has degree strictly below its order. -/
theorem thresholdCore_large {s X : ℕ} (hX : 0 < X)
    (hdense : s * Fintype.card V < X * G.edgeFinset.card) :
    s < X * (thresholdCore G s X).card := by
  have hne : (thresholdCore G s X).Nonempty := by
    by_contra! he
    have hD : Disjoint (Finset.univ : Finset V) (thresholdCore G s X) := by simp [he]
    have h := thresholdCore_induced_le G _ hD
    rw [← coreEdges_eq_induced] at h
    exact hdense.not_ge (by simpa [coreEdges] using h)
  obtain ⟨v, hv⟩ := hne
  have hlt : coreDegreeInto G (thresholdCore G s X) v < (thresholdCore G s X).card := by
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
    exact ⟨v, hv, fun h ↦ G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1⟩
  exact (thresholdCore_internal G hv).trans_lt ((Nat.mul_lt_mul_left hX).mpr hlt)

end Cores

/-- The tower is indexed by ordinary natural exponents, including `coreScale B 0 = B`. -/
def coreScale (B i : ℕ) : ℕ := B ^ (12 ^ i)

@[simp] theorem coreScale_zero (B : ℕ) : coreScale B 0 = B := by simp [coreScale]

theorem coreScale_succ (B i : ℕ) : coreScale B (i + 1) = coreScale B i ^ 12 := by
  rw [coreScale, pow_succ, pow_mul]; rfl

theorem coreScale_mono {B : ℕ} (hB : 0 < B) : Monotone (coreScale B) :=
  fun _ _ h ↦ Nat.pow_le_pow_right hB (Nat.pow_le_pow_right (by decide : 0 < 12) h)

private theorem core_gap_index {B K s k : ℕ} (h : ℕ → ℕ)
    (hstart : s < B * h 0) (hfit : B ≤ K ^ k) (hend : h k ≤ s) :
    ∃ i < k, h (i + 1) ≤ K * h i := by
  by_contra! hbad
  have grow (i : ℕ) (hi : i ≤ k) : K ^ i * h 0 ≤ h i := by
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Nat.mul_assoc]
      exact (Nat.mul_le_mul_left K (ih (by omega))).trans (hbad n (by omega)).le
  exact hstart.not_ge ((Nat.mul_le_mul_right _ hfit).trans ((grow k le_rfl).trans hend))

/-- The conclusions on both sides of the gap. `induced_scale` retains the sharper
scale-dependent estimate; `induced_quarter` is the estimate on the dyadic denominator. -/
structure NestedCoreGap {V : Type u} [Fintype V] (G : SimpleGraph V)
    (d K X : ℕ) (H H₂ : Finset V) : Prop where
  nested : H ⊆ H₂
  card_pos : 0 < H.card
  card_ratio : H₂.card ≤ K * H.card
  internal_degree : ∀ v : (H : Set V), Fintype.card V ≤ X * (G.induce (H : Set V)).degree v
  outside_degree : ∀ v ∉ H₂, X ^ 12 * (G.neighborFinset v ∩ H).card < Fintype.card V
  induced_scale : X * (G.induce (Hᶜ : Finset V)).edgeFinset.card ≤ Fintype.card V * Hᶜ.card
  induced_quarter : 4 * (G.induce (Hᶜ : Finset V)).edgeFinset.card ≤ d * Hᶜ.card

/-- Summing the outside-degree certificate bounds the crossing edges from `H₂ᶜ`
into `H`. These disjoint shores count each such undirected edge exactly once. -/
theorem NestedCoreGap.crossing_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    {d K X : ℕ} {H H₂ : Finset V} (h : NestedCoreGap G d K X H H₂) :
    X ^ 12 * (G.interedges H₂ᶜ H).card ≤ Fintype.card V ^ 2 := by
  have hfilter (v : V) : H.filter (G.Adj v) = G.neighborFinset v ∩ H := by
    ext w; simp [and_comm]
  have hcount : (G.interedges H₂ᶜ H).card ≤ ∑ v ∈ H₂ᶜ, (G.neighborFinset v ∩ H).card := by
    rw [SimpleGraph.interedges, Rel.interedges_eq_biUnion]
    apply Finset.card_biUnion_le.trans
    simp only [Finset.card_map, hfilter, le_refl]
  calc
    _ ≤ X ^ 12 * ∑ v ∈ H₂ᶜ, (G.neighborFinset v ∩ H).card := Nat.mul_le_mul_left _ hcount
    _ ≤ ∑ _v ∈ H₂ᶜ, Fintype.card V := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v hv ↦ (h.outside_degree v (Finset.mem_compl.mp hv)).le
    _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_right (Fintype.card V) H₂ᶜ.card_le_univ

private theorem core_start_density {d s m B : ℕ} (hB : 0 < B) (hs : 4 * s ≤ d * B)
    (hm : d * s < 2 * m) : s * s < B * m := by
  nlinarith only [Nat.mul_le_mul_right s hs, Nat.mul_lt_mul_of_pos_right hm hB, Nat.zero_le (s * s)]

private theorem core_quarter_bound {d s X e l : ℕ} (hX : 0 < X) (h1 : 4 * s ≤ d * X)
    (h2 : X * e ≤ s * l) : 4 * e ≤ d * l := by
  apply Nat.le_of_mul_le_mul_left (c := X) _ hX
  nlinarith only [Nat.mul_le_mul_right l h1, h2]

/-- Parameterized graph lemma. No control on the terminal scale is needed for the
cardinality argument, just `B ≤ K^k`. Both returned sets are *canonical cores of `G`*. -/
theorem exists_nested_core_gap_of_tower {V : Type u} [Fintype V] (G : SimpleGraph V)
    {B K k d : ℕ} (hB : 0 < B) (hs : 4 * Fintype.card V ≤ d * B)
    (hm : d * Fintype.card V < 2 * G.edgeFinset.card) (hfit : B ≤ K ^ k) :
    ∃ i < k,
      let X := coreScale B i
      NestedCoreGap G d K X (thresholdCore G (Fintype.card V) X)
        (thresholdCore G (Fintype.card V) (X ^ 12)) := by
  let s := Fintype.card V
  let C := fun i ↦ thresholdCore G s (coreScale B i)
  have h0 : s < B * (C 0).card := by
    simpa only [C, coreScale_zero] using thresholdCore_large G hB (core_start_density hB hs hm)
  obtain ⟨i, hi, hg⟩ := core_gap_index (fun i ↦ (C i).card) h0 hfit ((C k).card_le_univ)
  let X := coreScale B i
  have hBX : B ≤ X := by simpa only [coreScale_zero] using coreScale_mono hB (Nat.zero_le i)
  have hX : 0 < X := hB.trans_le hBX
  have hnest := thresholdCore_mono G s (Nat.le_self_pow (by decide : 12 ≠ 0) X)
  have hpos : 0 < (C i).card :=
    (Nat.pos_of_mul_pos_left ((Nat.zero_le s).trans_lt h0)).trans_le
      (Finset.card_le_card (thresholdCore_mono G s (coreScale_mono hB (Nat.zero_le i))))
  have hfine := thresholdCore_induced_le G ((C i)ᶜ) disjoint_compl_left
  refine ⟨i, hi, hnest, hpos, ?_, ?_, ?_, hfine,
    core_quarter_bound hX (hs.trans (Nat.mul_le_mul_left d hBX)) hfine⟩
  · simpa only [C, coreScale_succ] using hg
  · intro v
    rw [← coreDegreeInto_eq_induce_degree]
    exact thresholdCore_internal G v.property
  · intro v hv
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (coreDegreeInto_mono G hnest v))
      (thresholdCore_outside G hv)

/-- Base scale for pieces of order at most `16 * 2^j * (j+1)^4`. -/
def dyadicCoreBase (j : ℕ) : ℕ := 64 * (j + 1) ^ 4

private theorem core_linear_lt_pow (q : ℕ) (hq : 40 ≤ q) :
    256000 * (20 * q + 26) < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih => rw [pow_succ]; omega

/-- Discrete scale budget. With `q = ⌊log₃₂ j⌋`, use `k = q+2`.
`(12^6)^k` dominates the quartic base, whereas `12^k ≤ 16^k` leaves an
exponential factor `2^q` to absorb the logarithm and the factor `1000`.
The logarithm in the budget is a **ceiling**, so it bounds exponentiation from above. -/
theorem core_tower_budget_of_le {j : ℕ} (hj : 32 ^ 40 ≤ j) :
    let k := Nat.log 32 j + 2
    dyadicCoreBase j ≤ (12 ^ 6) ^ k ∧
      1000 * Nat.clog 2 (dyadicCoreBase j) * 12 ^ k ≤ j - 1 := by
  let q := Nat.log 32 j
  have hq : 40 ≤ q := Nat.le_log_of_pow_le (by decide) hj
  have hjpos : 0 < j := (by decide : 0 < (32 : ℕ) ^ 40).trans_le hj
  have hlo : 32 ^ q ≤ j := Nat.pow_log_le_self _ hjpos.ne'
  have hhi : j + 1 ≤ 32 ^ (q + 1) := Nat.lt_pow_succ_log_self (by decide) j
  have hbase : dyadicCoreBase j ≤ 2 ^ (20 * q + 26) := calc
    64 * (j + 1) ^ 4 ≤ 64 * (32 ^ (q + 1)) ^ 4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi 4)
    _ = 2 ^ (20 * q + 26) := by
      rw [show (64 : ℕ) = 2^6 by decide, show (32 : ℕ) = 2^5 by decide,
        ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
  refine ⟨hbase.trans ?_, ?_⟩
  · calc
      2 ^ (20 * q + 26) ≤ 2 ^ (20 * (q + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 20) ^ (q + 2) := pow_mul _ _ _
      _ ≤ (12 ^ 6) ^ (q + 2) := Nat.pow_le_pow_left (by decide) _
  · have hbudget : 1000 * (20 * q + 26) * 12 ^ (q + 2) < 32 ^ q := calc
      _ ≤ 1000 * (20 * q + 26) * 16 ^ (q + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = (256000 * (20 * q + 26)) * 16 ^ q := by rw [pow_add]; ring
      _ < 2 ^ q * 16 ^ q := Nat.mul_lt_mul_of_pos_right (core_linear_lt_pow q hq) (by positivity)
      _ = 32 ^ q := (mul_pow (2 : ℕ) 16 q).symm
    have hc := Nat.mul_le_mul_right (12 ^ (q + 2))
      (Nat.mul_le_mul_left 1000 (Nat.clog_le_of_le_pow hbase))
    exact Nat.le_sub_one_of_lt ((hc.trans_lt hbudget).trans_le hlo)

theorem eventually_core_tower_budget : ∀ᶠ j : ℕ in atTop, ∃ k : ℕ,
    dyadicCoreBase j ≤ (12 ^ 6) ^ k ∧
    1000 * Nat.clog 2 (dyadicCoreBase j) * 12 ^ k ≤ j - 1 :=
  (eventually_ge_atTop (32 ^ 40 : ℕ)).mono fun j hj ↦ ⟨Nat.log 32 j + 2, core_tower_budget_of_le hj⟩

set_option exponentiation.threshold 1000 in
/-- The last scale itself (not just its predecessor) fits the power cap. -/
theorem coreScale_pow_le_of_budget {j B k : ℕ}
    (hk : 1000 * Nat.clog 2 B * 12 ^ k ≤ j - 1) :
    coreScale B k ^ 1000 ≤ 2 ^ (j - 1) := calc
  (B ^ (12 ^ k)) ^ 1000 ≤ ((2 ^ Nat.clog 2 B) ^ (12 ^ k)) ^ 1000 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) _) _
  _ = 2 ^ (1000 * Nat.clog 2 B * 12 ^ k) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by decide) hk

private theorem core_order_of_active {V : Type u} [Fintype V] (G : SimpleGraph V) {d : ℕ}
    (hm : d * Fintype.card V < 2 * G.edgeFinset.card) : d < Fintype.card V := by
  have h : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : V, Fintype.card V := Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
    _ = _ := by simp
  exact Nat.lt_of_mul_lt_mul_right (hm.trans_le h)

/-- The stage specification, quantified over *all* finite graphs of the indicated order
and density. The usual lower bound `2^j < s` need not be assumed: it follows from activity. -/
def DyadicCoreStage (K cutoff j : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    Fintype.card V ≤ 16 * 2 ^ j * (j + 1) ^ 4 →
    2 ^ j * Fintype.card V < 2 * G.edgeFinset.card →
    ∃ (X : ℕ) (H H₂ : Finset V),
      0 < X ∧ cutoff ≤ X ∧ j ≤ X ∧ X ^ 1000 ≤ Fintype.card V ∧
      4 * Fintype.card V ≤ 2 ^ j * X ∧ NestedCoreGap G (2 ^ j) K X H H₂

set_option exponentiation.threshold 1000 in
/-- Pointwise form, with an explicit sufficient stage and an absolute size ratio. -/
theorem dyadic_nested_core_gap_of_le {cutoff j : ℕ} (hj : 32 ^ 40 ≤ j) (hc : cutoff ≤ j) :
    DyadicCoreStage.{u} (12 ^ 6) cutoff j := by
  intro V _ G hs hm
  let k := Nat.log 32 j + 2
  obtain ⟨hfit, hbudget⟩ := core_tower_budget_of_le hj
  let B := dyadicCoreBase j
  have hB : 0 < B := by dsimp [B, dyadicCoreBase]; positivity
  have hstart : 4 * Fintype.card V ≤ 2 ^ j * B := calc
    _ ≤ 4 * (16 * 2 ^ j * (j + 1) ^ 4) := Nat.mul_le_mul_left _ hs
    _ = _ := by dsimp [B, dyadicCoreBase]; ring
  obtain ⟨i, hi, hgap⟩ := exists_nested_core_gap_of_tower G hB hstart hm hfit
  let X := coreScale B i
  have hBX : B ≤ X := by simpa only [coreScale_zero] using coreScale_mono hB (Nat.zero_le i)
  have hjX : j ≤ X := calc
    j ≤ j + 1 := Nat.le_succ _
    _ ≤ (j + 1) ^ 4 := Nat.le_self_pow (by decide) _
    _ ≤ B := Nat.le_mul_of_pos_left _ (by decide : 0 < 64)
    _ ≤ X := hBX
  have hcap : X ^ 1000 ≤ Fintype.card V := calc
    X ^ 1000 ≤ coreScale B k ^ 1000 := Nat.pow_le_pow_left (coreScale_mono hB hi.le) _
    _ ≤ 2 ^ (j - 1) := coreScale_pow_le_of_budget hbudget
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    _ ≤ _ := (core_order_of_active G hm).le
  exact ⟨X, _, _, hB.trans_le hBX, hc.trans hjX, hjX, hcap,
    hstart.trans (Nat.mul_le_mul_left _ hBX), hgap⟩

/-- Large dyadic stages admit a nested pair with the explicit absolute ratio `12^6`. -/
theorem eventually_dyadic_nested_core_gap (cutoff : ℕ) :
    ∀ᶠ j : ℕ in atTop, DyadicCoreStage.{u} (12 ^ 6) cutoff j := by
  filter_upwards [eventually_ge_atTop (32 ^ 40 : ℕ), eventually_ge_atTop cutoff] with j hj hc
  exact dyadic_nested_core_gap_of_le hj hc

/-- The same `K` works for every fixed cutoff, uniformly in the graph and in all
sufficiently large dyadic stages. -/
theorem uniform_dyadic_nested_core_gap :
    ∃ K : ℕ, ∀ cutoff : ℕ, ∀ᶠ j : ℕ in atTop, DyadicCoreStage.{u} K cutoff j :=
  ⟨12 ^ 6, eventually_dyadic_nested_core_gap⟩


end EG184Work
