import Submission.Core

/-!
# Weighted Pósa reduction to a one-sided dense-cover bound

A vertex of current degree `d` has credit `∑ j = 1, …, d, j^(-p)`. Deleting
an edge at that vertex releases at least its current weight `d^(-p)`.
Thus a cycle of weight at least one pays for itself without retiring any
vertices. When there is no such cycle, the rotation certificate gives either
a leaf or a set of vertices to retire whose incident edges cost only a
constant times the size of the set.

`global_of_dense_cover` uses `p = 1.0001` and the one-sided exponent `0.999`.
The exponent comparison and the summability requirement are kept separate in
`global_of_dense_cover_of_exponents`.
-/

namespace EG184.Reduction

noncomputable section

/- The account attached to a vertex and the total potential -/

private def weight (p : ℝ) (d : ℕ) : ℝ := (d : ℝ) ^ (-p)

private lemma weight_nonneg (p : ℝ) (d : ℕ) : 0 ≤ weight p d :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private def credit (p : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, weight p (i + 1)

private lemma credit_nonneg (p : ℝ) (d : ℕ) : 0 ≤ credit p d :=
  Finset.sum_nonneg fun _ _ ↦ weight_nonneg _ _

private lemma credit_mono (p : ℝ) : Monotone (credit p) :=
  fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    (fun _ _ _ ↦ weight_nonneg _ _)

private lemma credit_drop {d k : ℕ} (p : ℝ) (h : k < d) :
    weight p d ≤ credit p d - credit p k := by
  cases d with
  | zero => omega
  | succ d =>
    have hm := credit_mono p (Nat.le_of_lt_succ h)
    have hs : credit p (d + 1) = credit p d + weight p (d + 1) := Finset.sum_range_succ ..
    linarith

private def potential (p : ℝ) (A : Finset ℕ) (E : Edges) : ℝ :=
  ∑ v ∈ A, credit p (degree E v)

private lemma degree_mono {E F : Edges} (h : F ⊆ E) (v : ℕ) : degree F v ≤ degree E v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private lemma potential_mono (p : ℝ) {A B : Finset ℕ} {E F : Edges}
    (hB : B ⊆ A) (hF : F ⊆ E) : potential p B F ≤ potential p A E :=
  (Finset.sum_le_sum (s := B) (fun v _ ↦ credit_mono p (degree_mono hF v))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ ↦ credit_nonneg _ _))

/-- A strict degree drop anywhere in `U` releases at least the corresponding
old weight; degrees outside `U` need only be nonincreasing. -/
private lemma weight_le_potential_drop (p : ℝ) {A U : Finset ℕ} {E F : Edges}
    (hU : U ⊆ A) (hF : F ⊆ E) (hd : ∀ v ∈ U, degree F v < degree E v) :
    ∑ v ∈ U, weight p (degree E v) ≤ potential p A E - potential p A F := by
  calc
    _ ≤ ∑ v ∈ U, (credit p (degree E v) - credit p (degree F v)) :=
      Finset.sum_le_sum (fun v hv ↦ credit_drop p (hd v hv))
    _ ≤ ∑ v ∈ A, (credit p (degree E v) - credit p (degree F v)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hU (fun v _ _ ↦
        sub_nonneg.mpr (credit_mono p (degree_mono hF v)))
    _ = _ := Finset.sum_sub_distrib _ _

/-- One uniform, integral upper bound for the convergent series at each vertex. -/
private lemma exists_potential_bound {p : ℝ} (hp : 1 < p) :
    ∃ B : ℕ, ∀ (A : Finset ℕ) (E : Edges), potential p A E ≤ (B : ℝ) * A.card := by
  have hs : Summable (weight p) := Real.summable_nat_rpow.mpr (neg_lt_neg hp)
  have hs' := (summable_nat_add_iff (f := weight p) 1).mpr hs
  obtain ⟨B, hB⟩ := exists_nat_ge (∑' i : ℕ, weight p (i + 1))
  refine ⟨B, fun A E ↦ ?_⟩
  have h (d : ℕ) : credit p d ≤ (B : ℝ) :=
    (hs'.sum_le_tsum (Finset.range d) (fun _ _ ↦ weight_nonneg _ _)).trans hB
  calc
    _ ≤ ∑ _v ∈ A, (B : ℝ) := Finset.sum_le_sum fun _ _ ↦ h _
    _ = _ := by simp [mul_comm]

/- The light-weight, high-degree part of a small neighborhood -/

/-- At most half of `R` can have weight at least `2 / |R|`. -/
private lemma high_part {R : Finset ℕ} {w : ℕ → ℝ} (hR : R.Nonempty)
    (hw : ∀ v, 0 ≤ w v) (htotal : ∑ v ∈ R, w v < 1) :
    ∃ S ⊆ R, R.card ≤ 2 * S.card ∧ ∀ v ∈ S, w v < 2 / (R.card : ℝ) := by
  classical
  let S := R.filter fun v ↦ w v < 2 / (R.card : ℝ)
  have hSR : S ⊆ R := Finset.filter_subset _ _
  refine ⟨S, hSR, ?_, fun _ hv ↦ (Finset.mem_filter.mp hv).2⟩
  have hsum : ∑ _v ∈ R \ S, 2 / (R.card : ℝ) ≤ ∑ v ∈ R, w v := by
    refine (Finset.sum_le_sum (g := w) (fun v hv ↦ ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun v _ _ ↦ hw v))
    exact le_of_not_gt fun h ↦ (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩)
  have hpos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hR)
  have hlt : ((R \ S).card : ℝ) * 2 < R.card := by
    simpa only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_lt_one hpos]
      using hsum.trans_lt htotal
  have hnat : (R \ S).card * 2 < R.card := by exact_mod_cast hlt
  have := Finset.card_sdiff_add_card_eq_card hSR
  omega

/-- This inversion is used only on cycle vertices, which have positive degree. -/
private lemma degree_of_light {p : ℝ} (hp : 0 < p) {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hw : weight p d < 2 / (m : ℝ)) : ((m : ℝ) / 2) ^ p⁻¹ ≤ (d : ℝ) := by
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) hp).2
  rw [weight, Real.rpow_neg (by positivity), ← one_div] at hw
  have h := (div_lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _) (Nat.cast_pos.mpr hm)).mp hw
  linarith

/-- The strict exponent gap absorbs both constants in `|W| ≤ 3m` and
`d ≥ (m/2)^q`. The cutoff does not depend on the graph. -/
private lemma exists_cutoff {α q : ℝ} (hgap : α < q) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (3 * (m : ℝ)) ^ α ≤ ((m : ℝ) / 2) ^ q := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (q - α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp ht ((3 : ℝ) ^ α * 2 ^ q)
  refine ⟨max M 1, fun m hm ↦ ?_⟩
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hm'.le, Real.div_rpow hm'.le (by norm_num),
    le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) q)]
  calc
    _ = (m : ℝ) ^ α * (3 ^ α * 2 ^ q) := by ring
    _ ≤ (m : ℝ) ^ α * (m : ℝ) ^ (q - α) :=
      mul_le_mul_of_nonneg_left (hM m (by omega)) (Real.rpow_nonneg hm'.le _)
    _ = (m : ℝ) ^ q := by rw [← Real.rpow_add hm', add_sub_cancel]

/- Deleting a whole word cycle. -/

private def closeWord (t : Word) : Word := t ++ [t.headD 0]

private lemma closed_closeWord {A : Finset ℕ} {E : Edges} {t : Word}
    (ht : Rotation.IsCycle A E t) : Closed (closeWord t) := by
  cases t with
  | nil => have := ht.length_ge; simp at this
  | cons a l => exact ⟨a, l, rfl, ht.length_ge, ht.nodup⟩

private lemma cycle_subset {A : Finset ℕ} {E : Edges} {t : Word} (ht : Rotation.IsCycle A E t) :
    edgeSet (closeWord t) ⊆ E := fun _ he ↦ ht.closed_edges _ (List.mem_toFinset.mp he)

/-- Every letter before the appended letter has a successor edge, even the last
letter of `t`. No assertion about a multiset degree or edge multiplicity is needed. -/
private lemma on_edge_snoc {t : Word} {v : ℕ} (hv : v ∈ t) (a : ℕ) :
    ∃ e ∈ wordEdges (t ++ [a]), v ∈ e := by
  induction t with
  | nil => simp at hv
  | cons x t ih =>
    cases t with
    | nil =>
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨s(v,a), List.mem_cons_self, Sym2.mem_mk_left ..⟩
    | cons y t =>
      change ∃ e ∈ s(x,y) :: wordEdges ((y :: t) ++ [a]), v ∈ e
      rcases List.mem_cons.mp hv with h | h
      · subst v; exact ⟨_, List.mem_cons_self, Sym2.mem_mk_left ..⟩
      · obtain ⟨e, he, hve⟩ := ih h
        exact ⟨e, List.mem_cons_of_mem _ he, hve⟩

private lemma cycle_meets {t : Word} {v : ℕ} (hv : v ∈ t.toFinset) :
    ∃ e ∈ edgeSet (closeWord t), v ∈ e := by
  obtain ⟨e, he, hve⟩ := on_edge_snoc (List.mem_toFinset.mp hv) (t.headD 0)
  exact ⟨e, List.mem_toFinset.mpr he, hve⟩

private lemma cycle_degree_pos {A : Finset ℕ} {E : Edges} {t : Word} (ht : Rotation.IsCycle A E t)
    {v : ℕ} (hv : v ∈ t.toFinset) : 0 < degree E v := by
  obtain ⟨e, he, hve⟩ := cycle_meets hv
  exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨cycle_subset ht he, hve⟩⟩

private lemma degree_sdiff_lt {E P : Edges} (hP : P ⊆ E) {v : ℕ} (hm : ∃ e ∈ P, v ∈ e) :
    degree (E \ P) v < degree E v := by
  obtain ⟨e, he, hve⟩ := hm
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter (v ∈ ·)
    (Finset.sdiff_subset : E \ P ⊆ E))).2
  exact ⟨e, Finset.mem_filter.mpr ⟨hP he, hve⟩,
    fun hf ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).2 he⟩

private lemma peel_cycle (p : ℝ) {A : Finset ℕ} {E : Edges} {t : Word}
    (ht : Rotation.IsCycle A E t) (hw : 1 ≤ ∑ v ∈ t.toFinset, weight p (degree E v)) :
    ∃ F ⊆ E, F.card < E.card ∧ cost E ≤ 1 + cost F ∧
      1 + potential p A F ≤ potential p A E := by
  let P := edgeSet (closeWord t)
  let F := E \ P
  have hP : P ⊆ E := cycle_subset ht
  have hF : F ⊆ E := Finset.sdiff_subset
  have hdrop := hw.trans (weight_le_potential_drop p ht.vertices hF
    (fun _ hv ↦ degree_sdiff_lt hP (cycle_meets hv)))
  have hne : F ≠ E := by intro heq; rw [heq] at hdrop; linarith
  exact ⟨F, hF, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hF, hne⟩),
    (cost_split hP).trans (Nat.add_le_add_right (cost_cycle (closed_closeWord ht)) _), by linarith⟩

/- Edges incident to the vertices being retired. -/

private def incident (S : Finset ℕ) (E : Edges) : Edges :=
  E.filter fun e ↦ ∃ v ∈ S, v ∈ e

private lemma mem_incident {S : Finset ℕ} {E : Edges} {e : Edge} :
    e ∈ incident S E ↔ e ∈ E ∧ ∃ v ∈ S, v ∈ e := Finset.mem_filter

private lemma incident_subset (S : Finset ℕ) (E : Edges) : incident S E ⊆ E :=
  Finset.filter_subset _ _

private lemma incident_covers (S : Finset ℕ) (E : Edges) : Covers S (incident S E) :=
  fun _ he ↦ (mem_incident.mp he).2

private lemma remainder_supported {A S : Finset ℕ} {E : Edges} (hs : Supported A E) :
    Supported (A \ S) (E \ incident S E) := by
  intro e he v hve
  obtain ⟨heE, hn⟩ := Finset.mem_sdiff.mp he
  exact Finset.mem_sdiff.mpr ⟨hs e heE v hve,
    fun hvS ↦ hn (mem_incident.mpr ⟨heE, v, hvS, hve⟩)⟩

/-- Taking *all* incident edges preserves the degrees on the cover side. -/
private lemma degree_incident {S : Finset ℕ} {E : Edges} {v : ℕ} (hv : v ∈ S) :
    degree (incident S E) v = degree E v := by
  apply congrArg Finset.card
  ext e
  simp only [Finset.mem_filter, mem_incident]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, v, hv, h.2⟩, h.2⟩⟩

private lemma card_incident_singleton (v : ℕ) (E : Edges) :
    (incident {v} E).card = degree E v := by simp [incident, Lovasz.degree]

private lemma degree_eq_neighbors {A : Finset ℕ} {E : Edges} (hs : Supported A E) (v : ℕ) :
    degree E v = (Rotation.neighbors A E v).card := by
  have heq : E.filter (v ∈ ·) = (Rotation.neighbors A E v).image (fun x ↦ s(v,x)) := by
    ext e
    constructor
    · intro he
      obtain ⟨heE, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hs _ heE _ (by simp), heE⟩, rfl⟩
    · intro he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, Sym2.mem_mk_left ..⟩
  change (E.filter (v ∈ ·)).card = _
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Sym2.congr_right.mp h)]

private lemma incident_supported {A R S : Finset ℕ} {E : Edges} (hs : Supported A E)
    (hSR : S ⊆ R) : Supported (R ∪ Rotation.neighborhood A E R) (incident S E) := by
  intro e he x hx
  obtain ⟨heE, v, hvS, hve⟩ := mem_incident.mp he
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact Finset.mem_union_left _ (hSR hvS)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hSR hvS,
      Finset.mem_filter.mpr ⟨hs _ heE _ (Sym2.mem_mk_right ..), heE⟩⟩)

/-- For small neighborhoods it suffices to pay one per edge: each is a pair
from `S × W`. This bound does not require any degree lower bound. -/
private lemma cost_le_of_cover {W S : Finset ℕ} {P : Edges} (hs : Supported W P)
    (hc : Covers S P) : cost P ≤ S.card * W.card := by
  refine (cost_le_card P).trans ((Finset.card_le_card (t := Finset.image₂ Sym2.mk S W) ?_).trans
    (Finset.card_image₂_le ..))
  intro e he
  obtain ⟨v, hvS, hve⟩ := hc e he
  obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact Finset.mem_image₂.mpr ⟨v, hvS, u, hs _ he _ (Sym2.mem_mk_right ..), rfl⟩

/-- The local hypothesis only constrains degrees *on the cover*, and is only
required above the fixed threshold `N`. -/
def DenseCoverBound (α : ℝ) (K N : ℕ) : Prop :=
  ∀ (A S : Finset ℕ) (E : Edges), N ≤ A.card → S ⊆ A → Supported A E → Loopless E →
    Covers S E → (∀ v ∈ S, (A.card : ℝ) ^ α ≤ (degree E v : ℝ)) → cost E ≤ K * A.card

/-- If no cycle can pay for itself out of degree credit, there is a nonempty
set of vertices whose entire incident edge set can be paid for linearly in the
number of vertices retired, with a graph-independent constant. -/
private lemma exists_retirement_bound {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α) (hgap : α < p⁻¹)
    {K N : ℕ} (hdense : DenseCoverBound α K N) :
    ∃ L : ℕ, ∀ (A : Finset ℕ) (E : Edges), Supported A E → Loopless E → E.Nonempty →
      (∀ t : Word, Rotation.IsCycle A E t → ∑ v ∈ t.toFinset, weight p (degree E v) < 1) →
      ∃ S ⊆ A, S.Nonempty ∧ cost (incident S E) ≤ L * S.card := by
  obtain ⟨M, hM⟩ := exists_cutoff hgap
  let T := max M N
  let L := 1 + 3 * T + 6 * K
  refine ⟨L, ?_⟩
  intro A E hs hl hne hlight
  have hs' {a b : ℕ} (he : Rotation.Adj E a b) : a ∈ A ∧ b ∈ A :=
    ⟨hs _ he _ (Sym2.mem_mk_left ..), hs _ he _ (Sym2.mem_mk_right ..)⟩
  rcases Rotation.rotation_certificate A E hs' hl hne with ⟨v, hv, hone⟩ |
    ⟨t, R, ht, hR, hWt, hWcard⟩
  · refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.singleton_nonempty v, ?_⟩
    calc
      _ ≤ (incident {v} E).card := cost_le_card _
      _ = 1 := (card_incident_singleton ..).trans ((degree_eq_neighbors hs v).trans hone)
      _ ≤ L * ({v} : Finset ℕ).card := by simp only [Finset.card_singleton, Nat.mul_one]; dsimp [L]; omega
  · let W := R ∪ Rotation.neighborhood A E R
    have hRW : R ⊆ W := Finset.subset_union_left
    have hRt := hRW.trans hWt
    have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hRt
      (fun v _ _ ↦ weight_nonneg p (degree E v))).trans_lt (hlight t ht)
    obtain ⟨S, hSR, hhalf, hsmall⟩ := high_part hR (fun v ↦ weight_nonneg p (degree E v)) hsum
    have hm := Finset.card_pos.mpr hR
    have hSW := hSR.trans hRW
    have hsW : Supported W (incident S E) := incident_supported hs hSR
    have hc := incident_covers S E
    refine ⟨S, hSR.trans (hRt.trans ht.vertices), Finset.card_pos.mp (by omega), ?_⟩
    change W.card ≤ 3 * R.card at hWcard
    by_cases hlarge : T ≤ R.card
    · -- Large enough for both the exponent comparison and the local hypothesis.
      have hMW : N ≤ W.card := (le_max_right M N).trans (hlarge.trans (Finset.card_le_card hRW))
      have hdeg (v : ℕ) (hv : v ∈ S) : (W.card : ℝ) ^ α ≤ (degree (incident S E) v : ℝ) := by
        rw [degree_incident hv]
        calc
          _ ≤ (3 * (R.card : ℝ)) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast hWcard) hα
          _ ≤ ((R.card : ℝ) / 2) ^ p⁻¹ := hM _ ((le_max_left M N).trans hlarge)
          _ ≤ _ := degree_of_light hp hm (cycle_degree_pos ht (hRt (hSR hv))) (hsmall v hv)
      calc
        _ ≤ K * W.card := hdense W S _ hMW hSW hsW (Loopless.mono hl (incident_subset ..)) hc hdeg
        _ ≤ K * (6 * S.card) := Nat.mul_le_mul_left _ (by omega)
        _ = (6 * K) * S.card := by ring
        _ ≤ L * S.card := Nat.mul_le_mul_right _ (by dsimp [L]; omega)
    · -- Here |W| ≤ 3T, so even singleton-edge atoms are cheap enough.
      have hWL : W.card ≤ L := by dsimp [L]; omega
      exact (cost_le_of_cover hsW hc).trans (by simpa [mul_comm] using Nat.mul_le_mul_left S.card hWL)

/-- Weighted reduction with a flexible summable weight exponent `p` and
one-sided minimum-degree exponent `α`. -/
theorem global_of_dense_cover_of_exponents {p α : ℝ} (hp : 1 < p) (hα : 0 ≤ α) (hgap : α < p⁻¹)
    (dense : ∃ K N : ℕ, DenseCoverBound α K N) :
    ∃ C : ℕ, ∀ (A : Finset ℕ) (E : Edges), Supported A E → Loopless E → cost E ≤ C * A.card := by
  obtain ⟨K, N, hdense⟩ := dense
  obtain ⟨L, hL⟩ := exists_retirement_bound (zero_lt_one.trans hp) hα hgap hdense
  obtain ⟨B, hB⟩ := exists_potential_bound hp
  -- Reserve L per remaining vertex, in addition to the current degree credit.
  have account : ∀ n : ℕ, ∀ (A : Finset ℕ) (E : Edges), A.card + E.card = n →
      Supported A E → Loopless E → (cost E : ℝ) ≤ potential p A E + (L : ℝ) * A.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A E hn hs hl
      by_cases he : E = ∅
      · subst E
        rw [cost_empty, Nat.cast_zero]
        exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ credit_nonneg _ _) (by positivity)
      by_cases heavy : ∃ t : Word, Rotation.IsCycle A E t ∧ 1 ≤ ∑ v ∈ t.toFinset, weight p (degree E v)
      · obtain ⟨t, ht, hw⟩ := heavy
        obtain ⟨F, hF, hlt, hcost, hdrop⟩ := peel_cycle p ht hw
        have hI := ih (A.card + F.card) (by omega) A F rfl
          (Supported.mono hs (fun _ hx ↦ hx) hF) (Loopless.mono hl hF)
        have hc : (cost E : ℝ) ≤ 1 + (cost F : ℝ) := by exact_mod_cast hcost
        linarith
      · have hlight (t : Word) (ht : Rotation.IsCycle A E t) : ∑ v ∈ t.toFinset, weight p (degree E v) < 1 :=
          lt_of_not_ge fun hw ↦ heavy ⟨t, ht, hw⟩
        obtain ⟨S, hSA, hSne, hcost⟩ := hL A E hs hl (Finset.nonempty_iff_ne_empty.mpr he) hlight
        let F := E \ incident S E
        have hF : F ⊆ E := Finset.sdiff_subset
        have hcard := Finset.card_sdiff_add_card_eq_card hSA
        have hlt : (A \ S).card + F.card < n := by
          have := Finset.card_le_card hF
          have := Finset.card_pos.mpr hSne
          omega
        have hI := ih _ hlt (A \ S) F rfl (remainder_supported hs) (Loopless.mono hl hF)
        have hmono := potential_mono p (Finset.sdiff_subset : A \ S ⊆ A) hF
        have hc : cost E ≤ L * S.card + cost F :=
          (cost_split (incident_subset S E)).trans (Nat.add_le_add_right hcost _)
        have hc' : (cost E : ℝ) ≤ (L : ℝ) * S.card + cost F := by exact_mod_cast hc
        have hcard' : ((A \ S).card : ℝ) + S.card = A.card := by exact_mod_cast hcard
        rw [← hcard', mul_add]
        linarith
  refine ⟨B + L, fun A E hs hl ↦ ?_⟩
  have h := (account _ A E rfl hs hl).trans (add_le_add (hB A E) (le_refl _))
  rw [← add_mul] at h
  exact_mod_cast h

/-- A uniform linear bound on graphs with a one-sided `n^0.999` dense cover
implies a uniform linear bound on all supported loopless edge sets. -/
theorem global_of_dense_cover
    (dense : ∃ K N : ℕ, ∀ (A S : Finset ℕ) (E : Edges),
      N ≤ A.card → S ⊆ A → Supported A E → Loopless E → Covers S E →
      (∀ v ∈ S, (A.card : ℝ) ^ (0.999 : ℝ) ≤ (degree E v : ℝ)) → cost E ≤ K * A.card) :
    ∃ C : ℕ, ∀ (A : Finset ℕ) (E : Edges), Supported A E → Loopless E → cost E ≤ C * A.card :=
  global_of_dense_cover_of_exponents (p := 1.0001) (α := 0.999)
    (by norm_num) (by norm_num) (by norm_num) dense

end

end EG184.Reduction
