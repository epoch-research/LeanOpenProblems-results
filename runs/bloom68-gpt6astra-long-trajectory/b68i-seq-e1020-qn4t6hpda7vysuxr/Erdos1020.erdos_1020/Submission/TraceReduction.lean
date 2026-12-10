import Submission.BlockerCritical
import Submission.Shifting

/-!
# Finite shifted traces and the exact blocker reduction

For `r ≥ 2`, `k ≥ 2`, `n ≥ r*k`, the literal trace of a shifted uniform
matching-free family on the first `r*k-1` vertices is an empty-free up-family
through rank `r`, with no `k` disjoint members. No maximality is assumed.

Main API:
* `exists_disjoint_extension` simultaneously fills disjoint finite sets to any
  prescribed capacities within the ground-set budget, including empty seeds.
* `mem_of_separated_sdiff` implements several genuine downward replacements.
  `exists_disjoint_trace_completions` uses only the first `r*k` vertices and
  produces original edges, not merely edges of an abstract relaxation.
* `noMatching_iff_no_balancedPartition` is the exact balanced-partition
  criterion on `r*k-1` vertices, with one `(r-1)`-block and `k-1` `r`-blocks.
* `trace_level_subset_beta` connects the actual penultimate trace layer to
  `BlockerCritical.beta` of its literal missing top rank.
* `beta_noMatching` proves that the entire actual boundary has no `k` disjoint
  `(r-1)`-sets, for arbitrary missing families (no order assumption).
* `fixedTopCompletion_greatest` and `feasible_penultimate_iff_subset_beta`
  prove the exact fixed-top completion. All positive lower ranks are given by
  the all-penultimate-supersets test, equivalently a shadow complement.
* `shifted_trace_reduction` bundles the actual finite structural reduction;
  `trace_critical_reduction` hands it to the verified critical-support API.

Abstract completion may fill ranks that have zero weight for a particular
ambient `n`. It does not assert that those ranks occur as actual edge traces.
`Submission.TraceCounting` separately proves the optional fiber-counting bound
and the exact weighted trace formula under inclusion-maximality.

The abstract results use arbitrary finite ground sets, even in an infinite
ambient type. Only the actual trace/shifting statements use `Fin n`. These are
structural reductions, not a sharp chord or a proof of an extremal matching
conjecture. No extremal shadow inequality is used.
-/

namespace Erdos1020.TraceReduction

open BlockerCritical Shifting

section FiniteFilling

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Disjoint sets can be enlarged to any prescribed capacities whose total fits
in the finite ground set. Empty initial sets and zero capacities are permitted.
The construction is simultaneous, so the enlarged sets remain disjoint. -/
theorem exists_disjoint_extension (V : Finset α) (A : ι → Finset α) (c : ι → ℕ)
    (hAV : ∀ i, A i ⊆ V) (hAc : ∀ i, (A i).card ≤ c i)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hbudget : (∑ i, c i) ≤ V.card) :
    ∃ B : ι → Finset α,
      (∀ i, A i ⊆ B i ∧ B i ⊆ V ∧ (B i).card = c i) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  let candidates := (Fintype.piFinset (fun _ : ι => V.powerset)).filter
    (fun B => (∀ i, A i ⊆ B i ∧ (B i).card ≤ c i) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)))
  have hAcand : A ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
    exact ⟨hAV, (fun i => ⟨Finset.Subset.refl _, hAc i⟩), hd⟩
  obtain ⟨B, hBcand, hmax⟩ := Finset.exists_max_image candidates
    (fun B => ∑ i, (B i).card) ⟨A, hAcand⟩
  obtain ⟨hBV, hAB, hBd⟩ := (show (∀ i, B i ⊆ V) ∧
      (∀ i, A i ⊆ B i ∧ (B i).card ≤ c i) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) from by
    simpa only [candidates, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_powerset] using hBcand)
  refine ⟨B, ?_, hBd⟩
  intro i
  refine ⟨(hAB i).1, hBV i, ?_⟩
  by_contra hneq
  have hlt : (B i).card < c i := lt_of_le_of_ne (hAB i).2 hneq
  have hsum : (∑ j, (B j).card) < ∑ j, c j :=
    Finset.sum_lt_sum (fun j _ => (hAB j).2) ⟨i, Finset.mem_univ _, hlt⟩
  obtain ⟨x, hxV, hxU⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_biUnion_le.trans_lt (hsum.trans_le hbudget) :
      (Finset.univ.biUnion B).card < V.card)
  have hx : ∀ j, x ∉ B j := fun j hj =>
    hxU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  let B' : ι → Finset α := fun j => if j = i then insert x (B i) else B j
  have hinc : ∀ j, B j ⊆ B' j := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [B']
    · simp [B', hji]
  have hB'cand : B' ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        simpa [B'] using (Finset.insert_subset_iff.mpr ⟨hxV, hBV i⟩)
      · simpa [B', hji] using hBV j
    · intro j
      refine ⟨(hAB j).1.trans (hinc j), ?_⟩
      by_cases hji : j = i
      · subst j
        simpa [B', hx i] using hlt
      · simpa [B', hji] using (hAB j).2
    · intro j l hjl
      by_cases hji : j = i <;> by_cases hli : l = i
      · exact (hjl (hji.trans hli.symm)).elim
      · subst j
        simpa [B', hli] using
          (Finset.disjoint_insert_left.mpr ⟨hx l, hBd hjl⟩)
      · subst l
        simpa [B', hji] using
          (Finset.disjoint_insert_right.mpr ⟨hx j, hBd hjl⟩)
      · simpa [B', hji, hli] using hBd hjl
  have hmore : (∑ j, (B j).card) < ∑ j, (B' j).card := by
    apply Finset.sum_lt_sum (fun j _ => Finset.card_le_card (hinc j))
    exact ⟨i, Finset.mem_univ _, by simp [B', hx i]⟩
  exact (not_lt_of_ge (hmax B' hB'cand)) hmore

/-- Indexed disjoint nonempty members give a matching of the index-set size.
Nonemptiness is essential: an empty set cannot be counted repeatedly. -/
theorem hasMatching_of_indexed {H : Finset (Finset α)} (A : ι → Finset α)
    (hA : ∀ i, A i ∈ H) (hne : ∀ i, (A i).Nonempty)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    HasMatching H (Fintype.card ι) := by
  classical
  have hinj : Function.Injective A := by
    intro i j heq
    by_contra hij
    obtain ⟨x, hx⟩ := hne i
    exact Finset.disjoint_left.mp (hd hij) hx (heq ▸ hx)
  refine ⟨Finset.univ.image A, ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    exact hA i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro E hE F hF hEF
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    exact hd (fun hij => hEF (congrArg A hij))

end FiniteFilling

section Replacements

variable {α : Type*} [LinearOrder α]

/-- Several downward replacements at once. If the two sets have equal size,
and every new vertex is smaller than every removed vertex, membership in a
shifted family is preserved. The common vertices are not changed. -/
theorem mem_of_separated_sdiff {H : Finset (Finset α)} (hs : Shifted H)
    {E F : Finset α} (hE : E ∈ H) (hcard : F.card = E.card)
    (hsep : ∀ x ∈ F \ E, ∀ y ∈ E \ F, x < y) : F ∈ H := by
  classical
  induction hq : (F \ E).card using Nat.strong_induction_on generalizing E with
  | h q ih =>
    by_cases hFE : F ⊆ E
    · have heq : F = E := Finset.eq_of_subset_of_card_le hFE hcard.ge
      simpa [heq] using hE
    obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr hFE
    have hEF : ¬ E ⊆ F := by
      intro hsub
      exact hFE (Finset.eq_of_subset_of_card_le hsub hcard.le ▸ Finset.Subset.refl _)
    obtain ⟨y, hy⟩ := Finset.sdiff_nonempty.mpr hEF
    have hxF := (Finset.mem_sdiff.mp hx).1
    have hxE := (Finset.mem_sdiff.mp hx).2
    have hyE := (Finset.mem_sdiff.mp hy).1
    have hyF := (Finset.mem_sdiff.mp hy).2
    let E' := insert x (E.erase y)
    have hE' : E' ∈ H := hs hE (hsep x hx y hy) hyE hxE
    have hcard' : F.card = E'.card := by
      dsimp [E']
      rw [Finset.card_insert_of_notMem (fun h => hxE (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hyE]
      have := Finset.card_pos.mpr ⟨y, hyE⟩
      omega
    have hdiff : F \ E' = (F \ E).erase x := by
      ext z
      simp only [E', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hzF, hz⟩
        refine ⟨fun hzx => hz (Or.inl hzx), hzF, ?_⟩
        intro hzE
        exact hz (Or.inr ⟨fun hzy => hyF (hzy ▸ hzF), hzE⟩)
      · rintro ⟨hzx, hzF, hzE⟩
        exact ⟨hzF, fun h => h.elim hzx (fun h => hzE h.2)⟩
    have hlt : (F \ E').card < q := by
      rw [hdiff, Finset.card_erase_of_mem hx, ← hq]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    apply ih (F \ E').card hlt hE' hcard' ?_ rfl
    intro a ha b hb
    have haold : a ∈ F \ E := Finset.mem_of_mem_erase (hdiff ▸ ha)
    have hbold : b ∈ E \ F := by
      obtain ⟨hb, hbF⟩ := Finset.mem_sdiff.mp hb
      rcases Finset.mem_insert.mp hb with hbx | hbE
      · exact (hbF (hbx ▸ hxF)).elim
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hbE, hbF⟩
    exact hsep a haold b hbold

end Replacements

section Families

variable {α : Type*} [DecidableEq α]

/-- The literal intersection trace; no saturation or maximality is assumed. -/
def trace (V : Finset α) (H : Finset (Finset α)) : Finset (Finset α) :=
  H.image (fun E => E ∩ V)

@[simp]
theorem mem_trace {V S : Finset α} {H : Finset (Finset α)} :
    S ∈ trace V H ↔ ∃ E ∈ H, E ∩ V = S := by
  simp [trace]

/-- The rank-`d` part of a finite family. -/
def level (T : Finset (Finset α)) (d : ℕ) : Finset (Finset α) :=
  T.filter (fun S => S.card = d)

omit [DecidableEq α] in
@[simp]
theorem mem_level {T : Finset (Finset α)} {d : ℕ} {S : Finset α} :
    S ∈ level T d ↔ S ∈ T ∧ S.card = d := by
  simp [level]

omit [DecidableEq α] in
theorem level_subset (T : Finset (Finset α)) (d : ℕ) : level T d ⊆ T :=
  Finset.filter_subset _ _

/-- All members are subsets of `V` of size at most `r`. -/
def Supported (V : Finset α) (r : ℕ) (T : Finset (Finset α)) : Prop :=
  ∀ S ∈ T, S ⊆ V ∧ S.card ≤ r

/-- Up-closure only through rank `r`, and only inside the specified core. -/
def UpClosed (V : Finset α) (r : ℕ) (T : Finset (Finset α)) : Prop :=
  ∀ ⦃S⦄, S ∈ T → ∀ ⦃U⦄, S ⊆ U → U ⊆ V → U.card ≤ r → U ∈ T

/-- A nonempty-set up-family on the core, without `k` disjoint members. -/
structure Feasible (V : Finset α) (r k : ℕ) (T : Finset (Finset α)) : Prop where
  supported : Supported V r T
  empty_notMem : ∅ ∉ T
  upClosed : UpClosed V r T
  noMatching : NoMatching T k

omit [DecidableEq α] in
theorem Feasible.nonempty {V : Finset α} {r k : ℕ} {T : Finset (Finset α)}
    (h : Feasible V r k T) {S : Finset α} (hS : S ∈ T) : S.Nonempty := by
  apply Finset.nonempty_iff_ne_empty.mpr
  rintro rfl
  exact h.empty_notMem hS

theorem trace_supported {V : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hu : (H : Set (Finset α)).Sized r) : Supported V r (trace V H) := by
  intro S hS
  obtain ⟨E, hE, rfl⟩ := mem_trace.mp hS
  exact ⟨Finset.inter_subset_right,
    (Finset.card_le_card Finset.inter_subset_left).trans (hu hE).le⟩

end Families

section OrderedTraces

variable {α : Type*} [LinearOrder α]

/-- On an initial segment, an actual trace is up-closed through the original
uniform rank. Enlarge the trace using original tail vertices, then apply the
proved several-replacement lemma. -/
theorem trace_upClosed {V : Finset α} {H : Finset (Finset α)} {r : ℕ}
    (hV : ∀ x ∈ V, ∀ y, y ∉ V → x < y)
    (hs : Shifted H) (hu : (H : Set (Finset α)).Sized r) :
    UpClosed V r (trace V H) := by
  intro S hS U hSU hUV hUcard
  obtain ⟨E, hE, rfl⟩ := mem_trace.mp hS
  have hbig : r ≤ (E ∪ U).card := by
    rw [← hu hE]
    exact Finset.card_le_card Finset.subset_union_left
  obtain ⟨F, hUF, hFEU, hFcard⟩ := Finset.exists_subsuperset_card_eq
    Finset.subset_union_right hUcard hbig
  have hF : F ∈ H := by
    apply mem_of_separated_sdiff hs hE (hFcard.trans (hu hE).symm)
    intro x hx y hy
    obtain ⟨hxF, hxE⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyE, hyF⟩ := Finset.mem_sdiff.mp hy
    have hxU : x ∈ U := (Finset.mem_union.mp (hFEU hxF)).resolve_left hxE
    apply hV x (hUV hxU) y
    intro hyV
    exact hyF (hUF (hSU (Finset.mem_inter.mpr ⟨hyE, hyV⟩)))
  refine mem_trace.mpr ⟨F, hF, ?_⟩
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨hxF, hxV⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp (hFEU hxF) with hxE | hxU
    · exact hSU (Finset.mem_inter.mpr ⟨hxE, hxV⟩)
    · exact hxU
  · intro x hx
    exact Finset.mem_inter.mpr ⟨hUF hx, hUV hx⟩

end OrderedTraces

section ActualTraces

variable {n r k : ℕ}

/-- The first `m` vertices of `Fin n` (zero-based labels). -/
def initialSegment (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x.val < m)

@[simp]
theorem mem_initialSegment {m : ℕ} {x : Fin n} : x ∈ initialSegment n m ↔ x.val < m := by
  simp [initialSegment]

theorem initialSegment_eq_map {m : ℕ} (hm : m ≤ n) :
    initialSegment n m = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) := by
  ext x
  constructor
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x.val, mem_initialSegment.mp hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact mem_initialSegment.mpr y.isLt

@[simp]
theorem card_initialSegment {m : ℕ} (hm : m ≤ n) : (initialSegment n m).card = m := by
  rw [initialSegment_eq_map hm]
  simp

theorem initialSegment_mono {a b : ℕ} (hab : a ≤ b) : initialSegment n a ⊆ initialSegment n b := by
  intro x hx
  exact mem_initialSegment.mpr ((mem_initialSegment.mp hx).trans_le hab)

theorem initialSegment_lt_outside {m : ℕ} {x y : Fin n}
    (hx : x ∈ initialSegment n m) (hy : y ∉ initialSegment n m) : x < y := by
  have hx' := mem_initialSegment.mp hx
  have hy' : ¬ y.val < m := fun h => hy (mem_initialSegment.mpr h)
  show x.val < y.val
  omega

/-- A completion retaining the old core trace and using only the core plus its
next vertex is an original edge. The possible common next vertex causes no
problem: new and removed vertices are distinct, hence the replacement is strict. -/
theorem initialSegment_completion_mem {H : Finset (Finset (Fin n))} {m : ℕ}
    (hs : Shifted H) {E F : Finset (Fin n)} (hE : E ∈ H)
    (hcard : F.card = E.card) (htrace : E ∩ initialSegment n m ⊆ F)
    (hF : F ⊆ initialSegment n (m + 1)) : F ∈ H := by
  apply mem_of_separated_sdiff hs hE hcard
  intro x hx y hy
  obtain ⟨hxF, hxE⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyE, hyF⟩ := Finset.mem_sdiff.mp hy
  have hxval := mem_initialSegment.mp (hF hxF)
  have hyval : m ≤ y.val := by
    by_contra h
    exact hyF (htrace (Finset.mem_inter.mpr ⟨hyE, mem_initialSegment.mpr (by omega)⟩))
  have hxy : x.val ≠ y.val := fun h => hxE (Fin.ext h ▸ hyE)
  show x.val < y.val
  omega

/-- Simultaneously complete any indexed disjoint actual traces to disjoint
original `r`-edges using just the first `r*k` vertices. The traces themselves
need not be nonempty or distinct; the positive-size completions will be distinct. -/
theorem exists_disjoint_trace_completions {ι : Type*} [Fintype ι]
    {H : Finset (Finset (Fin n))} (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hn : r * k ≤ n)
    (hι : Fintype.card ι = k) (A : ι → Finset (Fin n))
    (hA : ∀ i, A i ∈ trace (initialSegment n (r * k - 1)) H)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
    ∃ B : ι → Finset (Fin n),
      (∀ i, A i ⊆ B i ∧ B i ⊆ initialSegment n (r * k) ∧ (B i).card = r ∧ B i ∈ H) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  have hAV : ∀ i, A i ⊆ initialSegment n (r * k) := fun i =>
    ((trace_supported hu) _ (hA i)).1.trans (initialSegment_mono (Nat.sub_le _ _))
  have hAr : ∀ i, (A i).card ≤ r := fun i => ((trace_supported hu) _ (hA i)).2
  have hbudget : (∑ _ : ι, r) ≤ (initialSegment n (r * k)).card := by
    simp [card_initialSegment hn, hι, Nat.mul_comm]
  obtain ⟨B, hB, hBd⟩ := exists_disjoint_extension (initialSegment n (r * k)) A (fun _ => r)
    hAV hAr hd hbudget
  refine ⟨B, ?_, hBd⟩
  intro i
  refine ⟨(hB i).1, (hB i).2.1, (hB i).2.2, ?_⟩
  obtain ⟨E, hE, hEA⟩ := mem_trace.mp (hA i)
  apply initialSegment_completion_mem (m := r * k - 1) hs hE ((hB i).2.2.trans (hu hE).symm)
  · simpa only [hEA] using (hB i).1
  · exact (hB i).2.1.trans (initialSegment_mono (by omega))

/-- Disjoint indexed actual traces force an actual matching in the original
shifted family, not merely a matching in an abstract relaxation. -/
theorem hasMatching_of_trace_indexed {ι : Type*} [Fintype ι]
    {H : Finset (Finset (Fin n))} (hr : 0 < r) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hn : r * k ≤ n)
    (hι : Fintype.card ι = k) (A : ι → Finset (Fin n))
    (hA : ∀ i, A i ∈ trace (initialSegment n (r * k - 1)) H)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) : HasMatching H k := by
  obtain ⟨B, hB, hBd⟩ := exists_disjoint_trace_completions hs hu hn hι A hA hd
  rw [← hι]
  exact hasMatching_of_indexed B (fun i => (hB i).2.2.2)
    (fun i => Finset.card_pos.mp (by rw [(hB i).2.2.1]; exact hr)) hBd

/-- The actual trace on `r*k-1` vertices has no `k` disjoint members. -/
theorem trace_noMatching {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hs : Shifted H) (hu : (H : Set (Finset (Fin n))).Sized r)
    (hn : r * k ≤ n) (hm : NoMatching H k) :
    NoMatching (trace (initialSegment n (r * k - 1)) H) k := by
  rintro ⟨M, hM, hcard, hd⟩
  apply hm
  apply hasMatching_of_trace_indexed hr hs hu hn
    (by simpa using hcard : Fintype.card M = k) (fun i : M => i.val)
  · exact fun i => hM i.property
  · intro i j hij
    exact hd i.property j.property (fun h => hij (Subtype.ext h))

/-- An empty actual trace would lift `k` copies of the empty set to `k`
distinct positive-size original edges. This is stronger than treating the
empty set as a single member of a finite matching. -/
theorem empty_notMem_trace {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hs : Shifted H) (hu : (H : Set (Finset (Fin n))).Sized r)
    (hn : r * k ≤ n) (hm : NoMatching H k) :
    ∅ ∉ trace (initialSegment n (r * k - 1)) H := by
  intro h0
  apply hm
  apply hasMatching_of_trace_indexed hr hs hu hn (Fintype.card_fin k)
    (fun _ : Fin k => ∅) (fun _ => h0)
  intro i j _
  exact Finset.disjoint_empty_left _

/-- The actual shifted trace has all the finite up-family feasibility
properties. No maximality hypothesis on the original family is needed. -/
theorem trace_feasible {H : Finset (Finset (Fin n))}
    (hr : 0 < r) (hs : Shifted H) (hu : (H : Set (Finset (Fin n))).Sized r)
    (hn : r * k ≤ n) (hm : NoMatching H k) :
    Feasible (initialSegment n (r * k - 1)) r k (trace (initialSegment n (r * k - 1)) H) := by
  refine ⟨trace_supported hu, empty_notMem_trace hr hs hu hn hm, ?_,
    trace_noMatching hr hs hu hn hm⟩
  exact trace_upClosed (fun _ hx _ hy => initialSegment_lt_outside hx hy) hs hu

end ActualTraces

section BalancedPartitions

variable {α : Type*} [DecidableEq α]

/-- Disjoint nonempty indexed blocks of total size `V.card` form a literal
perfect partition, not just a packing. -/
theorem isPartition_image {ι : Type*} [Fintype ι]
    {V : Finset α} {T : Finset (Finset α)} (B : ι → Finset α)
    (hBT : ∀ i, B i ∈ T) (hBV : ∀ i, B i ⊆ V)
    (hne : ∀ i, (B i).Nonempty)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hsum : (∑ i, (B i).card) = V.card) :
    IsPartition T V (Fintype.card ι) (Finset.univ.image B) := by
  classical
  have hinj : Function.Injective B := by
    intro i j heq
    by_contra hij
    obtain ⟨x, hx⟩ := hne i
    exact Finset.disjoint_left.mp (hd hij) hx (heq ▸ hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    exact hBT i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro E hE F hF hEF
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hF
    exact hd (fun hij => hEF (congrArg B hij))
  · have hsub : Finset.univ.biUnion B ⊆ V := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact hBV i hxi
    have hcard : (Finset.univ.biUnion B).card = V.card := by
      rw [Finset.card_biUnion (fun _ _ _ _ hij => hd hij)]
      exact hsum
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    simpa only [Finset.image_biUnion, id_eq] using heq

/-- A partition of the core into one `(r-1)`-member and `k-1` rank-`r`
members of `T`. The ground-set and cover requirements are explicit. -/
def HasBalancedPartition (V : Finset α) (r k : ℕ) (T : Finset (Finset α)) : Prop :=
  ∃ S ∈ level T (r - 1), S ⊆ V ∧
    ∃ M, IsPartition (level T r) (V \ S) (k - 1) M

/-- Every balanced partition gives `k` distinct disjoint members. -/
theorem hasMatching_of_balancedPartition {V : Finset α} {r k : ℕ}
    {T : Finset (Finset α)} (hr : 0 < r) (hk : 0 < k)
    (h : HasBalancedPartition V r k T) : HasMatching T k := by
  obtain ⟨S, hS, _, M, hM⟩ := h
  obtain ⟨hST, hScard⟩ := mem_level.mp hS
  have hSM : S ∉ M := by
    intro hSM
    have := (mem_level.mp (hM.subfamily hSM)).2
    omega
  have hdis : Disjoint S (V \ S) := by
    exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hP := (hM.mono (level_subset T r)).insert hST hSM hdis
  refine ⟨insert S M, hP.subfamily, ?_, hP.matching⟩
  simpa only [Nat.sub_add_cancel hk] using hP.card

/-- Fill any `k` disjoint small members to the exact balanced sizes. A small
block exists because `r*k` vertices do not fit in `V`; every unused core vertex
is distributed, since the new capacities sum to exactly `V.card`. -/
theorem balancedPartition_of_hasMatching {V : Finset α} {r k : ℕ}
    {T : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hT : Supported V r T)
    (hup : UpClosed V r T) (hm : HasMatching T k) :
    HasBalancedPartition V r k T := by
  classical
  obtain ⟨M, hMT, hMcard, hMd⟩ := hm
  have hsmall : ∃ S ∈ M, S.card ≤ r - 1 := by
    by_contra! hlarge
    have hall : ∀ S ∈ M, S.card = r := by
      intro S hS
      have := (hT S (hMT hS)).2
      have := hlarge S hS
      omega
    have hsub : M.biUnion id ⊆ V := by
      intro x hx
      obtain ⟨S, hS, hxS⟩ := Finset.mem_biUnion.mp hx
      exact (hT S (hMT hS)).1 hxS
    have hcard : (M.biUnion id).card = r * k := by
      rw [Finset.card_biUnion hMd]
      calc
        ∑ S ∈ M, (id S).card = ∑ _S ∈ M, r :=
          Finset.sum_congr rfl (fun S hS => hall S hS)
        _ = r * k := by simp [hMcard, Nat.mul_comm]
    have hle := Finset.card_le_card hsub
    rw [hcard, hV] at hle
    have hpos : 0 < r * k := Nat.mul_pos (by omega) (by omega)
    omega
  obtain ⟨S, hSM, hScard⟩ := hsmall
  let i₀ : M := ⟨S, hSM⟩
  let c : M → ℕ := fun i => if i = i₀ then r - 1 else r
  have hI : Fintype.card M = k := by simpa using hMcard
  have hcpos : ∀ i, 0 < c i := by
    intro i
    dsimp [c]
    split_ifs <;> omega
  have hcle : ∀ i, c i ≤ r := by
    intro i
    dsimp [c]
    split_ifs <;> omega
  have hsumc : (∑ i, c i) = V.card := by
    have hplus : (∑ i, c i) + 1 = k * r := by
      calc
        (∑ i, c i) + 1 = ∑ i, (c i + if i = i₀ then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = ∑ _i : M, r := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [c]
          split_ifs <;> omega
        _ = k * r := by simp [hMcard]
    rw [hV]
    rw [Nat.mul_comm k r] at hplus
    omega
  have hAc : ∀ i : M, i.val.card ≤ c i := by
    intro i
    by_cases hi : i = i₀
    · subst i
      simpa [c, i₀] using hScard
    · simpa [c, hi] using (hT i.val (hMT i.property)).2
  obtain ⟨B, hB, hBd⟩ := exists_disjoint_extension V (fun i : M => i.val) c
    (fun i => (hT i.val (hMT i.property)).1) hAc
    (fun i j hij => hMd i.property j.property (fun heq => hij (Subtype.ext heq))) hsumc.le
  have hBT : ∀ i, B i ∈ T := fun i =>
    hup (hMT i.property) (hB i).1 (hB i).2.1 ((hB i).2.2.le.trans (hcle i))
  have hBne : ∀ i, (B i).Nonempty := fun i =>
    Finset.card_pos.mp ((hB i).2.2.symm ▸ hcpos i)
  have hsumB : (∑ i, (B i).card) = V.card := by
    calc
      (∑ i, (B i).card) = ∑ i, c i := Finset.sum_congr rfl (fun i _ => (hB i).2.2)
      _ = V.card := hsumc
  have hp := isPartition_image B hBT (fun i => (hB i).2.1) hBne hBd hsumB
  have hi₀ : B i₀ ∈ Finset.univ.image B := Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
  refine ⟨B i₀, mem_level.mpr ⟨hBT i₀, by simpa [c] using (hB i₀).2.2⟩,
    (hB i₀).2.1, (Finset.univ.image B).erase (B i₀), ?_⟩
  have htail := hp.erase hi₀
  rw [hI] at htail
  apply htail.change_allowed
  intro E hE
  obtain ⟨hne, hEmem⟩ := Finset.mem_erase.mp hE
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hEmem
  have hi : i ≠ i₀ := fun heq => hne (congrArg B heq)
  exact mem_level.mpr ⟨hBT i, by simpa [c, hi] using (hB i).2.2⟩

/-- Exact balanced-partition criterion; there is no averaging relaxation. -/
theorem hasMatching_iff_balancedPartition {V : Finset α} {r k : ℕ}
    {T : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hT : Supported V r T) (hup : UpClosed V r T) :
    HasMatching T k ↔ HasBalancedPartition V r k T :=
  ⟨balancedPartition_of_hasMatching hr hk hV hT hup,
    hasMatching_of_balancedPartition (by omega) (by omega)⟩

/-- Negated form of the exact criterion, for ranks at most `r` on `r*k-1`
vertices. In particular it applies to up-families of ranks `1,...,r`. -/
theorem noMatching_iff_no_balancedPartition {V : Finset α} {r k : ℕ}
    {T : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hT : Supported V r T) (hup : UpClosed V r T) :
    NoMatching T k ↔ ¬ HasBalancedPartition V r k T :=
  not_congr (hasMatching_iff_balancedPartition hr hk hV hT hup)

end BalancedPartitions

section BlockerBridge

variable {α : Type*} [DecidableEq α]

/-- The literal missing rank-`r` family on the core. -/
def missing (V : Finset α) (r : ℕ) (T : Finset (Finset α)) : Finset (Finset α) :=
  edges V r \ T

@[simp]
theorem mem_missing {V E : Finset α} {r : ℕ} {T : Finset (Finset α)} :
    E ∈ missing V r T ↔ E ⊆ V ∧ E.card = r ∧ E ∉ T := by
  simp [missing, Finset.mem_powersetCard, and_assoc]

theorem missing_uniform (V : Finset α) (r : ℕ) (T : Finset (Finset α)) :
    missing V r T ⊆ edges V r := Finset.sdiff_subset

/-- The allowed family of the literal missing top rank is exactly the top rank
of a supported trace family. -/
theorem allowed_missing_eq_level {V : Finset α} {r : ℕ} {T : Finset (Finset α)}
    (hT : Supported V r T) : allowed V r (missing V r T) = level T r := by
  classical
  ext E
  simp only [mem_allowed, mem_missing, mem_level]
  constructor
  · rintro ⟨hEV, hcard, hnot⟩
    exact ⟨by tauto, hcard⟩
  · rintro ⟨hET, hcard⟩
    exact ⟨(hT E hET).1, hcard, by tauto⟩

/-- Every feasible `(r-1)`-member is an actual blocker root: up-closure gives
shadow exclusion, and an allowed complement partition would give a matching.
This forward bridge needs no equation for the size of the core. -/
theorem level_subset_beta {V : Finset α} {r k : ℕ} {T : Finset (Finset α)}
    (hr : 0 < r) (hk : 0 < k) (hT : Supported V r T)
    (hup : UpClosed V r T) (hm : NoMatching T k) :
    level T (r - 1) ⊆ beta V r k (missing V r T) := by
  intro S hS
  obtain ⟨hST, hScard⟩ := mem_level.mp hS
  refine mem_beta.mpr ⟨mem_blocked.mpr ⟨(hT S hST).1, hScard, ?_⟩, ?_⟩
  · rintro ⟨M, hM⟩
    rw [allowed_missing_eq_level hT] at hM
    exact hm (hasMatching_of_balancedPartition hr hk
      ⟨S, mem_level.mpr ⟨hST, hScard⟩, (hT S hST).1, M, hM⟩)
  · intro E hE hSE
    obtain ⟨hEV, hcard, hET⟩ := mem_missing.mp hE
    exact hET (hup hST hSE hEV hcard.le)

/-- The priority actual-trace / blocker-critical bridge, with the missing
family defined literally from the trace's top rank. -/
theorem trace_level_subset_beta {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hn : r * k ≤ n) (hm : NoMatching H k) :
    let V := initialSegment n (r * k - 1)
    let T := trace V H
    level T (r - 1) ⊆ beta V r k (missing V r T) := by
  have h := trace_feasible (by omega : 0 < r) hs hu hn hm
  exact level_subset_beta (by omega) (by omega) h.supported h.upClosed h.noMatching

end BlockerBridge

section LowerCompletion

variable {α : Type*} [DecidableEq α]

/-- The largest compatible rank `d` below a specified rank `e`: every
`e`-superset in the core must lie in `L`. -/
noncomputable def lowerRank (V : Finset α) (e d : ℕ) (L : Finset (Finset α)) :
    Finset (Finset α) := by
  classical
  exact (edges V d).filter (fun S => ∀ U ∈ edges V e, S ⊆ U → U ∈ L)

@[simp]
theorem mem_lowerRank {V S : Finset α} {e d : ℕ} {L : Finset (Finset α)} :
    S ∈ lowerRank V e d L ↔ S ⊆ V ∧ S.card = d ∧
      ∀ U ∈ edges V e, S ⊆ U → U ∈ L := by
  classical
  simp [lowerRank, Finset.mem_powersetCard, and_assoc]

theorem lowerRank_self {V : Finset α} {e : ℕ} {L : Finset (Finset α)}
    (hL : L ⊆ edges V e) : lowerRank V e e L = L := by
  ext S
  constructor
  · intro hS
    obtain ⟨hSV, hcard, hsup⟩ := mem_lowerRank.mp hS
    exact hsup S (Finset.mem_powersetCard.mpr ⟨hSV, hcard⟩) (Finset.Subset.refl _)
  · intro hS
    obtain ⟨hSV, hcard⟩ := Finset.mem_powersetCard.mp (hL hS)
    refine mem_lowerRank.mpr ⟨hSV, hcard, ?_⟩
    intro U hU hSU
    have hUcard := (Finset.mem_powersetCard.mp hU).2
    have heq : S = U := Finset.eq_of_subset_of_card_le hSU (by omega)
    exact heq ▸ hS

/-- Fill ranks `1,...,r-1` under `L`, while retaining exactly the prescribed
rank-`r` family `F`. Zero-weight ranks of an actual trace need not be realized
by ambient edges; this definition is an abstract finite completion. -/
noncomputable def completeRanks (V : Finset α) (r : ℕ)
    (F L : Finset (Finset α)) : Finset (Finset α) := by
  classical
  exact F ∪ V.powerset.filter (fun S => 0 < S.card ∧ S.card ≤ r - 1 ∧
    ∀ U ∈ edges V (r - 1), S ⊆ U → U ∈ L)

@[simp]
theorem mem_completeRanks {V S : Finset α} {r : ℕ} {F L : Finset (Finset α)} :
    S ∈ completeRanks V r F L ↔ S ∈ F ∨
      (S ⊆ V ∧ 0 < S.card ∧ S.card ≤ r - 1 ∧
        ∀ U ∈ edges V (r - 1), S ⊆ U → U ∈ L) := by
  classical
  simp [completeRanks]

theorem completeRanks_supported {V : Finset α} {r : ℕ}
    {F L : Finset (Finset α)} (hF : F ⊆ edges V r) :
    Supported V r (completeRanks V r F L) := by
  intro S hS
  rcases mem_completeRanks.mp hS with hS | ⟨hSV, _, hcard, _⟩
  · obtain ⟨hSV, hcard⟩ := Finset.mem_powersetCard.mp (hF hS)
    exact ⟨hSV, hcard.le⟩
  · exact ⟨hSV, hcard.trans (Nat.sub_le _ _)⟩

theorem completeRanks_empty_notMem {V : Finset α} {r : ℕ}
    {F L : Finset (Finset α)} (hr : 0 < r) (hF : F ⊆ edges V r) :
    ∅ ∉ completeRanks V r F L := by
  intro h0
  rcases mem_completeRanks.mp h0 with h0 | h0
  · have := (Finset.mem_powersetCard.mp (hF h0)).2
    simp only [Finset.card_empty] at this
    omega
  · simpa using h0.2.1

/-- Upper-shadow inclusion of the penultimate rank is precisely the additional
condition needed for up-closure of the full lower-rank completion. -/
theorem completeRanks_upClosed {V : Finset α} {r : ℕ}
    {F L : Finset (Finset α)} (hF : F ⊆ edges V r)
    (hupper : ∀ S ∈ L, ∀ U ∈ edges V r, S ⊆ U → U ∈ F) :
    UpClosed V r (completeRanks V r F L) := by
  intro S hS U hSU hUV hUcard
  rcases mem_completeRanks.mp hS with hSF | ⟨_, hSpos, hScard, hsup⟩
  · have hScard := (Finset.mem_powersetCard.mp (hF hSF)).2
    have heq : S = U := Finset.eq_of_subset_of_card_le hSU (by omega)
    exact mem_completeRanks.mpr (Or.inl (heq ▸ hSF))
  · by_cases hsmall : U.card ≤ r - 1
    · exact mem_completeRanks.mpr (Or.inr ⟨hUV,
        hSpos.trans_le (Finset.card_le_card hSU), hsmall,
        fun W hW hUW => hsup W hW (hSU.trans hUW)⟩)
    · have hUr : U.card = r := by omega
      obtain ⟨W, hSW, hWU, hWcard⟩ := Finset.exists_subsuperset_card_eq
        hSU hScard (by omega : r - 1 ≤ U.card)
      have hWL : W ∈ L := hsup W
        (Finset.mem_powersetCard.mpr ⟨hWU.trans hUV, hWcard⟩) hSW
      exact mem_completeRanks.mpr (Or.inl (hupper W hWL U
        (Finset.mem_powersetCard.mpr ⟨hUV, hUr⟩) hWU))

theorem completeRanks_level_top {V : Finset α} {r : ℕ}
    {F L : Finset (Finset α)} (hr : 0 < r) (hF : F ⊆ edges V r) :
    level (completeRanks V r F L) r = F := by
  ext S
  constructor
  · intro hS
    obtain ⟨hS, hcard⟩ := mem_level.mp hS
    rcases mem_completeRanks.mp hS with hSF | hlow
    · exact hSF
    · have := hlow.2.2.1
      omega
  · intro hSF
    exact mem_level.mpr ⟨mem_completeRanks.mpr (Or.inl hSF),
      (Finset.mem_powersetCard.mp (hF hSF)).2⟩

/-- Exact formula for every completed positive lower rank. -/
theorem completeRanks_level_lower {V : Finset α} {r d : ℕ}
    {F L : Finset (Finset α)} (hd : 0 < d) (hdr : d ≤ r - 1)
    (hF : F ⊆ edges V r) :
    level (completeRanks V r F L) d = lowerRank V (r - 1) d L := by
  ext S
  constructor
  · intro hS
    obtain ⟨hS, hcard⟩ := mem_level.mp hS
    rcases mem_completeRanks.mp hS with hSF | ⟨hSV, _, _, hsup⟩
    · have := (Finset.mem_powersetCard.mp (hF hSF)).2
      omega
    · exact mem_lowerRank.mpr ⟨hSV, hcard, hsup⟩
  · intro hS
    obtain ⟨hSV, hcard, hsup⟩ := mem_lowerRank.mp hS
    refine mem_level.mpr ⟨mem_completeRanks.mpr (Or.inr ⟨hSV, ?_, ?_, hsup⟩), hcard⟩
    · omega
    · omega

theorem completeRanks_level_penultimate {V : Finset α} {r : ℕ}
    {F L : Finset (Finset α)} (hr : 2 ≤ r)
    (hF : F ⊆ edges V r) (hL : L ⊆ edges V (r - 1)) :
    level (completeRanks V r F L) (r - 1) = L := by
  rw [completeRanks_level_lower (by omega) le_rfl hF, lowerRank_self hL]

/-- Up-closure forces the all-supersets condition at every lower rank. -/
theorem level_subset_lowerRank {V : Finset α} {r e d : ℕ} {T : Finset (Finset α)}
    (her : e ≤ r) (hT : Supported V r T) (hup : UpClosed V r T) :
    level T d ⊆ lowerRank V e d (level T e) := by
  intro S hS
  obtain ⟨hST, hcard⟩ := mem_level.mp hS
  refine mem_lowerRank.mpr ⟨(hT S hST).1, hcard, ?_⟩
  intro U hU hSU
  obtain ⟨hUV, hUcard⟩ := Finset.mem_powersetCard.mp hU
  exact mem_level.mpr ⟨hup hST hSU hUV (hUcard.le.trans her), hUcard⟩

omit [DecidableEq α] in
theorem level_uniform {V : Finset α} {r d : ℕ} {T : Finset (Finset α)}
    (hT : Supported V r T) : level T d ⊆ edges V d := by
  intro S hS
  obtain ⟨hST, hcard⟩ := mem_level.mp hS
  exact Finset.mem_powersetCard.mpr ⟨(hT S hST).1, hcard⟩

/-- Every feasible up-family lies in the completion of its own two top ranks. -/
theorem feasible_subset_completeRanks {V : Finset α} {r k : ℕ} {T : Finset (Finset α)}
    (hT : Feasible V r k T) :
    T ⊆ completeRanks V r (level T r) (level T (r - 1)) := by
  intro S hS
  obtain ⟨hSV, hcard⟩ := hT.supported S hS
  by_cases htop : S.card = r
  · exact mem_completeRanks.mpr (Or.inl (mem_level.mpr ⟨hS, htop⟩))
  · refine mem_completeRanks.mpr (Or.inr ⟨hSV, Finset.card_pos.mpr (hT.nonempty hS),
      by omega, ?_⟩)
    intro U hU hSU
    obtain ⟨hUV, hUcard⟩ := Finset.mem_powersetCard.mp hU
    exact mem_level.mpr ⟨hT.upClosed hS hSU hUV (by omega), hUcard⟩

/-- Filling all lower ranks compatible with the two fixed feasible top ranks
preserves feasibility, because it leaves exactly the balanced constraints. -/
theorem completeRanks_feasible_of_feasible {V : Finset α} {r k : ℕ}
    {T : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hT : Feasible V r k T) :
    Feasible V r k (completeRanks V r (level T r) (level T (r - 1))) := by
  have hF : level T r ⊆ edges V r := level_uniform hT.supported
  have hL : level T (r - 1) ⊆ edges V (r - 1) := level_uniform hT.supported
  have hsup := completeRanks_supported (L := level T (r - 1)) hF
  have hup : UpClosed V r (completeRanks V r (level T r) (level T (r - 1))) := by
    apply completeRanks_upClosed hF
    intro S hS U hU hSU
    obtain ⟨hUV, hUcard⟩ := Finset.mem_powersetCard.mp hU
    exact mem_level.mpr ⟨hT.upClosed (mem_level.mp hS).1 hSU hUV hUcard.le, hUcard⟩
  refine ⟨hsup, completeRanks_empty_notMem (by omega) hF, hup, ?_⟩
  apply (noMatching_iff_no_balancedPartition hr hk hV hsup hup).mpr
  rintro ⟨S, hS, hSV, M, hM⟩
  rw [completeRanks_level_penultimate hr hF hL] at hS
  rw [completeRanks_level_top (by omega) hF] at hM
  exact hT.noMatching (hasMatching_of_balancedPartition (by omega) (by omega)
    ⟨S, hS, hSV, M, hM⟩)

/-- Thus the completion is the greatest feasible family at the two prescribed
top ranks, not just a collection of individually addable small sets. -/
theorem completeRanks_maximal {V : Finset α} {r k : ℕ} {T U : Finset (Finset α)}
    (hU : Feasible V r k U) (htop : level U r = level T r)
    (hpen : level U (r - 1) = level T (r - 1)) :
    U ⊆ completeRanks V r (level T r) (level T (r - 1)) := by
  simpa only [htop, hpen] using feasible_subset_completeRanks hU

end LowerCompletion

section FixedTopCompletion

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Passing to a subfamily cannot create a matching. -/
theorem noMatching_mono {A B : Finset (Finset α)} {k : ℕ}
    (hAB : A ⊆ B) (hm : NoMatching B k) : NoMatching A k := by
  rintro ⟨M, hM, hcard, hd⟩
  exact hm ⟨M, hM.trans hAB, hcard, hd⟩

theorem beta_uniform (V : Finset α) (r k : ℕ) (D : Finset (Finset α)) :
    beta V r k D ⊆ edges V (r - 1) := by
  intro S hS
  obtain ⟨hSV, hcard, _⟩ := mem_blocked.mp (mem_beta.mp hS).1
  exact Finset.mem_powersetCard.mpr ⟨hSV, hcard⟩

/-- All `r`-extensions of an actual root are allowed. -/
theorem beta_upper_shadow {V S U : Finset α} {r k : ℕ} {D : Finset (Finset α)}
    (hS : S ∈ beta V r k D) (hU : U ∈ edges V r) (hSU : S ⊆ U) :
    U ∈ allowed V r D := by
  obtain ⟨hUV, hcard⟩ := Finset.mem_powersetCard.mp hU
  exact mem_allowed.mpr ⟨hUV, hcard, fun hUD => (mem_beta.mp hS).2 U hUD hSU⟩

/-- Every subfamily of the actual boundary is simultaneously feasible as the
penultimate rank. Lower completion preserves feasibility inside the exact
`r*k-1` vertex budget. No compression hypothesis on `D` is needed. -/
theorem completeRanks_feasible_of_subset_beta {V : Finset α} {r k : ℕ}
    {D L : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hL : L ⊆ beta V r k D) :
    Feasible V r k (completeRanks V r (allowed V r D) L) := by
  have hF : allowed V r D ⊆ edges V r := Finset.sdiff_subset
  have hLe : L ⊆ edges V (r - 1) := hL.trans (beta_uniform V r k D)
  have hsup := completeRanks_supported (L := L) hF
  have hup : UpClosed V r (completeRanks V r (allowed V r D) L) := by
    apply completeRanks_upClosed hF
    exact fun _ hS _ hU hSU => beta_upper_shadow (hL hS) hU hSU
  refine ⟨hsup, completeRanks_empty_notMem (by omega) hF, hup, ?_⟩
  apply (noMatching_iff_no_balancedPartition hr hk hV hsup hup).mpr
  rintro ⟨S, hS, _, M, hM⟩
  rw [completeRanks_level_penultimate hr hF hLe] at hS
  rw [completeRanks_level_top (by omega) hF] at hM
  exact (mem_blocked.mp (mem_beta.mp (hL hS)).1).2.2 ⟨M, hM⟩

/-- The canonical greatest feasible completion at a fixed missing top rank. -/
noncomputable def fixedTopCompletion (V : Finset α) (r k : ℕ)
    (D : Finset (Finset α)) : Finset (Finset α) :=
  completeRanks V r (allowed V r D) (beta V r k D)

theorem fixedTopCompletion_feasible {V : Finset α} {r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hV : V.card = r * k - 1) (D : Finset (Finset α)) :
    Feasible V r k (fixedTopCompletion V r k D) :=
  completeRanks_feasible_of_subset_beta hr hk hV (Finset.Subset.refl _)

theorem fixedTopCompletion_level_top {V : Finset α} {r k : ℕ}
    (hr : 0 < r) (D : Finset (Finset α)) :
    level (fixedTopCompletion V r k D) r = allowed V r D :=
  completeRanks_level_top hr Finset.sdiff_subset

theorem fixedTopCompletion_level_penultimate {V : Finset α} {r k : ℕ}
    (hr : 2 ≤ r) (D : Finset (Finset α)) :
    level (fixedTopCompletion V r k D) (r - 1) = beta V r k D :=
  completeRanks_level_penultimate hr Finset.sdiff_subset (beta_uniform V r k D)

/-- In particular the actual boundary itself has no `k` disjoint `(r-1)`-sets.
This does not follow from separate individual-root tests; it follows from the
simultaneous completion and the exact balanced-partition criterion. -/
theorem beta_noMatching {V : Finset α} {r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hV : V.card = r * k - 1) (D : Finset (Finset α)) :
    NoMatching (beta V r k D) k := by
  apply noMatching_mono (B := fixedTopCompletion V r k D) ?_
    (fixedTopCompletion_feasible hr hk hV D).noMatching
  rw [← fixedTopCompletion_level_penultimate hr D]
  exact level_subset _ _

/-- Exact lower-rank membership in the greatest fixed-top completion. -/
theorem fixedTopCompletion_level_lower {V : Finset α} {r k d : ℕ}
    (hd : 0 < d) (hdr : d ≤ r - 1) (D : Finset (Finset α)) :
    level (fixedTopCompletion V r k D) d = lowerRank V (r - 1) d (beta V r k D) :=
  completeRanks_level_lower hd hdr Finset.sdiff_subset

/-- The top-rank equation is equivalent to having the specified missing family,
provided that `D` consists of core `r`-edges. -/
theorem missing_eq_of_level_eq_allowed {V : Finset α} {r : ℕ}
    {D T : Finset (Finset α)} (hD : D ⊆ edges V r)
    (htop : level T r = allowed V r D) : missing V r T = D := by
  classical
  ext E
  constructor
  · intro hE
    obtain ⟨hEV, hcard, hET⟩ := mem_missing.mp hE
    by_contra hED
    have hallow := mem_allowed.mpr ⟨hEV, hcard, hED⟩
    rw [← htop] at hallow
    exact hET (mem_level.mp hallow).1
  · intro hED
    obtain ⟨hEV, hcard⟩ := Finset.mem_powersetCard.mp (hD hED)
    refine mem_missing.mpr ⟨hEV, hcard, ?_⟩
    intro hET
    have hlevel := mem_level.mpr ⟨hET, hcard⟩
    rw [htop] at hlevel
    exact (mem_allowed.mp hlevel).2.2 hED

theorem fixedTopCompletion_missing {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 0 < r) (hD : D ⊆ edges V r) :
    missing V r (fixedTopCompletion V r k D) = D :=
  missing_eq_of_level_eq_allowed hD (fixedTopCompletion_level_top hr D)

/-- Forward bridge with an externally specified top complement. -/
theorem level_subset_beta_of_top {V : Finset α} {r k : ℕ} {D T : Finset (Finset α)}
    (hr : 0 < r) (hk : 0 < k) (hD : D ⊆ edges V r)
    (hT : Feasible V r k T) (htop : level T r = allowed V r D) :
    level T (r - 1) ⊆ beta V r k D := by
  rw [← missing_eq_of_level_eq_allowed hD htop]
  exact level_subset_beta hr hk hT.supported hT.upClosed hT.noMatching

/-- Every feasible family with this fixed top rank is contained in the single
canonical completion, in every rank at once. -/
theorem feasible_subset_fixedTopCompletion {V : Finset α} {r k : ℕ}
    {D T : Finset (Finset α)} (hr : 0 < r) (hk : 0 < k)
    (hD : D ⊆ edges V r) (hT : Feasible V r k T)
    (htop : level T r = allowed V r D) : T ⊆ fixedTopCompletion V r k D := by
  intro S hS
  obtain ⟨hSV, hScard⟩ := hT.supported S hS
  by_cases hSr : S.card = r
  · apply mem_completeRanks.mpr
    left
    rw [← htop]
    exact mem_level.mpr ⟨hS, hSr⟩
  · apply mem_completeRanks.mpr
    right
    refine ⟨hSV, Finset.card_pos.mpr (hT.nonempty hS), by omega, ?_⟩
    intro U hU hSU
    obtain ⟨hUV, hUcard⟩ := Finset.mem_powersetCard.mp hU
    apply level_subset_beta_of_top hr hk hD hT htop
    exact mem_level.mpr ⟨hT.upClosed hS hSU hUV (by omega), hUcard⟩

/-- Exact fixed-top optimum, as a greatest-family theorem. Feasibility is
absorbed into the actual boundary; there are no further constraints on the
uniform missing family `D`. -/
theorem fixedTopCompletion_greatest {V : Finset α} {r k : ℕ}
    {D : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hD : D ⊆ edges V r) :
    Feasible V r k (fixedTopCompletion V r k D) ∧
      missing V r (fixedTopCompletion V r k D) = D ∧
      level (fixedTopCompletion V r k D) (r - 1) = beta V r k D ∧
      ∀ T, Feasible V r k T → level T r = allowed V r D →
        T ⊆ fixedTopCompletion V r k D :=
  ⟨fixedTopCompletion_feasible hr hk hV D, fixedTopCompletion_missing (by omega) hD,
    fixedTopCompletion_level_penultimate hr D,
    fun _ hT htop => feasible_subset_fixedTopCompletion (by omega) (by omega) hD hT htop⟩

/-- Exact characterization of all feasible penultimate ranks at a fixed top
rank. Thus `beta(D)` is the largest, and all its subfamilies are feasible too. -/
theorem feasible_penultimate_iff_subset_beta {V : Finset α} {r k : ℕ}
    {D L : Finset (Finset α)} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hV : V.card = r * k - 1) (hD : D ⊆ edges V r) :
    (∃ T, Feasible V r k T ∧ level T r = allowed V r D ∧ level T (r - 1) = L) ↔
      L ⊆ beta V r k D := by
  constructor
  · rintro ⟨T, hT, htop, hpen⟩
    rw [← hpen]
    exact level_subset_beta_of_top (by omega) (by omega) hD hT htop
  · intro hL
    refine ⟨completeRanks V r (allowed V r D) L,
      completeRanks_feasible_of_subset_beta hr hk hV hL,
      completeRanks_level_top (by omega) Finset.sdiff_subset, ?_⟩
    exact completeRanks_level_penultimate hr Finset.sdiff_subset
      (hL.trans (beta_uniform V r k D))

/-- The whole actual trace embeds into the greatest completion at its literal
missing top rank; in particular all lower layers obey the all-supersets test. -/
theorem trace_subset_fixedTopCompletion {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hs : Shifted H)
    (hu : (H : Set (Finset (Fin n))).Sized r) (hn : r * k ≤ n) (hm : NoMatching H k) :
    let V := initialSegment n (r * k - 1)
    let T := trace V H
    T ⊆ fixedTopCompletion V r k (missing V r T) := by
  have hT := trace_feasible (by omega : 0 < r) hs hu hn hm
  exact feasible_subset_fixedTopCompletion (by omega) (by omega) (missing_uniform _ _ _)
    hT (allowed_missing_eq_level hT.supported).symm

end FixedTopCompletion

section ShadowIdentity

variable {α : Type*} [DecidableEq α]

/-- The ordinary lower `d`-shadow, defined by literal containment. No extremal
shadow inequality is used in this module. -/
def lowerShadow (U : Finset (Finset α)) (d : ℕ) : Finset (Finset α) :=
  U.biUnion (fun E => E.powersetCard d)

@[simp]
theorem mem_lowerShadow {U : Finset (Finset α)} {d : ℕ} {S : Finset α} :
    S ∈ lowerShadow U d ↔ ∃ E ∈ U, S ⊆ E ∧ S.card = d := by
  simp [lowerShadow, Finset.mem_powersetCard]

theorem lowerShadow_uniform {V : Finset α} {e d : ℕ} {U : Finset (Finset α)}
    (hU : U ⊆ edges V e) : lowerShadow U d ⊆ edges V d := by
  intro S hS
  obtain ⟨E, hE, hSE, hcard⟩ := mem_lowerShadow.mp hS
  exact Finset.mem_powersetCard.mpr
    ⟨hSE.trans (Finset.mem_powersetCard.mp (hU hE)).1, hcard⟩

/-- Exact complement-of-shadow identity for the maximal lower rank. -/
theorem lowerRank_eq_compl_shadow (V : Finset α) (e d : ℕ) (L : Finset (Finset α)) :
    lowerRank V e d L = edges V d \ lowerShadow (edges V e \ L) d := by
  classical
  ext S
  constructor
  · intro hS
    obtain ⟨hSV, hcard, hsup⟩ := mem_lowerRank.mp hS
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSV, hcard⟩, ?_⟩
    intro hshadow
    obtain ⟨E, hE, hSE, _⟩ := mem_lowerShadow.mp hshadow
    obtain ⟨hEV, hEL⟩ := Finset.mem_sdiff.mp hE
    exact hEL (hsup E hEV hSE)
  · intro hS
    obtain ⟨hSedge, hnot⟩ := Finset.mem_sdiff.mp hS
    obtain ⟨hSV, hcard⟩ := Finset.mem_powersetCard.mp hSedge
    refine mem_lowerRank.mpr ⟨hSV, hcard, ?_⟩
    intro E hE hSE
    by_contra hEL
    exact hnot (mem_lowerShadow.mpr ⟨E, Finset.mem_sdiff.mpr ⟨hE, hEL⟩, hSE, hcard⟩)

/-- Exact counting of the complement; no Kruskal--Katona assumption is needed. -/
theorem card_lowerRank (V : Finset α) (e d : ℕ) (L : Finset (Finset α)) :
    (lowerRank V e d L).card =
      V.card.choose d - (lowerShadow (edges V e \ L) d).card := by
  rw [lowerRank_eq_compl_shadow,
    Finset.card_sdiff_of_subset (lowerShadow_uniform Finset.sdiff_subset)]
  simp only [edges, Finset.card_powersetCard]

/-- The exact lower-layer profile at a fixed top rank, in shadow-complement
form. It is a structural identity, not a sharp numerical shadow estimate. -/
theorem fixedTopCompletion_lower_card {V : Finset α} {r k d : ℕ}
    (hd : 0 < d) (hdr : d ≤ r - 1) (D : Finset (Finset α)) :
    (level (fixedTopCompletion V r k D) d).card = V.card.choose d -
      (lowerShadow (edges V (r - 1) \ beta V r k D) d).card := by
  rw [fixedTopCompletion_level_lower hd hdr D, card_lowerRank]

end ShadowIdentity

section ReductionSummary

/-- The complete finite structural reduction for the actual shifted trace in
the requested parameter range. The core has exactly `r*k-1` vertices, the trace
is a feasible up-family, and its penultimate rank lies in an actual boundary
which itself has no `k`-matching. All ranks of the trace lie in the greatest
fixed-top completion. -/
theorem shifted_trace_reduction {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k ≤ n)
    (hs : Shifted H) (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    let V := initialSegment n (r * k - 1)
    let T := trace V H
    let D := missing V r T
    V.card = r * k - 1 ∧ Feasible V r k T ∧ D ⊆ edges V r ∧
      allowed V r D = level T r ∧ level T (r - 1) ⊆ beta V r k D ∧
      NoMatching (beta V r k D) k ∧ T ⊆ fixedTopCompletion V r k D := by
  have hV : (initialSegment n (r * k - 1)).card = r * k - 1 :=
    card_initialSegment ((Nat.sub_le _ _).trans hn)
  have hT := trace_feasible (by omega : 0 < r) hs hu hn hm
  exact ⟨hV, hT, missing_uniform _ _ _, allowed_missing_eq_level hT.supported,
    trace_level_subset_beta hr hk hs hu hn hm, beta_noMatching hr hk hV _,
    trace_subset_fixedTopCompletion hr hk hs hu hn hm⟩

/-- An actual trace can therefore be passed to the verified critical-support
reduction while retaining its whole penultimate layer. The recomputed actual
boundary at the smaller support still has no `k`-matching. No preservation of
order compression is asserted by this unrestricted reduction. -/
theorem trace_critical_reduction {n r k : ℕ} {H : Finset (Finset (Fin n))}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r * k ≤ n)
    (hs : Shifted H) (hu : (H : Set (Finset (Fin n))).Sized r) (hm : NoMatching H k) :
    let V := initialSegment n (r * k - 1)
    let T := trace V H
    ∃ K, K ⊆ missing V r T ∧ FullyCritical V r k K ∧
      level T (r - 1) ⊆ beta V r k K ∧ blocked V r k K = beta V r k K ∧
      NoMatching (beta V r k K) k := by
  obtain ⟨hV, _, hD, _, hroot, _, _⟩ := shifted_trace_reduction hr hk hn hs hu hm
  obtain ⟨K, hKD, hpres, hcrit, heq⟩ :=
    exists_critical_reduction (by omega : 0 < r) hk hD
  exact ⟨K, hKD, hcrit, hroot.trans hpres, heq, beta_noMatching hr hk hV K⟩

end ReductionSummary

end Erdos1020.TraceReduction
