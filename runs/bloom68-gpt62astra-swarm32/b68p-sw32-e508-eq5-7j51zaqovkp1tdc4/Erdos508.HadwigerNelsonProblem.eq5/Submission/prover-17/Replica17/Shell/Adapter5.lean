import Submission.Replica17.Shell.Dyad5
import Submission.Replica17.Shell.Triple5
import Submission.Replica17.Shell.Separation19
import Submission.Replica17.Shell.Gate32
import Submission.Replica17.Shell.Forest22

/-! # Five-hue exact-dyad links

`of_dense_open` consumes the open-family output of regularization plus total
disconnectedness of the individual closed triple intersections. There are no
shell-rank or saturation assumptions in `Pure`. The independent handoff
`cyclic_regular` takes precisely the remaining geometric hypotheses; its
non-square test is only at rank **exactly** four.
-/
namespace Topo5
open Set Filter Topology Metric SimpleGraph
open scoped Function

abbrev Hue := Fin 5
abbrev K (O : Hue → Set ℂ) (i : Hue) := closure (O i)
abbrev T (O : Hue → Set ℂ) := Dyad5.triple (K O)
noncomputable abbrev Gamma (O : Hue → Set ℂ) := Dyad5.Gamma (K O)

noncomputable def I (O : Hue → Set ℂ) (p : ℂ) : Finset Hue := by
  classical exact Finset.univ.filter fun i => p ∈ K O i

abbrev Covers (O : Hue → Set ℂ) := ∀ p, ∃ i, p ∈ K O i
abbrev Independent (O : Hue → Set ℂ) := ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1
abbrev TripleTD (O : Hue → Set ℂ) := ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
  IsTotallyDisconnected (K O a ∩ K O b ∩ K O c)

variable {O : Hue → Set ℂ}

@[simp] theorem mem_I {i : Hue} {p : ℂ} : i ∈ I O p ↔ p ∈ K O i := by
  classical simp [I]

theorem T_eq_card (O : Hue → Set ℂ) : T O = {p | 3 ≤ (I O p).card} := by
  classical exact Triple5.tripleSet_eq_card (K O)

theorem covers_of_dense (hd : Dense (⋃ i, O i)) : Covers O := by
  intro p
  simpa only [closure_iUnion_of_finite, Set.mem_iUnion] using (hd p : p ∈ closure (⋃ i, O i))

/-- With an exact pair at `q` there is a *plane-open* neighborhood without
outsider supports; the finite closed cover also puts that neighborhood inside
the closed union. In fact only the upper bound on the palette at `q` is used. -/
theorem two_support_nhds (hc : Covers O) {q : ℂ} {a b : Hue}
    (honly : ∀ k, q ∈ K O k → k = a ∨ k = b) :
    ∃ U : Set ℂ, IsOpen U ∧ q ∈ U ∧
      (∀ z ∈ U, ∀ k, z ∈ K O k → k = a ∨ k = b) ∧ U ⊆ K O a ∪ K O b := by
  have ev : ∀ᶠ z in 𝓝 q, ∀ k, z ∈ K O k → k = a ∨ k = b :=
    (Dyad5.active_usc (K O) (fun _ => isClosed_closure) q).mono
      (fun _ h k hk => honly k (h k hk))
  obtain ⟨U, hU, ho, hq⟩ := _root_.mem_nhds_iff.mp ev
  refine ⟨U, ho, hq, fun _ hz => hU hz, ?_⟩
  intro z hz
  obtain ⟨k, hk⟩ := hc z
  rcases hU hz k hk with rfl | rfl
  · exact Or.inl hk
  · exact Or.inr hk

theorem interior_of_only (hc : Covers O) {q : ℂ} {a b : Hue}
    (honly : ∀ k, q ∈ K O k → k = a ∨ k = b) : q ∈ interior (K O a ∪ K O b) := by
  obtain ⟨_, ho, hq, _, hs⟩ := two_support_nhds hc honly
  exact ho.subset_interior_iff.mpr hs hq

/-- The center gate needs a *closure of an intersection*, not just two
memberships in closed supports. Transfer the whole exact dyad before closing. -/
theorem exactPair_subset_gate (hc : Covers O) (a b : Hue) :
    Dyad5.exactPair (K O) a b ⊆ (K O a ∩ K O b) ∩ interior (K O a ∪ K O b) :=
  fun _ h => ⟨⟨h.1, h.2.1⟩, interior_of_only hc h.2.2⟩

theorem tt_nonedge_of_interior (ho : ∀ i, IsOpen (O i)) (hind : Independent O) (hc : Covers O)
    {p q : ℂ} {a b : Hue} (hd : dist p q = 1) (hq : q ∈ interior (K O a ∪ K O b)) :
    ¬(Gamma O p).Adj a b := fun e =>
  Gate32.closed_dyad_exclusion (O a) (O b) (ho a) (ho b) (hind a) (hind b)
    (closure_mono (exactPair_subset_gate hc a b) e.2) hq hd

theorem tt_nonedge (ho : ∀ i, IsOpen (O i)) (hind : Independent O) (hc : Covers O)
    {p q : ℂ} {a b : Hue} (hd : dist p q = 1) (hq : q ∈ Dyad5.exactPair (K O) a b) :
    ¬(Gamma O p).Adj a b :=
  tt_nonedge_of_interior ho hind hc hd (interior_of_only hc hq.2.2)

theorem exactPair_iff_I {q : ℂ} {a b : Hue} :
    q ∈ Dyad5.exactPair (K O) a b ↔ I O q = {a, b} := by
  constructor
  · intro h
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_I]
    exact ⟨h.2.2 k, fun e => e.elim (fun hk => hk ▸ h.1) (fun hk => hk ▸ h.2.1)⟩
  · intro he
    have hh (k : Hue) : q ∈ K O k ↔ k = a ∨ k = b := by
      rw [← mem_I, he, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨(hh a).mpr (.inl rfl), (hh b).mpr (.inr rfl), fun k => (hh k).mp⟩

/-- Finset/`Circle` form for the stable-shell API. Stability (and even `a ≠ b`)
is unnecessary once the list at the actual shell point is known to be `{a,b}`. -/
theorem shell_tt_nonedge (ho : ∀ i, IsOpen (O i)) (hind : Independent O) (hc : Covers O)
    (p : ℂ) (u : Circle) {a b : Hue} (hq : I O (p + (u : ℂ)) = {a, b}) :
    ¬(Gamma O p).Adj a b :=
  tt_nonedge ho hind hc (by simp [dist_eq_norm, Circle.norm_coe] : dist p (p + (u : ℂ)) = 1) (exactPair_iff_I.mpr hq)

/-- Outputs that are already available *before* the rank and saturation theorems. -/
structure Pure (O : Hue → Set ℂ) : Prop where
  cover : Covers O
  triple_closed : IsClosed (T O)
  triple_td : IsTotallyDisconnected (T O)
  reaches : ∀ p {a b}, p ∈ K O a → p ∈ K O b → (Gamma O p).Reachable a b
  usc : ∀ p, ∀ᶠ q in 𝓝 p, I O q ⊆ I O p ∧ Gamma O q ≤ Gamma O p
  tt : ∀ {p q : ℂ} {a b : Hue}, dist p q = 1 → q ∈ Dyad5.exactPair (K O) a b →
    ¬(Gamma O p).Adj a b

/-- The closed-cover input form (e.g. a shell cover with a `cov` field). -/
theorem of_cover (O : Hue → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hc : Covers O)
    (hdis : Pairwise (Disjoint on O)) (hind : Independent O) (h3 : TripleTD O) : Pure O := by
  obtain ⟨hTc, hTd⟩ := Triple5.triple_closed_td (K O) (fun _ => isClosed_closure) h3
  refine ⟨hc, hTc, hTd, ?_, ?_, fun hd hq => tt_nonedge ho hind hc hd hq⟩
  · intro p a b ha hb
    exact Dyad5.dense_link_reaches O ho hdis hc p
      (fun r _ => Separation19.ball_sdiff_preconnected hTc hTd p r) ha hb
  · intro p
    filter_upwards [Dyad5.gamma_usc (K O) (fun _ => isClosed_closure) p] with q hq
    exact ⟨fun i hi => mem_I.mpr (hq.1 i (mem_I.mp hi)), hq.2⟩

/-- Top-level adapter: the open/disjoint/proper/dense-union regularization
output and p28's individual triple-intersection result, with no intermediate
separation, link, gate, rank or saturation hypotheses. -/
theorem of_dense_open (O : Hue → Set ℂ) (ho : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hdis : Pairwise (Disjoint on O)) (hind : Independent O) (h3 : TripleTD O) : Pure O :=
  of_cover O ho (covers_of_dense hd) hdis hind h3

theorem Pure.ball_sdiff_preconnected (D : Pure O) (p : ℂ) (r : ℝ) :
    IsPreconnected (ball p r \ T O) :=
  Separation19.ball_sdiff_preconnected D.triple_closed D.triple_td p r

/-- The induced graph, not the whole graph with inactive isolated vertices. -/
theorem Pure.active_connected (D : Pure O) (p : ℂ) :
    ((Gamma O p).induce {i | p ∈ K O i}).Connected :=
  Dyad5.active_induce_connected (K O) (fun _ => isClosed_closure) p (D.cover p)
    (fun _ _ => D.reaches p)

theorem Pure.full_connected (D : Pure O) (p : ℂ) (h : I O p = Finset.univ) :
    (Gamma O p).Connected := by
  apply Dyad5.connected_of_active_all (K O) p _ _ (fun _ _ => D.reaches p)
  intro i
  apply mem_I.mp
  rw [h]
  exact Finset.mem_univ _

theorem Pure.shell_tt_nonedge (D : Pure O) (p : ℂ) (u : Circle) {a b : Hue}
    (h : I O (p + (u : ℂ)) = {a, b}) : ¬(Gamma O p).Adj a b :=
  D.tt (by simp [dist_eq_norm, Circle.norm_coe] : dist p (p + (u : ℂ)) = 1) (exactPair_iff_I.mpr h)

/-- Closed edge and vertex domains and the active-endpoint property needed by Forest22. -/
theorem edge_closed (O : Hue → Set ℂ) (a b : Hue) : IsClosed {p | (Gamma O p).Adj a b} := by
  by_cases h : a = b
  · subst b; simp
  · change IsClosed {p | a ≠ b ∧ p ∈ closure (Dyad5.exactPair (K O) a b)}
    simp [h]

theorem vertex_closed (O : Hue → Set ℂ) (a : Hue) : IsClosed {p | a ∈ I O p} := by
  simpa only [mem_I, Set.ofPred_mem_eq] using (isClosed_closure : IsClosed (K O a))

theorem endpoint_active {p : ℂ} {a b : Hue} (h : (Gamma O p).Adj a b) : a ∈ I O p :=
  mem_I.mpr (Dyad5.gamma_active (fun _ => isClosed_closure) h).1

/-- Below full rank, a square with active endpoints has rank exactly four. -/
theorem rank4_of_square {p : ℂ} (hne : I O p ≠ Finset.univ) (hsq : Forest22.Sq (Gamma O p)) :
    (I O p).card = 4 := by
  obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hsq
  have hlo : 3 < (I O p).card := Finset.three_lt_card_iff.mpr
    ⟨a, b, c, d, endpoint_active hab, endpoint_active hbc, endpoint_active hcd, endpoint_active hda,
      hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne⟩
  have hhi : (I O p).card < 5 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  omega

/-- Closed, discrete cyclic locus for the true dyad graph. No separation/closedness/USC
hypotheses are left to the caller; `sat` is hue-first as in Forest22. -/
theorem cyclic_regular (O : Hue → Set ℂ) (sat : Hue → ℂ → Prop)
    (h5 : ∀ p, I O p = Finset.univ → (Gamma O p).IsAcyclic)
    (h4 : ∀ p, (I O p).card = 4 → ¬Forest22.Sq (Gamma O p))
    (htri : ∀ p, Forest22.Tri (Gamma O p) → ∀ i ∉ I O p, sat i p)
    (hiso : ∀ p i, sat i p → ∀ᶠ q in 𝓝 p, sat i q → q = p) :
    IsClosed (Forest22.cyclic (Gamma O)) ∧ IsDiscrete (Forest22.cyclic (Gamma O)) :=
  Forest22.cyclic_regular (Gamma O) (I O) sat (edge_closed O) (vertex_closed O)
    (fun _ _ _ e => endpoint_active e) h5
    (fun p hn sq => h4 p (rank4_of_square hn sq) sq) htri hiso

end Topo5
