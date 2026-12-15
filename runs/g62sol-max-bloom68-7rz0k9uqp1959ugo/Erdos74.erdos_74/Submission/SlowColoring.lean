import FormalConjecturesUtil

/-!
# A slowly growing local edge-deletion bound that forces four colors

We choose `slow` so that a finite sample of short walks from a core of at most
`k + 1` vertices can be made bipartite by deleting edges with at most `k`
endpoints. The sample retains the parity constraints of all the short walks
between core vertices that survive these deletions.

For a graph already bipartite off the core, we find a region containing the core
whose boundary is far from the deletion endpoints. Inside the region the
deletion endpoints form a new, smaller core. We induct on the size of the core,
using two disjoint pairs of colors and prescribing which pair is used far from
the core. Compactness then gives the four-color bound from the finite case.
-/

open Filter SimpleGraph

namespace Erdos74.SlowColoring

universe u
variable {V : Type u}

/-- The induced graph on `W`, with vertices outside `W` kept as isolated vertices. -/
def restrict (G : SimpleGraph V) (W : Set V) : SimpleGraph V :=
  ((⊤ : G.Subgraph).induce W).spanningCoe

@[simp] theorem restrict_adj {G : SimpleGraph V} {W : Set V} {x y : V} :
    (restrict G W).Adj x y ↔ x ∈ W ∧ y ∈ W ∧ G.Adj x y := Iff.rfl

theorem restrict_le (G : SimpleGraph V) (W : Set V) : restrict G W ≤ G :=
  fun _ _ h ↦ (restrict_adj.mp h).2.2

def ProperOn {α : Type*} (G : SimpleGraph V) (W : Set V) (c : V → α) : Prop :=
  ∀ ⦃x y⦄, x ∈ W → y ∈ W → G.Adj x y → c x ≠ c y

/-- Every finite induced graph admits a two-coloring after at most `f` deletions.
The deletion set may include nonedges, which allows restriction to any subgraph. -/
def Local (f : ℕ → ℕ) (G : SimpleGraph V) : Prop :=
  ∀ W : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f W.card ∧
    (∀ e ∈ E, ∀ x ∈ e, x ∈ W) ∧
    ∃ c : V → ZMod 2, ProperOn (G.deleteEdges (E : Set (Sym2 V))) (W : Set V) c

theorem Local.mono {f : ℕ → ℕ} {G H : SimpleGraph V} (hl : Local f G) (h : H ≤ G) :
    Local f H := by
  intro W
  obtain ⟨E, hc, hEnd, c, hc'⟩ := hl W
  refine ⟨E, hc, hEnd, c, ?_⟩
  intro x y hx hy hadj
  exact hc' hx hy (deleteEdges_adj.mpr ⟨h (deleteEdges_adj.mp hadj).1, (deleteEdges_adj.mp hadj).2⟩)

/-- The radius-`r` neighborhood of the set `S`, expressed in terms of walks. -/
def near (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {x | ∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r}

theorem subset_near (G : SimpleGraph V) (S : Set V) (r : ℕ) : S ⊆ near G S r :=
  fun x hx ↦ ⟨x, hx, Walk.nil, Nat.zero_le _⟩

theorem near_mono {G H : SimpleGraph V} {S T : Set V} {r k : ℕ}
    (h : G ≤ H) (hST : S ⊆ T) (hr : r ≤ k) : near G S r ⊆ near H T k := by
  rintro x ⟨a, ha, p, hp⟩
  refine ⟨a, hST ha, p.mapLe h, ?_⟩
  simpa only [Walk.length_mapLe] using hp.trans hr

theorem near_add {G : SimpleGraph V} {S : Set V} {k r : ℕ} {x y : V}
    (hx : x ∈ near G S k) (p : G.Walk x y) (hp : p.length ≤ r) :
    y ∈ near G S (k + r) := by
  obtain ⟨a, ha, q, hq⟩ := hx
  exact ⟨a, ha, q.append p, by rw [Walk.length_append]; omega⟩

def legLength (d s : ℕ) : ℕ := 2 * (d + s * (2 * d + 2)) + 1

/-- Radius beyond which a single prescribed pair of colors suffices. -/
def collar : ℕ → ℕ
  | 0 => 0
  | k + 1 => let d := collar k + 1; legLength d (k + 1) + d

/-- Vertex bound on the sample for a core of size at most `k + 1`. -/
def cap (k : ℕ) : ℕ :=
  let L := legLength (collar k + 1) (k + 1)
  (k + 1) + (k + 1) * (k + 1) * 2 * (L + 1) ^ (k + 1)

lemma le_cap (k : ℕ) : k + 1 ≤ cap k := Nat.le_add_right _ _

lemma cap_exists (n : ℕ) : ∃ k, n ≤ cap k := ⟨n, by have := le_cap n; omega⟩

/-- Invert the bounds `cap` and divide by two to bound the number of endpoints
of the deleted edges. -/
def slow (n : ℕ) : ℕ := Nat.find (cap_exists n) / 2

lemma slow_bound {k n : ℕ} (hn : n ≤ cap k) : 2 * slow n ≤ k := by
  have h := Nat.find_min' (cap_exists n) hn
  unfold slow
  omega

lemma slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop.2 fun k ↦ ?_
  let N : ℕ := (Finset.range (2 * k)).sup cap
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have h : n ≤ cap (Nat.find (cap_exists n)) := Nat.find_spec (cap_exists n)
  have hb : 2 * k ≤ Nat.find (cap_exists n) := by
    by_contra! hh
    have hm : cap (Nat.find (cap_exists n)) ≤ N := Finset.le_sup (Finset.mem_range.mpr hh)
    omega
  unfold slow
  omega

/-- From candidates using at most `L` edges, keep a bounded subfamily that
preserves the existence of a candidate avoiding any set of at most `k` edges. -/
theorem sampleFinsets {A X : Type*} (ed : X → Finset A) (L k : ℕ) (P : X → Prop)
    (hP : ∀ x, P x → (ed x).card ≤ L) :
    ∃ R : Finset X, (∀ x ∈ R, P x) ∧ R.card ≤ (L + 1) ^ k ∧
      ∀ E : Finset A, E.card ≤ k → (∃ x, P x ∧ Disjoint (ed x) E) →
        ∃ x ∈ R, Disjoint (ed x) E := by
  classical
  induction k generalizing P with
  | zero =>
    by_cases h : ∃ x, P x
    · obtain ⟨x, hx⟩ := h
      refine ⟨{x}, by simpa, by simp, ?_⟩
      intro E hE _
      have he : E = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨x, by simp, by simp [he]⟩
    · refine ⟨∅, by simp, by simp, ?_⟩
      rintro E hE ⟨x, hx, _⟩
      exact (h ⟨x, hx⟩).elim
  | succ k ih =>
    by_cases h : ∃ x, P x
    · obtain ⟨x, hx⟩ := h
      have H (a : A) := ih (fun y ↦ P y ∧ a ∉ ed y) (fun y hy ↦ hP y hy.1)
      choose R hRP hRcard hRget using H
      let B := (ed x).biUnion R
      refine ⟨insert x B, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hy
          exact (hRP a y ha).1
      · have hp0 : 0 < (L + 1) ^ k := by positivity
        have hp : 1 ≤ (L + 1) ^ k := Nat.succ_le_iff.mpr hp0
        calc
          _ ≤ B.card + 1 := Finset.card_insert_le _ _
          _ ≤ (ed x).card * (L + 1) ^ k + 1 :=
            Nat.add_le_add_right (Finset.card_biUnion_le_card_mul _ _ _ fun a _ ↦ hRcard a) _
          _ ≤ L * (L + 1) ^ k + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (hP x hx)) _
          _ ≤ L * (L + 1) ^ k + (L + 1) ^ k := Nat.add_le_add_left hp _
          _ = _ := by rw [pow_succ', Nat.add_mul, Nat.one_mul]
      · intro E hE he
        by_cases hd : Disjoint (ed x) E
        · exact ⟨x, Finset.mem_insert_self _ _, hd⟩
        · have ha : ∃ a ∈ ed x, a ∈ E := by
            simpa only [Finset.disjoint_left, not_forall, not_not, exists_prop] using hd
          obtain ⟨a, hax, haE⟩ := ha
          have hk : (E.erase a).card ≤ k := by rw [Finset.card_erase_of_mem haE]; omega
          have hq : ∃ y, (P y ∧ a ∉ ed y) ∧ Disjoint (ed y) (E.erase a) := by
            obtain ⟨y, hy, hyd⟩ := he
            exact ⟨y, ⟨hy, Finset.disjoint_right.mp hyd haE⟩,
              Finset.disjoint_left.mpr (fun b hb hbE ↦ Finset.disjoint_left.mp hyd hb (Finset.mem_of_mem_erase hbE))⟩
          obtain ⟨y, hy, hyd⟩ := hRget a (E.erase a) hk hq
          refine ⟨y, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, hax, hy⟩), ?_⟩
          refine Finset.disjoint_left.mpr fun b hb hbE ↦ ?_
          by_cases hba : b = a
          · subst b
            exact (hRP a y hy).2 hb
          · exact Finset.disjoint_left.mp hyd hb (Finset.mem_erase.mpr ⟨hba, hbE⟩)
    · refine ⟨∅, by simp, by simp, ?_⟩
      rintro E hE ⟨x, hx, _⟩
      exact (h ⟨x, hx⟩).elim

/-- Sample separately for each pair of terminals and each parity. -/
theorem sampleWalks (G : SimpleGraph V) (S : Finset V) (L k : ℕ) :
    ∃ W : Finset V, S ⊆ W ∧
      W.card ≤ S.card + S.card * S.card * 2 * (L + 1) ^ (k + 1) ∧
      (W : Set V) ⊆ near G (S : Set V) L ∧
      ∀ (E : Finset (Sym2 V)), E.card ≤ k → ∀ {x y : V}, x ∈ S → y ∈ S →
        ∀ (p : G.Walk x y), p.length ≤ L →
        (∀ e ∈ p.edges, e ∉ E) →
        ∃ q : G.Walk x y, (∀ v ∈ q.support, v ∈ W) ∧
          (∀ e ∈ q.edges, e ∉ E) ∧ (q.length : ZMod 2) = p.length := by
  classical
  let I := ↥S × ↥S × ZMod 2
  let T (i : I) := G.Walk (i.1 : V) (i.2.1 : V)
  let P (i : I) (p : T i) := p.length ≤ L ∧ (p.length : ZMod 2) = i.2.2
  have HH (i : I) := sampleFinsets (fun p : T i ↦ p.edges.toFinset) L k (P i)
    (fun p hp ↦ (p.edges.toFinset_card_le.trans_eq p.length_edges).trans hp.1)
  choose R hRP hRcard hRget using HH
  let U (i : I) := (R i).biUnion (fun p ↦ p.support.toFinset)
  let W := S ∪ (Finset.univ : Finset I).biUnion U
  have hc (i : I) : (U i).card ≤ (L + 1) ^ (k + 1) := by
    calc
      _ ≤ (R i).card * (L + 1) := Finset.card_biUnion_le_card_mul _ _ _ (fun p hp ↦ by
        have h₁ := p.support.toFinset_card_le.trans_eq p.length_support
        have h₂ := (hRP i p hp).1
        omega)
      _ ≤ (L + 1) ^ k * (L + 1) := Nat.mul_le_mul_right _ (hRcard i)
      _ = _ := (pow_succ _ _).symm
  refine ⟨W, Finset.subset_union_left, ?_, ?_, ?_⟩
  · have hu := Finset.card_biUnion_le_card_mul (Finset.univ : Finset I) U _ (fun i _ ↦ hc i)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    simpa [I, ZMod.card, Nat.mul_assoc] using hu
  · intro x hx
    rcases Finset.mem_union.mp (show x ∈ W from hx) with hx | hx
    · exact subset_near G (S : Set V) L hx
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨p, hp, hx'⟩ := Finset.mem_biUnion.mp hi
      have hmem : x ∈ p.support := List.mem_toFinset.mp hx'
      exact ⟨i.1, i.1.property, p.takeUntil x hmem,
        (p.length_takeUntil_le_length hmem).trans (hRP i p hp).1⟩
  · intro E hE x y hx hy p hp havoid
    let i : I := (⟨x, hx⟩, ⟨y, hy⟩, (p.length : ZMod 2))
    have hex : ∃ p : T i, P i p ∧ Disjoint p.edges.toFinset E :=
      ⟨p, ⟨hp, rfl⟩, Finset.disjoint_left.mpr (fun a ha ↦ havoid a (List.mem_toFinset.mp ha))⟩
    obtain ⟨q, hq, hqd⟩ := hRget i E hE hex
    refine ⟨q, ?_, ?_, (hRP i q hq).2⟩
    · intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨q, hq, List.mem_toFinset.mpr hv⟩⟩)
    · intro a ha
      exact Finset.disjoint_left.mp hqd (List.mem_toFinset.mpr ha)

lemma z2_step : ∀ (a b : ZMod 2), a ≠ b → b = a + 1 := by decide

lemma walk_parity {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (c : V → ZMod 2)
    (hc : ∀ a b, s(a, b) ∈ p.edges → c a ≠ c b) : c y = c x + p.length := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have hc₁ := z2_step (c x) (c y) (hc x y (by simp))
    have hc₂ := ih (fun a b hab ↦ hc a b (by simp [hab]))
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, hc₂, hc₁]
    ac_rfl

/-- Sampled walks have the same parity constraint after deleting a small edge set. -/
theorem sampled_constraints {G : SimpleGraph V} {S W : Finset V} {L k : ℕ}
    (hW : ∀ (E : Finset (Sym2 V)), E.card ≤ k → ∀ {x y : V}, x ∈ S → y ∈ S →
        ∀ (p : G.Walk x y), p.length ≤ L → (∀ e ∈ p.edges, e ∉ E) →
        ∃ q : G.Walk x y, (∀ v ∈ q.support, v ∈ W) ∧
          (∀ e ∈ q.edges, e ∉ E) ∧ (q.length : ZMod 2) = p.length)
    {E : Finset (Sym2 V)} (hE : E.card ≤ k) {c : V → ZMod 2}
    (hc : ProperOn (G.deleteEdges (E : Set (Sym2 V))) (W : Set V) c) :
    ∀ {x y : V}, x ∈ S → y ∈ S →
      ∀ p : (G.deleteEdges (E : Set (Sym2 V))).Walk x y, p.length ≤ L →
        c y = c x + p.length := by
  intro x y hx hy p hp
  let hle := G.deleteEdges_le (E : Set (Sym2 V))
  obtain ⟨q, hqs, hqe, hqL⟩ := hW E hE hx hy (p.mapLe hle)
    (by simpa only [Walk.length_mapLe]) (by
      intro e he
      have hep : e ∈ p.edges := by simpa only [Walk.edges_mapLe_eq_edges] using he
      have he' := p.edges_subset_edgeSet hep
      rw [edgeSet_deleteEdges] at he'
      exact he'.2)
  have h := walk_parity q c (fun a b hab ↦ by
    exact hc (hqs a (q.fst_mem_support_of_mem_edges hab))
      (hqs b (q.snd_mem_support_of_mem_edges hab))
      (deleteEdges_adj.mpr ⟨q.edges_subset_edgeSet hab, hqe _ hab⟩))
  rw [hqL, Walk.length_mapLe] at h
  exact h

lemma z2_ball_ch : ∀ (a b i j : ZMod 2), b = a + (i + 1 + j) → a + i ≠ b + j := by decide

/-- Consistent parity constraints on terminals give a coloring of their neighborhood. -/
theorem proper_near_of_constraints (G : SimpleGraph V) (S : Set V) (r : ℕ) (c : V → ZMod 2)
    (hc : ∀ {x y}, x ∈ S → y ∈ S → ∀ p : G.Walk x y, p.length ≤ 2 * r + 1 →
      c y = c x + p.length) : ∃ b : V → ZMod 2, ProperOn G (near G S r) b := by
  classical
  have hh (x : near G S r) := x.property
  change ∀ x : near G S r, ∃ a ∈ S, ∃ p : G.Walk a x.val, p.length ≤ r at hh
  choose a ha p hp using hh
  let b (x : V) : ZMod 2 :=
    if hx : x ∈ near G S r then c (a ⟨x, hx⟩) + (p ⟨x, hx⟩).length else 0
  refine ⟨b, ?_⟩
  intro x y hx hy hxy
  let x' : near G S r := ⟨x, hx⟩
  let y' : near G S r := ⟨y, hy⟩
  have hc' := hc (ha x') (ha y') (((p x').concat hxy).append (p y').reverse) (by
    rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have hx' := hp x'
    have hy' := hp y'
    omega)
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, Nat.cast_add,
    Nat.cast_one] at hc'
  simpa only [b, dif_pos hx, dif_pos hy] using! z2_ball_ch _ _ _ _ hc'

noncomputable def ends (E : Finset (Sym2 V)) : Finset V :=
  open Classical in E.biUnion Sym2.toFinset

theorem mem_ends {E : Finset (Sym2 V)} {x : V} : x ∈ ends E ↔ ∃ e ∈ E, x ∈ e := by
  classical
  simp [ends, Finset.mem_biUnion]

theorem ends_card (E : Finset (Sym2 V)) : (ends E).card ≤ 2 * E.card := by
  classical
  rw [Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun e _ ↦ by
    rw [Sym2.card_toFinset]
    split <;> decide)

/-- When measuring distance from all the endpoints, deleted edges are unnecessary:
start after the last deleted edge on the walk. -/
theorem near_of_delete {G : SimpleGraph V} (E : Finset (Sym2 V)) (d : ℕ) :
    near G (ends E : Set V) d ⊆
      near (G.deleteEdges (E : Set (Sym2 V))) (ends E : Set V) d := by
  classical
  let D := G.deleteEdges (E : Set (Sym2 V))
  have suffix {x y : V} (p : G.Walk x y) :
      ∃ z, (z ∈ ends E ∨ z = x) ∧ ∃ q : D.Walk z y, q.length ≤ p.length := by
    induction p with
    | nil => exact ⟨_, Or.inr rfl, Walk.nil, le_rfl⟩
    | @cons x y w h p ih =>
      obtain ⟨z, hz, q, hq⟩ := ih
      rcases hz with hz | hz
      · exact ⟨z, Or.inl hz, q, by rw [Walk.length_cons]; omega⟩
      · subst z
        by_cases he : s(x, y) ∈ E
        · have hy : y ∈ ends E := mem_ends.mpr ⟨s(x,y), he, Sym2.mem_iff.mpr (Or.inr rfl)⟩
          exact ⟨y, Or.inl hy, q, by rw [Walk.length_cons]; omega⟩
        · have ha : D.Adj x y := deleteEdges_adj.mpr ⟨h, he⟩
          exact ⟨x, Or.inr rfl, Walk.cons ha q, by simp only [Walk.length_cons]; omega⟩
  rintro v ⟨x, hx, p, hp⟩
  obtain ⟨z, hz, q, hq⟩ := suffix p
  exact ⟨z, hz.elim id (fun h ↦ h ▸ hx), q, hq.trans hp⟩

theorem gap_mono (d : ℕ) {j k : ℕ} (hj : j < k) :
    j * (2 * d + 2) + 2 * d + 1 ≤ k * (2 * d + 2) := by
  have h := Nat.mul_le_mul_right (2 * d + 2) (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  omega

/-- Among more disjoint annuli than endpoints, some annulus has no endpoints. -/
theorem findGap (D : SimpleGraph V) (S : Set V) (T : Finset V) (d m : ℕ) (hm : T.card < m) :
    ∃ j < m, ∀ t ∈ T, t ∈ near D S (j * (2 * d + 2)) ∨
      t ∉ near D S (j * (2 * d + 2) + 2 * d + 1) := by
  classical
  by_contra! h
  have bad (j : Fin m) := h j.val j.isLt
  choose t ht hlow hhigh using bad
  let f (j : Fin m) : ↥T := ⟨t j, ht j⟩
  have hi : Function.Injective f := by
    intro j k hEq
    apply Fin.ext
    have he : t j = t k := congrArg Subtype.val hEq
    by_contra hn
    cases lt_or_gt_of_ne hn with
    | inl hlt =>
      exact hlow k (he ▸ near_mono le_rfl Set.Subset.rfl (gap_mono d hlt) (hhigh j))
    | inr hlt =>
      exact hlow j (he.symm ▸ near_mono le_rfl Set.Subset.rfl (gap_mono d hlt) (hhigh k))
  have hh := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_coe] at hh
  omega

/-- Isolate a new core in a region whose boundary lies far from it. -/
theorem split_region (G : SimpleGraph V) (S : Set V) (E : Finset (Sym2 V)) (d a L : ℕ)
    (hT : (ends E : Set V) ⊆ near G S L) (hr : a + d ≤ L)
    (hgap : ∀ t ∈ ends E, t ∈ near (G.deleteEdges (E : Set (Sym2 V))) S a ∨
      t ∉ near (G.deleteEdges (E : Set (Sym2 V))) S (a + d + 1 + d))
    {b q : V → ZMod 2} (hb : ProperOn (G.deleteEdges (E : Set (Sym2 V)))
      (near (G.deleteEdges (E : Set (Sym2 V))) S (a + d)) b)
    (hq : ProperOn G Sᶜ q) : ∃ U : Set V, S ⊆ U ∧
      near G (ends E : Set V) d ⊆ U ∧ U ⊆ near G S (L + d) ∧
      ∃ c : V → ZMod 2, ProperOn (restrict G U) (ends E : Set V)ᶜ c := by
  classical
  let D := G.deleteEdges (E : Set (Sym2 V))
  let T : Set V := ends E
  let B := near D S (a + d)
  let F := {t ∈ T | t ∉ near D S (a + d + 1 + d)}
  let O := near D F d
  let U := B ∪ O
  have hD : D ≤ G := G.deleteEdges_le _
  have hSep {x y : V} (hx : x ∈ B) (hy : y ∈ O) (hxy : D.Adj x y) : False := by
    obtain ⟨t, ht, p, hp⟩ := hy
    have hn : y ∈ near D S (a + d + 1) :=
      near_add hx hxy.toWalk (by simp [Adj.toWalk])
    have hfar : t ∉ near D S (a + d + 1 + d) := ht.2
    exact hfar (near_add hn p.reverse (by simpa only [Walk.length_reverse]))
  refine ⟨U, fun _ hx ↦ Or.inl (subset_near _ _ _ hx), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, p, hp⟩ := near_of_delete E d hx
    rcases hgap t ht with h | h
    · exact Or.inl (near_add h p hp)
    · exact Or.inr ⟨t, ⟨ht, h⟩, p, hp⟩
  · intro x hx
    rcases hx with hx | hx
    · exact near_mono hD Set.Subset.rfl (by omega) hx
    · obtain ⟨t, ht, p, hp⟩ := hx
      exact near_add (hT ht.1) (p.mapLe hD) (by simpa only [Walk.length_mapLe])
  · let c (x : V) := if x ∈ B then b x else q x
    refine ⟨c, ?_⟩
    intro x y hx hy hxy
    obtain ⟨hxU, hyU, hxyG⟩ := restrict_adj.mp hxy
    have hxyD : D.Adj x y := deleteEdges_adj.mpr ⟨hxyG, fun he ↦
      hx (mem_ends.mpr ⟨s(x,y), he, Sym2.mem_iff.mpr (Or.inl rfl)⟩)⟩
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
    · simpa only [c, if_pos hxB, if_pos hyB] using hb hxB hyB hxyD
    · exact (hSep hxB (hyU.resolve_left hyB) hxyD).elim
    · exact (hSep hyB (hxU.resolve_left hxB) hxyD.symm).elim
    · have hxS : x ∉ S := fun h ↦ hxB (subset_near _ _ _ h)
      have hyS : y ∉ S := fun h ↦ hyB (subset_near _ _ _ h)
      simpa only [c, if_neg hxB, if_neg hyB] using hq hxS hyS hxyG

/-- If the graph is bipartite outside a core of at most `s` vertices, then it
has a four-coloring using the pair indexed by `a` far from the core. -/
theorem bounded_coloring (s : ℕ) {G : SimpleGraph V} (hG : Local slow G)
    (S : Finset V) (hS : S.card ≤ s) (q : V → ZMod 2) (hq : ProperOn G (S : Set V)ᶜ q)
    (a : Bool) : ∃ c : V → Bool × ZMod 2, ProperOn G Set.univ c ∧
      ∀ x ∉ near G (S : Set V) (collar s), (c x).1 = a := by
  classical
  induction s generalizing G S q a with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun x ↦ (a, q x), ?_, fun _ _ ↦ rfl⟩
    intro x y _ _ hxy heq
    have hx : x ∉ (S : Set V) := by simp [hS0]
    have hy : y ∉ (S : Set V) := by simp [hS0]
    exact hq hx hy hxy (congrArg Prod.snd heq)
  | succ s ih =>
    let d := collar s + 1
    let L := legLength d (s + 1)
    obtain ⟨W, _, hW, hWnear, hWsample⟩ := sampleWalks G S L s
    have hw : W.card ≤ cap s := by
      refine hW.trans ?_
      apply Nat.add_le_add hS
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS))
    obtain ⟨E, hE, hEW, c, hc⟩ := hG W
    have h2E : 2 * E.card ≤ s := (Nat.mul_le_mul_left 2 hE).trans (slow_bound hw)
    have hE' : E.card ≤ s := by omega
    have hTsmall : (ends E).card ≤ s := (ends_card E).trans h2E
    have hTnear : (ends E : Set V) ⊆ near G (S : Set V) L := by
      intro t ht
      obtain ⟨e, he, het⟩ := mem_ends.mp ht
      exact hWnear (hEW e he t het)
    let D := G.deleteEdges (E : Set (Sym2 V))
    obtain ⟨j, hj, hjGap⟩ := findGap D (S : Set V) (ends E) d (s + 1) (by omega)
    let k := j * (2 * d + 2)
    have hr : 2 * (k + d) + 1 ≤ L := by
      have h := Nat.mul_le_mul_right (2 * d + 2) (Nat.le_of_lt hj)
      unfold L legLength k
      omega
    obtain ⟨b, hb⟩ := proper_near_of_constraints D (S : Set V) (k + d) c (by
      intro x y hx hy p hp
      exact sampled_constraints hWsample hE' hc hx hy p (hp.trans hr))
    have hGap' : ∀ t ∈ ends E, t ∈ near D (S : Set V) k ∨
        t ∉ near D (S : Set V) (k + d + 1 + d) := by
      intro t ht
      have he : k + d + 1 + d = j * (2 * d + 2) + 2 * d + 1 := by unfold k; omega
      simpa only [he] using hjGap t ht
    obtain ⟨U, hSU, hTU, hU, f, hf⟩ :=
      split_region G (S : Set V) E d k L hTnear (by omega) hGap' hb hq
    obtain ⟨c', hc', hcFar⟩ := ih (hG.mono (restrict_le G U)) (ends E) hTsmall f hf (!a)
    have hBoundary (x y : V) (hy : y ∉ U) (hxy : G.Adj x y) :
        x ∉ near (restrict G U) (ends E : Set V) (collar s) := by
      rintro ⟨t, ht, p, hp⟩
      apply hy (hTU ?_)
      exact ⟨t, ht, (p.mapLe (restrict_le G U)).concat hxy, by
        rw [Walk.length_concat, Walk.length_mapLe]
        exact Nat.add_le_add_right hp 1⟩
    let C (x : V) := if x ∈ U then c' x else (a, q x)
    refine ⟨C, ?_, ?_⟩
    · intro x y _ _ hxy
      by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · simpa only [C, if_pos hxU, if_pos hyU] using
          hc' (Set.mem_univ x) (Set.mem_univ y) (restrict_adj.mpr ⟨hxU, hyU, hxy⟩)
      · intro he
        have he' := congrArg Prod.fst he
        simp only [C, if_pos hxU, if_neg hyU, hcFar x (hBoundary x y hyU hxy)] at he'
        cases a <;> contradiction
      · intro he
        have he' := congrArg Prod.fst he
        simp only [C, if_neg hxU, if_pos hyU, hcFar y (hBoundary y x hxU hxy.symm)] at he'
        cases a <;> contradiction
      · intro he
        exact hq (fun h ↦ hxU (hSU h)) (fun h ↦ hyU (hSU h)) hxy
          (by simpa only [C, if_neg hxU, if_neg hyU] using congrArg Prod.snd he)
    · intro x hx
      have hxU : x ∉ U := fun h ↦ hx (hU h)
      simp only [C, if_neg hxU]

/-- The local edge-deletion bound `slow` forces a global four-coloring. -/
theorem local_colorable (G : SimpleGraph V) (hG : Local slow G) : G.Colorable 4 := by
  classical
  have hW (W : Finset V) : ∃ c : V → Bool × ZMod 2, ProperOn G (W : Set V) c := by
    have hq : ProperOn (restrict G (W : Set V)) (W : Set V)ᶜ (fun _ ↦ (0 : ZMod 2)) := by
      intro x y hx hy hxy
      exact (hx (restrict_adj.mp hxy).1).elim
    obtain ⟨c, hc, _⟩ := bounded_coloring W.card (hG.mono (restrict_le G (W : Set V)))
      W le_rfl _ hq false
    exact ⟨c, by
      intro x y hx hy hxy
      exact hc (Set.mem_univ x) (Set.mem_univ y) (restrict_adj.mpr ⟨hx, hy, hxy⟩)⟩
  choose c hc using hW
  obtain ⟨C, hC⟩ := Finset.rado_selection c
  let e : (Bool × ZMod 2) ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [ZMod.card])
  refine ⟨Coloring.mk (fun v ↦ e (C v)) ?_⟩
  intro x y hxy he
  obtain ⟨W, hsub, hmatch⟩ := hC {x, y}
  have hx : x ∈ ({x, y} : Finset V) := by simp
  have hy : y ∈ ({x, y} : Finset V) := by simp
  exact hc W (hsub hx) (hsub hy) hxy ((hmatch x hx).symm.trans ((e.injective he).trans (hmatch y hy)))

end Erdos74.SlowColoring
