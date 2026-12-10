import Submission.Domination
import Submission.Transversal

/-!
# Four colors from uniformly small local bipartizing transversals

Cumulative edge transversals give nested, buffered neighborhoods of their endpoints.
Bounded-radius domination makes the intervening annuli bipartite. Alternating two
pairs of colors then colors all annuli with four colors.
-/

namespace E74

open SimpleGraph

universe u v

/-- The local vertex bound used by the annular four-color theorem. -/
def cutoff (t : ℕ) : ℕ := domBound t (2 * (t + 1) ^ 2)

private theorem localBip_of_hom {A : Type u} {B : Type v}
    {H : SimpleGraph A} {G : SimpleGraph B} {L : ℕ}
    (f : H →g G) (h : LocalBip G L) : LocalBip H L := by
  classical
  intro T hT
  have hb := h (T.image f) ((Finset.card_image_le).trans hT)
  apply hb.of_hom
  exact ⟨fun x => ⟨f x, Finset.mem_image.mpr ⟨x, x.property, rfl⟩⟩,
    fun hxy => f.map_adj hxy⟩

/-- The vertices reached from `S` by a walk of length at most `r`. -/
private def radiusSet {V : Type u} (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ p : G.Walk s v, p.length ≤ r}

private theorem mem_radiusSet {V : Type u} (G : SimpleGraph V) (S : Finset V)
    (r : ℕ) {s : V} (hs : s ∈ S) : s ∈ radiusSet G S r :=
  ⟨s, hs, .nil, Nat.zero_le r⟩

private theorem radiusSet_mono {V : Type u} (G : SimpleGraph V)
    {S T : Finset V} {r q : ℕ} (hST : S ⊆ T) (hrq : r ≤ q) :
    radiusSet G S r ⊆ radiusSet G T q := by
  rintro x ⟨s, hs, p, hp⟩
  exact ⟨s, hST hs, p, hp.trans hrq⟩

private theorem radiusSet_adj {V : Type u} {G : SimpleGraph V}
    {S T : Finset V} {r : ℕ} (hST : S ⊆ T) {a b : V}
    (ha : a ∈ radiusSet G S r) (hab : G.Adj a b) :
    b ∈ radiusSet G T (r + 1) := by
  obtain ⟨s, hs, p, hp⟩ := ha
  refine ⟨s, hST hs, p.concat hab, ?_⟩
  simpa using Nat.add_le_add_right hp 1

private theorem radiusSet_zero {V : Type u} (G : SimpleGraph V) (S : Finset V) :
    radiusSet G S 0 = (S : Set V) := by
  ext x
  constructor
  · rintro ⟨s, hs, p, hp⟩
    have h : s = x := Walk.eq_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    exact h ▸ hs
  · exact mem_radiusSet G S 0

/-- Drop the prefix through the last deleted edge, whose endpoint is a center. -/
private theorem short_walk_delete {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (D : Finset (Sym2 V))
    (hD : ∀ {a b : V}, s(a, b) ∈ D → b ∈ S)
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) :
    ∃ s ∈ S, ∃ q : (G.deleteEdges D).Walk s b, q.length ≤ p.length := by
  classical
  revert ha
  induction p using Walk.concatRec with
  | @Hnil a =>
      intro ha
      exact ⟨a, ha, .nil, le_rfl⟩
  | @Hconcat a b c p h ih =>
      intro ha
      by_cases hd : s(b, c) ∈ D
      · exact ⟨c, hD hd, .nil, by simp⟩
      · obtain ⟨s, hs, q, hq⟩ := ih ha
        refine ⟨s, hs, q.concat (deleteEdges_adj.mpr ⟨h, hd⟩), ?_⟩
        simpa using Nat.add_le_add_right hq 1

private theorem walk_support_radiusSet {V : Type u} {G H : SimpleGraph V}
    (hHG : H ≤ G) {S : Finset V} {r : ℕ} {s v : V}
    (hs : s ∈ S) (p : H.Walk s v) (hp : p.length ≤ r) :
    ∀ x ∈ p.support, x ∈ radiusSet G S r := by
  classical
  intro x hx
  refine ⟨s, hs, (p.takeUntil x hx).map (Hom.ofLE hHG), ?_⟩
  simpa using (p.length_takeUntil_le_length hx).trans hp

private theorem radiusSet_delete_bipartite {V : Type u} (G : SimpleGraph V)
    (S : Finset V) (D : Finset (Sym2 V)) (r L : ℕ)
    (hD : ∀ {a b : V}, s(a, b) ∈ D → b ∈ S)
    (hL : domBound r S.card ≤ L) (hlocal : LocalBip (G.deleteEdges D) L) :
    ((G.deleteEdges D).induce (radiusSet G S r)).IsBipartite := by
  classical
  let U := radiusSet G S r
  let c : ↥S → U := fun s => ⟨s, mem_radiusSet G S r s.property⟩
  let T : Finset U := S.attach.image c
  have hcard : T.card ≤ S.card := by
    exact (Finset.card_image_le).trans_eq Finset.card_attach
  apply dominated_bipartite ((G.deleteEdges D).induce U) T r
  · intro v
    obtain ⟨s, hs, p, hp⟩ := v.property
    obtain ⟨t, ht, q, hq⟩ := short_walk_delete G S D hD p hs
    have hq' : q.length ≤ r := hq.trans hp
    have hsupport : ∀ x ∈ q.support, x ∈ U :=
      walk_support_radiusSet (G.deleteEdges_le D) ht q hq'
    refine ⟨c ⟨t, ht⟩, Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩,
      q.induce U hsupport, ?_⟩
    have hlen : (q.induce U hsupport).length = q.length := by
      simpa using ((q.induce U hsupport).length_map (Embedding.induce U).toHom).symm
    exact hlen ▸ hq'
  · intro W hW
    apply localBip_of_hom (Embedding.induce U).toHom hlocal W
    exact (hW.trans (domBound_mono le_rfl hcard)).trans hL

private noncomputable def edgeEnds {V : Type u} (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact D.biUnion Sym2.toFinset

private theorem mem_edgeEnds {V : Type u} {D : Finset (Sym2 V)} {a b : V}
    (h : s(a, b) ∈ D) : b ∈ edgeEnds D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(a, b), h, by simp⟩

private theorem edgeEnds_mono {V : Type u} {D E : Finset (Sym2 V)}
    (h : D ⊆ E) : edgeEnds D ⊆ edgeEnds E := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

private theorem card_edgeEnds {V : Type u} (D : Finset (Sym2 V)) :
    (edgeEnds D).card ≤ 2 * D.card := by
  classical
  calc
    (edgeEnds D).card ≤ ∑ e ∈ D, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]
      split <;> omega
    _ = 2 * D.card := by simp [Nat.mul_comm]

private noncomputable def cumulative {V : Type u} (F : ℕ → Finset (Sym2 V))
    (i : ℕ) : Finset (Sym2 V) := by
  classical
  exact (Finset.range (i + 1)).biUnion F

private theorem cumulative_mono {V : Type u} (F : ℕ → Finset (Sym2 V)) :
    Monotone (cumulative F) := by
  classical
  intro i j hij
  exact Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.range_mono (Nat.add_le_add_right hij 1))

private theorem subset_cumulative {V : Type u} (F : ℕ → Finset (Sym2 V)) (i : ℕ) :
    F i ⊆ cumulative F i := by
  classical
  exact Finset.subset_biUnion_of_mem F (Finset.mem_range.mpr (Nat.lt_succ_self i))

private theorem card_cumulative {V : Type u} (F : ℕ → Finset (Sym2 V))
    (hF : ∀ i, (F i).card ≤ i + 1) (i : ℕ) :
    (cumulative F i).card ≤ (i + 1) ^ 2 := by
  classical
  calc
    (cumulative F i).card ≤ ∑ j ∈ Finset.range (i + 1), (F j).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i + 1), (i + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hF j).trans (by have := Finset.mem_range.mp hj; omega)
    _ = (i + 1) ^ 2 := by simp [pow_two]

/-- Two colors on each level, and parity to separate consecutive levels. -/
private theorem colorable_four_of_levels {V : Type u} (G : SimpleGraph V)
    (level : V → ℕ)
    (hstep : ∀ {a b : V}, G.Adj a b → level a ≤ level b + 1)
    (hbip : ∀ i, (G.induce {v | level v = i}).IsBipartite) : G.Colorable 4 := by
  classical
  let c (i : ℕ) : (G.induce {v | level v = i}).Coloring (Fin 2) :=
    (hbip i).toColoring (by simp)
  let col (v : V) : Fin 2 × Fin 2 :=
    (⟨level v % 2, Nat.mod_lt _ (by decide)⟩, c (level v) ⟨v, rfl⟩)
  have hc_eq (v : V) {i : ℕ} (hi : level v = i) :
      c (level v) ⟨v, rfl⟩ = c i ⟨v, hi⟩ := by
    subst i
    rfl
  let C : G.Coloring (Fin 2 × Fin 2) := .mk col (by
    intro a b hab heq
    have hpar : level a % 2 = level b % 2 :=
      congrArg (fun z : Fin 2 × Fin 2 => z.1.val) heq
    have hl : level a = level b := by
      have h₁ := hstep hab
      have h₂ := hstep hab.symm
      omega
    have hc := congrArg Prod.snd heq
    change c (level a) ⟨a, rfl⟩ = c (level b) ⟨b, rfl⟩ at hc
    have hadj : (G.induce {v | level v = level b}).Adj ⟨a, hl⟩ ⟨b, rfl⟩ := hab
    apply (c (level b)).valid hadj
    exact (hc_eq a hl).symm.trans hc)
  simpa using C.colorable

/-- A buffered sequence with bipartite successive differences has four colors. -/
private theorem colorable_four_of_buffered {V : Type u} (G : SimpleGraph V)
    (U : ℕ → Set V) (m : ℕ)
    (hbuffer : ∀ i {a b : V}, a ∈ U i → G.Adj a b → b ∈ U (i + 1))
    (hbase : (G.induce (U 0)).IsBipartite)
    (hmiddle : ∀ i, i < m → (G.induce (U (i + 1) \ U i)).IsBipartite)
    (hfinal : (G.induce (U m)ᶜ).IsBipartite) : G.Colorable 4 := by
  classical
  have hex (v : V) : ∃ i, v ∈ U i ∨ m < i := ⟨m + 1, Or.inr (by omega)⟩
  let level (v : V) : ℕ := Nat.find (hex v)
  have hle (v : V) : level v ≤ m + 1 :=
    Nat.find_min' (hex v) (Or.inr (by omega))
  have hmem {v : V} {i : ℕ} (hi : level v = i) (him : i ≤ m) : v ∈ U i := by
    have hh := Nat.find_spec (hex v)
    change v ∈ U (level v) ∨ m < level v at hh
    rw [hi] at hh
    exact hh.resolve_right (by omega)
  have hnot {v : V} {i : ℕ} (hi : i < level v) : v ∉ U i :=
    fun hv => Nat.find_min (hex v) hi (Or.inl hv)
  have hmin {v : V} {i : ℕ} (hv : v ∈ U i) : level v ≤ i :=
    Nat.find_min' (hex v) (Or.inl hv)
  apply colorable_four_of_levels G level
  · intro a b hab
    by_cases hb : level b ≤ m
    · exact hmin (hbuffer (level b) (hmem rfl hb) hab.symm)
    · have ha := hle a
      omega
  · intro i
    by_cases hi : i ≤ m
    · cases i with
      | zero =>
          exact hbase.of_hom (G.induceHomOfLE (fun v hv => hmem hv hi)).toHom
      | succ i =>
          apply (hmiddle i (by omega)).of_hom
          have hsubset : {v | level v = i + 1} ⊆ U (i + 1) \ U i := by
            intro v hv
            exact ⟨hmem hv hi, hnot (by change level v = i + 1 at hv; omega)⟩
          exact (G.induceHomOfLE hsubset).toHom
    · apply hfinal.of_hom
      exact (G.induceHomOfLE (fun v hv => hnot (by
        change level v = i at hv
        omega))).toHom

/-- On a finite vertex type, transversals of size less than `t` making every
induced subgraph on at most `cutoff t` vertices bipartite, for every `t ≥ 2`,
force a uniform four-coloring of the original graph. -/
theorem finite_colorable_of_transversals {V : Type u} [Finite V] (G : SimpleGraph V)
    (h : ∀ t : ℕ, 2 ≤ t → ∃ E : Finset (Sym2 V),
      E.card < t ∧ LocalBip (G.deleteEdges E) (cutoff t)) : G.Colorable 4 := by
  classical
  let := Fintype.ofFinite V
  have hf : ∀ i : ℕ, ∃ E : Finset (Sym2 V),
      E.card ≤ i + 1 ∧ LocalBip (G.deleteEdges E) (cutoff (i + 2)) := by
    intro i
    obtain ⟨E, hE, hb⟩ := h (i + 2) (by omega)
    exact ⟨E, by omega, hb⟩
  choose F hFcard hFlocal using hf
  let D := cumulative F
  let S (i : ℕ) := edgeEnds (D i)
  let U (i : ℕ) := radiusSet G (S i) i
  have hDmono : Monotone D := cumulative_mono F
  have hSmono {i j : ℕ} (hij : i ≤ j) : S i ⊆ S j :=
    edgeEnds_mono (hDmono hij)
  have hScard (i : ℕ) : (S i).card ≤ 2 * (i + 1) ^ 2 :=
    (card_edgeEnds (D i)).trans (Nat.mul_le_mul_left 2 (card_cumulative F hFcard i))
  have hcenter (i : ℕ) {v : V} (hv : v ∈ S i) : v ∈ U i :=
    mem_radiusSet G (S i) i hv
  have hbuffer (i : ℕ) {a b : V} (ha : a ∈ U i) (hab : G.Adj a b) :
      b ∈ U (i + 1) := radiusSet_adj (hSmono (by omega)) ha hab
  have hlocal (i : ℕ) : LocalBip (G.deleteEdges (D i)) (cutoff (i + 2)) :=
    localBip_of_hom (Hom.ofLE (G.deleteEdges_anti
      (fun _ he => subset_cumulative F i he))) (hFlocal i)
  have hJ (i : ℕ) : ((G.deleteEdges (D i)).induce (U (i + 1))).IsBipartite := by
    apply radiusSet_delete_bipartite G (S (i + 1)) (D i) (i + 1) (cutoff (i + 2))
    · intro a b hab
      exact hSmono (by omega) (mem_edgeEnds hab)
    · unfold cutoff
      apply domBound_mono (by omega)
      apply (hScard (i + 1)).trans
      gcongr
      omega
    · exact hlocal i
  have hbase : (G.induce (U 0)).IsBipartite := by
    rw [show U 0 = (S 0 : Set V) from radiusSet_zero G (S 0)]
    apply (colorable_of_fintype _).mono
    simpa using hScard 0
  have hmiddle (i : ℕ) : (G.induce (U (i + 1) \ U i)).IsBipartite := by
    apply (hJ i).of_hom
    refine ⟨fun v => ⟨v, v.property.1⟩, ?_⟩
    intro a b hab
    apply deleteEdges_adj.mpr
    refine ⟨hab, ?_⟩
    intro hd
    exact b.property.2 (hcenter i (mem_edgeEnds hd))
  let m := Fintype.card V
  have hbound : Fintype.card V ≤ cutoff (m + 2) := by
    change m ≤ cutoff (m + 2)
    calc
      m ≤ 2 * (m + 2 + 1) ^ 2 := by nlinarith
      _ ≤ cutoff (m + 2) := Nat.le_add_right _ _
  have hglobal : (G.deleteEdges (D m)).IsBipartite := by
    have hb := hlocal m Finset.univ (by simpa using hbound)
    apply hb.of_hom
    exact ⟨fun v => ⟨v, Finset.mem_univ _⟩, fun hab => hab⟩
  have hfinal : (G.induce (U m)ᶜ).IsBipartite := by
    apply hglobal.of_hom
    refine ⟨Subtype.val, ?_⟩
    intro a b hab
    exact deleteEdges_adj.mpr ⟨hab, fun hd => b.property (hcenter m (mem_edgeEnds hd))⟩
  exact colorable_four_of_buffered G U m hbuffer hbase (fun i _ => hmiddle i) hfinal

end E74
