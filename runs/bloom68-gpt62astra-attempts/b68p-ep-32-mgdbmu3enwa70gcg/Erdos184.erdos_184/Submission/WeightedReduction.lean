import Submission.Base
import Submission.WeightedTail

/-!
A conditional reduction to the type of `Submission.Spec`. The only graph-
theoretic premise of the final theorem is **partial isolation in a separate
local graph**, not a decomposition of the ambient graph. The Pósa alternative,
transfer through an induced graph, heavy-cycle accounting, and edge-disjoint
assembly are proved. No admitted assertion of the spec is invoked.
-/
open SimpleGraph Filter Erdos184Audit
open scoped Classical

universe u v
namespace Weighted184
variable {V : Type u} {G : SimpleGraph V}

/-- Degree-weight Markov step, including ambient closure of each selected star. -/
theorem candidates [Fintype V] {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) (hw : ∀ i, w i < 1)
    (light : Light G (fun x ↦ w (G.degree x))) (he : ∃ x y, G.Adj x y) :
    ∃ U X : Finset V, U.Nonempty ∧ X ⊆ U ∧ U.card ≤ 4*X.card ∧
      ∀ x ∈ X, 0 < G.degree x ∧ (U.card : ℝ)*w (G.degree x) ≤ 24 ∧ G.neighborSet x ⊆ U := by
  obtain ⟨S,hs,hbor,hmass,hdeg⟩ := weighted_posa (fun x ↦ hn _) (fun x ↦ hw _) light he
  let U := S ∪ border G S
  have hS : S ⊆ U := Finset.subset_union_left
  have hub := (Finset.card_union_le S (border G S)).trans (Nat.add_le_add_left hbor S.card)
  change U.card ≤ _ at hub
  let good := fun x ↦ (U.card:ℝ)*w (G.degree x) ≤ 24
  let X := S.filter good
  let B := S.filter (fun x ↦ ¬good x)
  have hpart : X.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have hbound : (B.card:ℝ)*24 ≤ (U.card:ℝ)*2 := calc
    _ = ∑ _ ∈ B, (24:ℝ) := by simp
    _ ≤ ∑ x ∈ B, (U.card:ℝ)*w (G.degree x) := Finset.sum_le_sum (fun x hx ↦
        le_of_not_ge (Finset.mem_filter.mp hx).2)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans hS) (fun x _ _ ↦ hn (G.degree x))).trans hmass.le) (by positivity)
  have hB : B.card*24 ≤ U.card*2 := by exact_mod_cast hbound
  refine ⟨U,X,hs.mono hS,(Finset.filter_subset ..).trans hS,by omega,?_⟩
  intro x hx
  obtain ⟨hx,hg⟩ := Finset.mem_filter.mp hx
  refine ⟨hdeg _ hx,hg,?_⟩
  intro y hy
  by_cases hyS : y ∈ S
  · exact hS hyS
  · exact Finset.mem_union_right _ (by simpa [border,hyS] using (show ∃ z ∈ S, G.Adj z y from ⟨_,hx,hy⟩))

/-- Literal ambient edge set of one ordinary cycle or singleton. -/
def Atom (G : SimpleGraph V) (s : Set (Sym2 V)) : Prop :=
  ∃ H : G.Subgraph, OrdinaryPiece H ∧ H.edgeSet = s

abbrev Blocks (V : Type*) := Finset (Set (Sym2 V))

def Packing (G : SimpleGraph V) (P : Blocks V) : Prop :=
  (∀ s ∈ P, Atom G s) ∧ (P : Set (Set (Sym2 V))).PairwiseDisjoint id

def used (P : Blocks V) : Set (Sym2 V) := ⋃ s ∈ P, s

def rest (G : SimpleGraph V) (P : Blocks V) : SimpleGraph V := G.deleteEdges (used P)

theorem Atom.subset {s} (h : Atom G s) : s ⊆ G.edgeSet := by
  obtain ⟨H,_,rfl⟩ := h; exact H.edgeSet_subset

theorem Atom.image {W : Type v} {J : SimpleGraph W} (f : G →g J) (hf : Function.Injective f)
    {s} (h : Atom G s) : Atom J (Sym2.map f '' s) := by
  obtain ⟨H,hp,rfl⟩ := h
  refine ⟨H.map f,?_,Subgraph.edgeSet_map ..⟩
  rcases hp with ⟨r,p,hp,rfl⟩ | ⟨a,b,hab,rfl⟩
  · exact Or.inl ⟨f r,p.map f,(Walk.isCycle_map_iff_of_injective hf).mpr hp, Walk.toSubgraph_map ..⟩
  · exact Or.inr ⟨_,_,f.map_adj hab,(map_subgraphOfAdj ..).symm⟩

theorem Atom.mono {J : SimpleGraph V} (hle : G ≤ J) {s} (h : Atom G s) : Atom J s := by
  simpa [Hom.ofLE] using h.image (Hom.ofLE hle) Function.injective_id

theorem used_sub {P : Blocks V} (h : Packing G P) : used P ⊆ G.edgeSet := by
  rintro e he
  obtain ⟨s,hs,hse⟩ := Set.mem_iUnion₂.mp he
  exact (h.1 _ hs).subset hse

theorem Packing.image {W : Type v} {J : SimpleGraph W} (f : G →g J) (hf : Function.Injective f)
    {P} (h : Packing G P) : Packing J (P.image (Set.image (Sym2.map f))) := by
  refine ⟨?_,?_⟩
  · intro s hs; obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs; exact (h.1 _ ht).image f hf
  · intro s hs t ht hne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
    exact Set.disjoint_left.mpr (by
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
      have he := Sym2.map.injective hf hxy
      exact Set.disjoint_left.mp (h.2 ha hb (fun he ↦ hne (he ▸ rfl))) hx (he ▸ hy))

/-- A partial-cover oracle on an arbitrary `b`-vertex graph, with a specified
quarter of its vertices as eligible high-degree targets. It need only isolate
an eighth of its order from the eligible set, at cost `C*b`. -/
def Local (scale : ℕ → ℕ → Prop) (C : ℕ) : Prop :=
  ∀ {W : Type u} [Fintype W] (J : SimpleGraph W) (X : Finset W),
    Fintype.card W ≤ 4*X.card → (∀ x ∈ X, 0 < J.degree x ∧ scale (Fintype.card W) (J.degree x)) →
    ∃ (P : Blocks W) (T : Finset W), Packing J P ∧ P.card ≤ C * Fintype.card W ∧
      T ⊆ X ∧ Fintype.card W ≤ 8*T.card ∧ ∀ x ∈ T, (rest J P).IsIsolated x

theorem lift_mem_used {W : Type v} (f : V → W) {P : Blocks V} {e : Sym2 V}
    (h : e ∈ used P) : Sym2.map f e ∈ used (P.image (Set.image (Sym2.map f))) := by
  obtain ⟨s,hs,hes⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hs,Set.mem_image_of_mem _ hes⟩

set_option maxHeartbeats 400000 in
/-- Apply the genuinely local hypothesis on the subtype of retained vertices
and transport the isolated stars back into the ambient graph. -/
theorem fromLocal [Fintype V] {scale : ℕ → ℕ → Prop} {C : ℕ} (loc : Local.{u} scale C)
    {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) (hw : ∀ i, w i < 1)
    (test : ∀ b d : ℕ, 0 < d → d < b → (b:ℝ)*w d ≤ 24 → scale b d)
    (light : Light G (fun x ↦ w (G.degree x))) (he : ∃ x y, G.Adj x y) :
    ∃ (P : Blocks V) (T : Finset V), Packing G P ∧ T.Nonempty ∧ P.card ≤ (8*C)*T.card ∧
      ∀ x ∈ T, 0 < G.degree x ∧ (rest G P).IsIsolated x := by
  obtain ⟨U,X,hu,hxu,hsize,hX⟩ := candidates hn hw light he
  let J := G.induce (U : Set V)
  let E : J ↪g G := Embedding.induce (U : Set V)
  let X' := U.attach.filter (fun u ↦ u.val ∈ X)
  have him : X'.image Subtype.val = X := by
    ext z; constructor
    · intro hz; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz; exact (Finset.mem_filter.mp hu).2
    · intro hz; exact Finset.mem_image.mpr ⟨⟨z,hxu hz⟩,Finset.mem_filter.mpr ⟨U.mem_attach _,hz⟩,rfl⟩
  have hcard : X'.card = X.card := by rw [← him, Finset.card_image_of_injective _ Subtype.val_injective]
  have hnU : Fintype.card ↥U ≤ 4*X'.card := by simpa [hcard] using hsize
  have hxU : ∀ x ∈ X', 0 < J.degree x ∧ scale (Fintype.card ↥U) (J.degree x) := by
    intro x hx
    obtain ⟨hp,hsmall,hclosed⟩ := hX _ (Finset.mem_filter.mp hx).2
    have hdeg : J.degree x = G.degree x.val := by
      convert! degree_induce_of_neighborSet_subset (s := (U : Set V)) hclosed using 1
      congr; exact Subsingleton.elim _ _
    have hlt : J.degree x < Fintype.card ↥U := J.degree_lt_card_verts x
    rw [hdeg,Fintype.card_coe] at hlt ⊢
    exact ⟨hp,test _ _ hp hlt hsmall⟩
  obtain ⟨Q,T,hq,hcost,hTX,htsize,hiso⟩ := @loc ↥U inferInstance J X' hnU hxU
  let P := Q.image (Set.image (Sym2.map E.toHom))
  let T' := T.image Subtype.val
  have ht : T'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
  have h8 : U.card ≤ 8*T.card := by simpa using htsize
  have htp : 0 < T'.card := by have := hu.card_pos; omega
  refine ⟨P,T',hq.image E.toHom E.injective,Finset.card_pos.mp htp,?_,?_⟩
  · calc
      _ ≤ Q.card := Finset.card_image_le
      _ ≤ C*U.card := by simpa using hcost
      _ ≤ _ := by rw [ht]; calc
                    _ ≤ C*(8*T.card) := Nat.mul_le_mul_left C h8
                    _ = _ := by ring
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpos,_,hclosed⟩ := hX _ (Finset.mem_filter.mp (hTX hu)).2
    refine ⟨hpos,?_⟩
    intro z hz
    obtain ⟨huz,hnot⟩ := deleteEdges_adj.mp hz
    let z' : (U : Set V) := ⟨z,hclosed huz⟩
    apply hiso u hu z'
    apply deleteEdges_adj.mpr
    exact ⟨huz,fun hm ↦ hnot (lift_mem_used (P := Q) E.toHom hm)⟩

noncomputable def credit (w : ℕ → ℝ) (d : ℕ) : ℝ := ∑ i ∈ Finset.range (d+1), w i
noncomputable def bank [Fintype V] (w : ℕ → ℝ) (G : SimpleGraph V) : ℝ := ∑ x, credit w (G.degree x)
noncomputable def live [Fintype V] (G : SimpleGraph V) : Finset V := Finset.univ.filter (fun x ↦ 0 < G.degree x)
noncomputable def fund [Fintype V] (C : ℕ) (w : ℕ → ℝ) (G : SimpleGraph V) : ℝ :=
  bank w G + (8*C : ℕ) * ((live G).card : ℝ)

theorem credit_mono {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) : Monotone (credit w) := by
  intro d d' h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h 1))
    (fun x _ _ ↦ hn x)

theorem credit_gain {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) {d k : ℕ} (hk : k < d) :
    w d + credit w k ≤ credit w d := by
  rw [credit, credit, Finset.sum_range_succ _ d, add_comm]
  exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun x _ _ ↦ hn x)) _

theorem bank_mono [Fintype V] {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) {J : SimpleGraph V} (h : J ≤ G) :
    bank w J ≤ bank w G := Finset.sum_le_sum (fun _ _ ↦ credit_mono hn (degree_le_of_le h))

theorem live_sub [Fintype V] {J : SimpleGraph V} (h : J ≤ G) : live J ⊆ live G := by
  intro x hx
  simpa [live] using lt_of_lt_of_le (show 0 < J.degree x by simpa [live] using hx) (degree_le_of_le h)

theorem pay_local [Fintype V] {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) {P : Blocks V} {T : Finset V} {C}
    (hc : P.card ≤ (8*C)*T.card) (hp : ∀ x ∈ T, 0 < G.degree x ∧ (rest G P).IsIsolated x) :
    (P.card : ℝ) + fund C w (rest G P) ≤ fund C w G := by
  have hle : rest G P ≤ G := G.deleteEdges_le _
  have hdis : Disjoint T (live (rest G P)) := Finset.disjoint_left.mpr (by
    intro x hx; simp [live,(hp x hx).2.degree_eq_zero])
  have hsub : T ∪ live (rest G P) ⊆ live G := Finset.union_subset (by
    intro x hx; simpa [live] using (hp x hx).1) (live_sub hle)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at h
  have hcharge : P.card + (8*C)*(live (rest G P)).card ≤ (8*C)*(live G).card := calc
    _ ≤ (8*C)*(T.card+(live (rest G P)).card) := by simpa [Nat.mul_add] using Nat.add_le_add_right hc ((8*C)*(live (rest G P)).card)
    _ ≤ _ := Nat.mul_le_mul_left _ h
  have h' : (P.card:ℝ) + (8*C:ℕ)*((live (rest G P)).card:ℝ) ≤ (8*C:ℕ)*((live G).card:ℝ) := by
    exact_mod_cast hcharge
  unfold fund; linarith [bank_mono hn hle]

theorem pay_heavy [Fintype V] {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) {r} {p : G.Walk r r}
    (hp : p.IsCycle) (heavy : 1 ≤ ∑ x ∈ p.support.toFinset, w (G.degree x)) (C : ℕ) :
    let P : Blocks V := {p.toSubgraph.edgeSet}
    rest G P < G ∧ (P.card : ℝ) + fund C w (rest G P) ≤ fund C w G := by
  let P : Blocks V := {p.toSubgraph.edgeSet}
  let J := rest G P
  have hle : J ≤ G := G.deleteEdges_le _
  have hstrict {x} (hx : x ∈ p.support) : J.degree x < G.degree x := by
    have hncard := hp.ncard_neighborSet_toSubgraph_eq_two hx
    obtain ⟨y,hy⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hncard]; decide)
    have hsub : J.neighborFinset x ⊆ G.neighborFinset x := fun _ hyJ ↦
      (G.mem_neighborFinset _ _).mpr (hle ((J.mem_neighborFinset _ _).mp hyJ))
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨y,?_,?_⟩)
    · exact (G.mem_neighborFinset _ _).mpr (p.toSubgraph.adj_sub hy)
    · intro hyJ
      have hadj : (G.deleteEdges (used P)).Adj x y := (J.mem_neighborFinset _ _).mp hyJ
      apply (deleteEdges_adj.mp hadj).2
      exact Set.mem_iUnion₂.mpr ⟨p.toSubgraph.edgeSet,Finset.mem_singleton_self _,hy⟩
  have hr := hstrict p.start_mem_support
  change J < G ∧ _
  refine ⟨lt_of_le_of_ne hle (by intro he; rw [he] at hr; exact (lt_irrefl _ hr)),?_⟩
  have hsum : (∑ x ∈ p.support.toFinset, w (G.degree x)) + bank w J ≤ bank w G := by
    have heq : ∑ x, (if x ∈ p.support.toFinset then w (G.degree x) else 0) =
          ∑ x ∈ p.support.toFinset, w (G.degree x) := by
      rw [← Finset.sum_filter]; congr 1; ext; simp
    rw [← heq, bank, bank, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _; split_ifs with hx
    · exact credit_gain hn (hstrict (List.mem_toFinset.mp hx))
    · simpa using credit_mono hn (degree_le_of_le (v := x) hle)
  have hlive : ((live J).card:ℝ) ≤ (live G).card := by exact_mod_cast Finset.card_le_card (live_sub hle)
  change ((P.card:ℝ) + fund C w J) ≤ fund C w G
  simp only [P,Finset.card_singleton,Nat.cast_one,fund]
  linarith [mul_le_mul_of_nonneg_left hlive (show (0:ℝ) ≤ (8*C:ℕ) by positivity)]
/-- Assembly by literal edge ownership. A piece left over after deleting `P`
is disjoint from every piece in `P`, not merely distinct as a subgraph. -/
theorem glue {P Q : Blocks V} (hp : Packing G P) (hq : Packing (rest G P) Q)
    (hall : used Q = (rest G P).edgeSet) : Packing G (P ∪ Q) ∧ used (P ∪ Q) = G.edgeSet := by
  have hle : rest G P ≤ G := G.deleteEdges_le _
  have cross {s t} (hs : s ∈ P) (ht : t ∈ Q) : Disjoint s t := Set.disjoint_left.mpr (by
    intro e hes het
    have he := (hq.1 t ht).subset het
    change e ∈ (G.deleteEdges (used P)).edgeSet at he
    rw [edgeSet_deleteEdges] at he
    exact he.2 (Set.mem_iUnion₂.mpr ⟨s,hs,hes⟩))
  have hpack : Packing G (P ∪ Q) := by
    refine ⟨?_,?_⟩
    · intro s hs; rcases Finset.mem_union.mp hs with h | h
      · exact hp.1 _ h
      · exact (hq.1 _ h).mono hle
    · intro s hs t ht hne
      rcases Finset.mem_union.mp hs with hs | hs <;> rcases Finset.mem_union.mp ht with ht | ht
      · exact hp.2 hs ht hne
      · exact cross hs ht
      · exact (cross ht hs).symm
      · exact hq.2 hs ht hne
  refine ⟨hpack,Set.Subset.antisymm (used_sub hpack) ?_⟩
  intro e he
  by_cases h : e ∈ used P
  · obtain ⟨s,hs,hes⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_union_left _ hs,hes⟩
  · have heQ : e ∈ used Q := by rw [hall,rest,edgeSet_deleteEdges]; exact ⟨he,h⟩
    obtain ⟨s,hs,hes⟩ := Set.mem_iUnion₂.mp heQ
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_union_right _ hs,hes⟩

theorem finished [Fintype V] {P : Blocks V} (hp : Packing G P) (hc : used P = G.edgeSet) :
    OrdinaryAt G P.card := by
  choose f hf heq using fun s : P ↦ hp.1 s.val s.prop
  let D := P.attach.image f
  have hD {J} : J ∈ D ↔ ∃ s : P, f s = J := by simp [D]
  refine ⟨D,?_,?_,Finset.card_image_le.trans (by simp)⟩
  · intro J hJ; obtain ⟨s,rfl⟩ := hD.mp hJ; exact hf s
  · intro e he
    obtain ⟨s,hs,hes⟩ := Set.mem_iUnion₂.mp (hc.symm ▸ he)
    let a : P := ⟨s,hs⟩
    refine ⟨f a,⟨hD.mpr ⟨a,rfl⟩,?_⟩,?_⟩
    · rw [heq]; exact hes
    · rintro J ⟨hJ,heJ⟩; obtain ⟨t,rfl⟩ := hD.mp hJ
      rw [heq] at heJ
      apply congrArg f; apply Subtype.ext; by_contra hne
      exact Set.disjoint_left.mp (hp.2 t.prop a.prop hne) heJ hes

/-- The reduction with an explicit real budget at *every* graph order. -/
theorem linear_packing [Fintype V] {scale : ℕ → ℕ → Prop} {C : ℕ} (loc : Local.{u} scale C)
    {w : ℕ → ℝ} (hn : ∀ i, 0 ≤ w i) (hw : ∀ i, w i < 1)
    (test : ∀ b d : ℕ, 0 < d → d < b → (b:ℝ)*w d ≤ 24 → scale b d) (G : SimpleGraph V) :
    ∃ P : Blocks V, Packing G P ∧ used P = G.edgeSet ∧ (P.card:ℝ) ≤ fund C w G := by
  induction G using (measure (fun H : SimpleGraph V ↦ H.edgeFinset.card)).wf.induction with
  | h G ih =>
    by_cases he : ∃ x y, G.Adj x y
    · suffices step : ∃ P : Blocks V, Packing G P ∧ rest G P < G ∧
            (P.card:ℝ) + fund C w (rest G P) ≤ fund C w G by
        obtain ⟨P,hp,hlt,hpay⟩ := step
        obtain ⟨Q,hq,hfull,hbound⟩ := ih (rest G P) (Finset.card_lt_card (edgeFinset_strict_mono hlt))
        obtain ⟨hun,hunfull⟩ := glue hp hq hfull
        exact ⟨_,hun,hunfull,(by exact_mod_cast Finset.card_union_le P Q : ((P ∪ Q).card:ℝ) ≤ P.card+Q.card).trans
          (by linarith)⟩
      by_cases light : Light G (fun x ↦ w (G.degree x))
      · obtain ⟨P,T,hpack,ht,hcost,hT⟩ := fromLocal loc hn hw test light he
        obtain ⟨x,hx⟩ := ht
        obtain ⟨hpos,hiso⟩ := hT x hx
        refine ⟨P,hpack,lt_of_le_of_ne (G.deleteEdges_le _) ?_,pay_local hn hcost hT⟩
        intro heq
        have hh : ¬G.IsIsolated x := (G.degree_pos x).mp hpos
        exact hh (heq ▸ hiso)
      · unfold Light at light
        push Not at light
        obtain ⟨r,p,hp,hbig⟩ := light
        refine ⟨{p.toSubgraph.edgeSet},?_,pay_heavy hn hp hbig C⟩
        exact ⟨by simpa [Atom] using (show Atom G p.toSubgraph.edgeSet from
          ⟨p.toSubgraph,Or.inl ⟨r,p,hp,rfl⟩,rfl⟩),by simp⟩
    · have hb : G = ⊥ := bot_unique (fun x y hxy ↦ (he ⟨x,y,hxy⟩).elim)
      subst G
      refine ⟨∅,by simp [Packing], by simp [used],?_⟩
      simp only [Finset.card_empty,Nat.cast_zero,fund]
      have hbank : 0 ≤ bank w (⊥ : SimpleGraph V) := Finset.sum_nonneg (fun x _ ↦
        Finset.sum_nonneg (fun i _ ↦ hn i))
      positivity

/-- A local-only sufficient condition for the exact spec (at any universe).
The weights need not be monotone. Summability is used only for the bound on
the starting bank; `test` converts inverse weight to the chosen degree scale. -/
theorem spec_of_local {scale : ℕ → ℕ → Prop} {C : ℕ} (loc : Local.{u} scale C)
    {w : ℕ → ℝ} (hs : Summable w) (hn : ∀ i, 0 ≤ w i) (hw : ∀ i, w i < 1)
    (test : ∀ b d : ℕ, 0 < d → d < b → (b:ℝ)*w d ≤ 24 → scale b d) :
    Erdos184Audit.Ordinary.{u} := by
  obtain ⟨K,hK⟩ := exists_nat_ge ((∑' i, w i) + (8*C:ℕ))
  refine ⟨K,?_⟩
  intro V _ _ G
  obtain ⟨P,hp,hfull,hbound⟩ := linear_packing loc hn hw test G
  obtain ⟨D,hD,hc,hcard⟩ := finished hp hfull
  refine ⟨D,hD,hc,hcard.trans ?_⟩
  have hbank : bank w G ≤ (Fintype.card V:ℝ)*(∑' i, w i) := calc
    _ ≤ ∑ _ : V, (∑' i, w i) := Finset.sum_le_sum (fun x _ ↦
      hs.sum_le_tsum (Finset.range (G.degree x+1)) (fun i _ ↦ hn i))
    _ = _ := by simp
  have hact : ((live G).card:ℝ) ≤ Fintype.card V := by exact_mod_cast (live G).card_le_univ
  have hbud : (P.card:ℝ) ≤ (K:ℝ) * Fintype.card V := hbound.trans <| calc
    _ ≤ (∑' i, w i)*(Fintype.card V:ℝ) + (8*C:ℕ)*(Fintype.card V:ℝ) := by
      unfold fund
      rw [mul_comm (∑' i, w i)]
      exact add_le_add hbank (mul_le_mul_of_nonneg_left hact (by positivity))
    _ = _ := (add_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  exact_mod_cast hbud

end Weighted184
