import FormalConjecturesUtil

/-! # Extracting disjoint parcels of common roots

Suppose `T a` lists possible companions of a root `a`, symmetrically, with uniformly
bounded list sizes. If many wedges `(a,x,y)` have at least `t` common roots in
`T a`, we find disjoint sets of `t` roots, each with an owner in the set, whose
incidences with vertices of the graph have positive density at the `n^(3/2)` scale.
All estimates here are finite counts.
-/

open Finset SimpleGraph
namespace Erdos713.Bundles

section Greedy

variable {I V : Type*}

open scoped Classical in
/-- Weighted greedy packing for a family of nonempty blocks with bounded overlap degree. -/
theorem extract_disjoint {D : ℕ} (U : Finset I) (S : I → Finset V) (w : I → ℕ)
    (hself : ∀ i ∈ U, (S i).Nonempty)
    (hD : ∀ i ∈ U, #(U.filter fun j ↦ ¬Disjoint (S i) (S j)) ≤ D) :
    ∃ J ⊆ U, (J : Set I).PairwiseDisjoint S ∧ (∑ i ∈ U, w i) ≤ D * ∑ i ∈ J, w i := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hU|hU
    · subst U; exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨i, hi, hiMax⟩ := U.exists_max_image w hU
    let N := U.filter fun j ↦ ¬Disjoint (S i) (S j)
    have hN : N ⊆ U := filter_subset _ _
    have hiN : i ∈ N := by
      obtain ⟨v,hv⟩ := hself i hi
      exact mem_filter.mpr ⟨hi, not_disjoint_iff.mpr ⟨v, hv, hv⟩⟩
    let U' := U \ N
    have hU' : U' ⊆ U := sdiff_subset
    have hlt : U' ⊂ U := sdiff_ssubset hN ⟨i,hiN⟩
    obtain ⟨J, hJs, hp, hw⟩ := ih U' hlt (fun j hj ↦ hself j (hU' hj))
      (fun j hj ↦ le_trans (card_le_card (filter_subset_filter _ hU')) (hD j (hU' hj)))
    have hiJ : i ∉ J := fun h ↦ (mem_sdiff.mp (hJs h)).2 hiN
    refine ⟨insert i J, insert_subset hi (hJs.trans hU'), ?_, ?_⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]; refine ⟨hp, fun j hj _ ↦ ?_⟩
      by_contra! hd
      exact (mem_sdiff.mp (hJs hj)).2 (mem_filter.mpr ⟨hU' (hJs hj), hd⟩)
    · have hs : (∑ j ∈ N, w j) ≤ D * w i := calc
        _ ≤ ∑ _j ∈ N, w i := sum_le_sum fun j hj ↦ hiMax j (hN hj)
        _ = #N * w i := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hD i hi)
      rw [← sum_sdiff (f := w) hN, sum_insert hiJ, Nat.mul_add]
      exact le_trans (Nat.add_le_add hw hs) (le_of_eq (add_comm _ _))

end Greedy

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- Common neighborhood, with no restriction on the size of the input set. -/
noncomputable def common (G : SimpleGraph V) (S : Finset V) : Finset V :=
  univ.filter fun x ↦ ∀ a ∈ S, G.Adj a x

@[simp] theorem mem_common {G : SimpleGraph V} {S : Finset V} {x : V} :
    x ∈ common G S ↔ ∀ a ∈ S, G.Adj a x := by classical simp [common]

/-- A feasible labelled parcel is a `t`-set within the owner's list containing the owner. -/
def feasible (T : V → Finset V) (t : ℕ) (i : V × Finset V) : Prop :=
  i.1 ∈ i.2 ∧ i.2 ⊆ T i.1 ∧ #i.2 = t

open scoped Classical in
noncomputable def candidates (T : V → Finset V) (t : ℕ) : Finset (V × Finset V) :=
  univ.filter (feasible T t)

@[simp] theorem mem_candidates {T : V → Finset V} {t : ℕ} {i : V × Finset V} :
    i ∈ candidates T t ↔ feasible T t i := by classical simp [candidates]

open scoped Classical in
/-- For each feasible parcel there are at most `t*b*2^b` candidates intersecting it. -/
lemma candidates_conflict_bound {T : V → Finset V} {t b : ℕ}
    (hT : ∀ a v, v ∈ T a → a ∈ T v) (hb : ∀ a, #(T a) ≤ b)
    {i : V × Finset V} (hi : i ∈ candidates T t) :
    #((candidates T t).filter fun j ↦ ¬Disjoint i.2 j.2) ≤ t*b*2^b := by
  classical
  let poss (a : V) := (T a).powerset.image (Prod.mk a)
  have hsub : (candidates T t).filter (fun j ↦ ¬Disjoint i.2 j.2) ⊆
      (i.2.biUnion T).biUnion poss := by
    intro j hj
    obtain ⟨hjT, hd⟩ := mem_filter.mp hj
    obtain ⟨v, hvi, hvj⟩ := not_disjoint_iff.mp hd
    obtain ⟨_, hjs, _⟩ := mem_candidates.mp hjT
    exact mem_biUnion.mpr ⟨j.1, mem_biUnion.mpr ⟨v,hvi,hT _ _ (hjs hvj)⟩,
      mem_image.mpr ⟨j.2, mem_powerset.mpr hjs, rfl⟩⟩
  have hp a : #(poss a) ≤ 2^b := calc
    _ ≤ #(T a).powerset := card_image_le
    _ = _ := card_powerset _
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (hb a)
  have ht : #(i.2.biUnion T) ≤ t*b := by
    rw [← (mem_candidates.mp hi).2.2]; exact card_biUnion_le_card_mul _ _ _ fun a _ ↦ hb a
  exact (card_le_card hsub).trans <| (card_biUnion_le_card_mul _ _ _ fun a _ ↦ hp a).trans
    (Nat.mul_le_mul_right _ ht)

open scoped Classical in
noncomputable def commonLocal (G : SimpleGraph V) (T : V → Finset V) (a x y : V) : Finset V :=
  (T a).filter fun z ↦ G.Adj z x ∧ G.Adj z y

@[simp] theorem mem_commonLocal {G : SimpleGraph V} {T : V → Finset V} {a x y z : V} :
    z ∈ commonLocal G T a x y ↔ z ∈ T a ∧ G.Adj z x ∧ G.Adj z y := by classical simp [commonLocal]

open scoped Classical in
/-- Captured ordered wedges. Equal leaves are included in this estimate. -/
noncomputable def capturedWedges (G : SimpleGraph V) (T : V → Finset V) (t : ℕ) : Finset (V × V × V) :=
  univ.filter fun ⟨a,x,y⟩ ↦ G.Adj a x ∧ G.Adj a y ∧ t ≤ #(commonLocal G T a x y)

@[simp] theorem mem_capturedWedges {G : SimpleGraph V} {T : V → Finset V} {t : ℕ} {a x y : V} :
    (a,x,y) ∈ capturedWedges G T t ↔ G.Adj a x ∧ G.Adj a y ∧ t ≤ #(commonLocal G T a x y) := by
  classical simp [capturedWedges]

open scoped Classical in
lemma captured_count_le (G : SimpleGraph V) (T : V → Finset V) {t d : ℕ}
    (ht : 0 < t) (hself : ∀ a, a ∈ T a) (hd : ∀ a, G.degree a ≤ d) :
    #(capturedWedges G T t) ≤ d * ∑ i ∈ candidates T t, #(common G i.2) := by
  classical
  let box (i : V × Finset V) := (common G i.2) ×ˢ (common G i.2)
  let wedgeBox i := (box i).image (Prod.mk i.1)
  have hsub : capturedWedges G T t ⊆ (candidates T t).biUnion wedgeBox := by
    rintro ⟨a,x,y⟩ h
    obtain ⟨hx,hy,hc⟩ := mem_capturedWedges.mp h
    have ha : {a} ⊆ commonLocal G T a x y := singleton_subset_iff.mpr (mem_commonLocal.mpr ⟨hself a,hx,hy⟩)
    obtain ⟨S,haS,hS,hSc⟩ := exists_subsuperset_card_eq ha (by simpa using (show 1 ≤ t by omega)) hc
    have hS' (z) (hz : z ∈ S) := mem_commonLocal.mp (hS hz)
    exact mem_biUnion.mpr ⟨(a,S), mem_candidates.mpr ⟨singleton_subset_iff.mp haS, fun _ h ↦ (hS' _ h).1, hSc⟩,
      mem_image.mpr ⟨(x,y), mem_product.mpr ⟨mem_common.mpr fun z hz ↦ (hS' z hz).2.1,
        mem_common.mpr fun z hz ↦ (hS' z hz).2.2⟩,rfl⟩⟩
  have hbox (i) (hi : i ∈ candidates T t) : #(wedgeBox i) ≤ d * #(common G i.2) := calc
    _ ≤ #(box i) := card_image_le
    _ = #(common G i.2)*#(common G i.2) := card_product _ _
    _ ≤ _ := by
      refine Nat.mul_le_mul_right _ <| le_trans ?_ (hd i.1)
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun x hx ↦ (G.mem_neighborFinset ..).mpr (mem_common.mp hx i.1 (mem_candidates.mp hi).1)
  exact (card_le_card hsub).trans <| card_biUnion_le.trans <| (sum_le_sum hbox).trans_eq (mul_sum ..).symm

/-- Parcels used for the auxiliary bipartite graph. An owner belongs to its parcel. -/
structure Packing (T : V → Finset V) (t : ℕ) where
  parts : Finset (V × Finset V)
  good : ∀ i ∈ parts, feasible T t i
  pairwise : (parts : Set (V × Finset V)).PairwiseDisjoint Prod.snd

namespace Packing

variable {T : V → Finset V} {t : ℕ} (P : Packing T t)

lemma owner_injOn : Set.InjOn Prod.fst (P.parts : Set (V × Finset V)) := by
  rintro i hi j hj he
  by_contra hn
  have hd := Finset.disjoint_left.mp (P.pairwise hi hj hn) (P.good i hi).1
  exact hd (he ▸ (P.good j hj).1)

open scoped Classical in
noncomputable def roots := P.parts.image Prod.fst

open scoped Classical in
noncomputable def parcel (a : V) : Finset V := P.parts.biUnion fun i ↦ if i.1=a then i.2 else ∅

@[simp] lemma mem_roots {a : V} : a ∈ P.roots ↔ ∃ S, (a,S) ∈ P.parts := by
  classical
  change _ ∈ image _ _ ↔ _
  constructor
  · rintro h; obtain ⟨⟨b,S⟩,hi,rfl⟩ := mem_image.mp h; exact ⟨S,hi⟩
  · rintro ⟨S,hS⟩; exact mem_image.mpr ⟨(a,S),hS,rfl⟩

lemma parcel_eq {i : V × Finset V} (hi : i ∈ P.parts) : P.parcel i.1 = i.2 := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp hv
    by_cases he : j.1 = i.1
    · have hji := P.owner_injOn hj hi he
      simpa only [hji, if_true] using hv'
    · simp [he] at hv'
  · exact fun hv ↦ mem_biUnion.mpr ⟨i,hi,by simpa using hv⟩

lemma parcel_good {a : V} (ha : a ∈ P.roots) : feasible T t (a, P.parcel a) := by
  obtain ⟨S,hS⟩ := P.mem_roots.mp ha
  simpa only [P.parcel_eq (i := (a,S)) hS] using P.good (a,S) hS

lemma parcel_pairwise : (P.roots : Set V).PairwiseDisjoint P.parcel := by
  intro a ha b hb hn
  obtain ⟨S,hS⟩ := P.mem_roots.mp ha
  obtain ⟨R,hR⟩ := P.mem_roots.mp hb
  have hSR : (a,S) ≠ (b,R) := fun h ↦ hn (congrArg Prod.fst h)
  change Disjoint (P.parcel a) (P.parcel b)
  rw [show P.parcel a = S from P.parcel_eq hS, show P.parcel b = R from P.parcel_eq hR]
  exact P.pairwise hS hR hSR

open scoped Classical in
/-- Bundle-to-vertex incidences, with the first and second entries treated as different sorts. -/
noncomputable def edges (G : SimpleGraph V) : Finset (V × V) :=
  P.roots.biUnion fun a ↦ {a} ×ˢ common G (P.parcel a)

@[simp] lemma mem_edges {G : SimpleGraph V} {a x : V} :
    (a,x) ∈ P.edges G ↔ a ∈ P.roots ∧ x ∈ common G (P.parcel a) := by
  classical simp [edges]

lemma card_edges (G : SimpleGraph V) : #(P.edges G) = ∑ i ∈ P.parts, #(common G i.2) := by
  classical
  have hd : (P.roots : Set V).PairwiseDisjoint (fun a ↦ ({a} : Finset V) ×ˢ common G (P.parcel a)) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    rintro ⟨c,y⟩ hc hc'; simp only [mem_product, mem_singleton] at hc hc'
    exact hab (hc.1.symm.trans hc'.1)
  unfold edges
  rw [card_biUnion hd]
  simp only [card_product, card_singleton, one_mul]
  rw [roots, sum_image P.owner_injOn]
  exact sum_congr rfl fun i hi ↦ by rw [P.parcel_eq hi]

/-- Every auxiliary incidence is an actual edge at the same two vertex labels.
This domination transfers *both* degree and both pair-codegree truncations. -/
lemma adj_of_mem_edges {G : SimpleGraph V} {a x : V} (h : (a,x) ∈ P.edges G) : G.Adj a x := by
  obtain ⟨ha,hx⟩ := P.mem_edges.mp h
  exact mem_common.mp hx a (P.parcel_good ha).1

end Packing

open scoped Classical in
/-- Quantitative extraction of a disjoint bundle graph. For a bounded-degree graph
with degree `O(sqrt(n))` this incurs only a constant density loss when the input
has order `n^2` captured wedges. -/
theorem extract_packing (G : SimpleGraph V) (T : V → Finset V) {t d b : ℕ}
    (ht : 0 < t) (hself : ∀ a, a ∈ T a) (hT : ∀ a z, z ∈ T a → a ∈ T z)
    (hb : ∀ a, #(T a) ≤ b) (hd : ∀ a, G.degree a ≤ d) :
    ∃ (P : Packing T t), #(capturedWedges G T t) ≤ d * (t*b*2^b) * #(P.edges G) := by
  classical
  let U := candidates T t
  let w (i : V × Finset V) := #(common G i.2)
  obtain ⟨J,hJ,hpair,hw⟩ := extract_disjoint U Prod.snd w
    (fun i hi ↦ ⟨i.1, (mem_candidates.mp hi).1⟩)
    (fun _ hi ↦ candidates_conflict_bound hT hb hi)
  let P : Packing T t := ⟨J,fun _ hi ↦ mem_candidates.mp (hJ hi),hpair⟩
  refine ⟨P, ?_⟩
  rw [P.card_edges, Nat.mul_assoc]
  exact (captured_count_le G T ht hself hd).trans (Nat.mul_le_mul_left _ hw)

namespace Packing

variable {T : V → Finset V} {t : ℕ} (P : Packing T t)

open scoped Classical in
/-- A fixed coloring retains the edges all of whose root parcel is red and whose plain
endpoint is blue. -/
noncomputable def cutEdges (E : Finset (V × V)) (red : Finset V) : Finset (V × V) :=
  E.filter fun ax ↦ P.parcel ax.1 ⊆ red ∧ ax.2 ∉ red

open scoped Classical in
lemma cut_count (G : SimpleGraph V) {ax : V × V} (h : ax ∈ P.edges G) :
    #({R : Finset V | P.parcel ax.1 ⊆ R ∧ ax.2 ∉ R} : Finset (Finset V)) =
      2^(Fintype.card V - 1 - t) := by
  classical
  obtain ⟨a,x⟩ := ax
  obtain ⟨ha,hx⟩ := P.mem_edges.mp h
  have hxS : x ∉ P.parcel a := fun he ↦ G.loopless.irrefl _ (mem_common.mp hx x he)
  have hSs : P.parcel a ⊆ univ.erase x := fun v hv ↦ mem_erase.mpr ⟨fun he ↦ hxS (he ▸ hv),mem_univ _⟩
  have heq : ({R : Finset V | P.parcel a ⊆ R ∧ x ∉ R} : Finset (Finset V)) = Icc (P.parcel a) (univ.erase x) := by
    ext R
    simp only [mem_filter, mem_univ, true_and, mem_Icc]
    exact and_congr_right fun _ ↦ ⟨fun hx' v hv ↦ mem_erase.mpr ⟨fun he ↦ hx' (he ▸ hv),mem_univ _⟩,
      fun hs hx' ↦ (mem_erase.mp (hs hx')).1 rfl⟩
  rw [heq, card_Icc_finset hSs, (P.parcel_good ha).2.2, card_erase_of_mem (mem_univ x), card_univ]

/-- Split into disjoint vertex roles at a cost of at most `2^(t+1)` in incidences, even
though each incidence constrains *all* `t` vertices of its root parcel. -/
theorem exists_cut (G : SimpleGraph V) (E : Finset (V × V)) (hE : E ⊆ P.edges G) :
    ∃ R, #E ≤ 2^(t+1) * #(P.cutEdges E R) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅, by simp⟩
  obtain ⟨R,_,hm⟩ := (univ : Finset (Finset V)).exists_max_image (fun R ↦ #(P.cutEdges E R)) univ_nonempty
  refine ⟨R, ?_⟩
  let n := Fintype.card V
  let k := n-1-t
  have he (ax) (ha : ax ∈ E) : (∑ R : Finset V, if P.parcel ax.1 ⊆ R ∧ ax.2 ∉ R then 1 else 0) = 2^k := by
    rw [← card_filter]; exact P.cut_count G (hE ha)
  have hsum : #E * 2^k = ∑ R : Finset V, #(P.cutEdges E R) := calc
    _ = ∑ _ ∈ E, 2^k := by simp
    _ = ∑ ax ∈ E, ∑ R : Finset V, if P.parcel ax.1 ⊆ R ∧ ax.2 ∉ R then 1 else 0 :=
      sum_congr rfl fun ax ha ↦ (he ax ha).symm
    _ = _ := by rw [sum_comm]; simp only [cutEdges,card_filter]
  have hn : t+1 ≤ n := by
    obtain ⟨⟨a,x⟩,hax⟩ := hne
    obtain ⟨ha,hx⟩ := P.mem_edges.mp (hE hax)
    have hxS : x ∉ P.parcel a := fun he ↦ G.loopless.irrefl _ (mem_common.mp hx x he)
    have hh := card_le_univ (insert x (P.parcel a))
    rwa [card_insert_of_notMem hxS, (P.parcel_good ha).2.2] at hh
  have hk : 2^n = 2^(t+1)*2^k := by rw [← pow_add]; congr 1; dsimp [k]; omega
  have h := sum_le_card_nsmul univ (fun R ↦ #(P.cutEdges E R)) _ hm
  rw [← hsum, card_univ, Fintype.card_finset, nsmul_eq_mul] at h
  change #E * 2^k ≤ 2^n * #(P.cutEdges E R) at h
  rw [hk, mul_right_comm (2^(t+1))] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

open scoped Classical in
/-- Delete sparse rows and separate all parcel vertices from the other vertex role. -/
theorem exists_clean_edges (G : SimpleGraph V) (m : ℕ) :
    ∃ (R : Finset V) (D : Finset (V × V)),
      #(P.edges G) ≤ 2^(t+1)*#D + Fintype.card V*m ∧
      ∀ ax ∈ D, ax ∈ P.edges G ∧ P.parcel ax.1 ⊆ R ∧ ax.2 ∉ R ∧ m ≤ #(common G (P.parcel ax.1)) := by
  classical
  let big (ax : V × V) := m ≤ #(common G (P.parcel ax.1))
  let E := (P.edges G).filter big
  have hEs : E ⊆ P.edges G := filter_subset _ _
  let row (a : V) : Finset (V × V) := if a ∈ P.roots ∧ #(common G (P.parcel a)) < m then
    {a} ×ˢ common G (P.parcel a) else ∅
  have hsmall : #(P.edges G \ E) ≤ Fintype.card V * m := by
    suffices P.edges G \ E ⊆ univ.biUnion row by
      exact (card_le_card this).trans ((card_biUnion_le_card_mul _ _ _ fun a _ ↦ by
        dsimp [row]; split_ifs with h
        · simpa only [card_product,card_singleton,one_mul] using h.2.le
        · simp).trans_eq (by rw [card_univ]))
    rintro ⟨a,x⟩ h
    obtain ⟨hax,hn⟩ := mem_sdiff.mp h
    obtain ⟨ha,hx⟩ := P.mem_edges.mp hax
    have hh : #(common G (P.parcel a)) < m := lt_of_not_ge fun h' ↦ hn (mem_filter.mpr ⟨hax,h'⟩)
    exact mem_biUnion.mpr ⟨a,mem_univ _,by simpa only [row, if_pos (And.intro ha hh), mem_product, mem_singleton, true_and] using hx⟩
  obtain ⟨R,hr⟩ := P.exists_cut G E hEs
  refine ⟨R, P.cutEdges E R, ?_, ?_⟩
  · rw [← card_sdiff_add_card_eq_card hEs, add_comm]
    exact Nat.add_le_add hr hsmall
  · rintro ax hh
    obtain ⟨he,hS,hx⟩ := mem_filter.mp hh
    exact ⟨hEs he,hS,hx,(mem_filter.mp he).2⟩

end Packing

end Erdos713.Bundles
