import Submission.EG.Contracts

/-!
# A balanced separator from a circumference bound

Grow a path into a component containing more than half the vertices, storing the
path in reverse order. Once removing its new endpoint leaves only light components
inside that component, their external neighbours are covered by the endpoint and
a short initial segment of the stored path: any farther attachment closes a long
simple cycle. We then group light components to get the two sides.
-/

namespace EG.Separator

abbrev Adj (E : Edges ℕ) (x y : ℕ) : Prop := s(x,y) ∈ E

lemma adj_symm {E : Edges ℕ} {x y : ℕ} (h : Adj E x y) : Adj E y x := by
  unfold Adj at *
  rwa [Sym2.eq_swap]

/-- The simple graph on an explicit finite domain. -/
def graph (E : Edges ℕ) (D : Finset ℕ) : SimpleGraph D where
  Adj x y := Adj E x y ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- The component of `a` in the domain `D`, as a finset of original labels. -/
noncomputable def component (E : Edges ℕ) (D : Finset ℕ) (a : D) : Finset ℕ := by
  classical
  exact D.filter fun x => ∃ hx : x ∈ D, (graph E D).Reachable a ⟨x, hx⟩

variable {E : Edges ℕ} {D H S : Finset ℕ} {a : D}

lemma component_subset : component E D a ⊆ D := by
  classical
  exact Finset.filter_subset _ _

lemma mem_component {x : D} : x.val ∈ component E D a ↔ (graph E D).Reachable a x := by
  classical
  simp [component, x.property]

lemma mem_component_self : a.val ∈ component E D a := mem_component.mpr .rfl

/-- A union of components relative to the ambient domain `D`. -/
def Closed (E : Edges ℕ) (D A : Finset ℕ) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ D → Adj E x y → y ∈ A

lemma component_closed : Closed E D (component E D a) := by
  intro x hx y hy hxy
  by_cases heq : x = y
  · simpa [← heq] using hx
  let u : D := ⟨x, component_subset hx⟩
  let v : D := ⟨y, hy⟩
  have he : (graph E D).Adj u v := ⟨hxy, fun huv => heq (congrArg Subtype.val huv)⟩
  exact (mem_component (x := v)).mpr (((mem_component (x := u)).mp hx).trans he.reachable)

/-- Simple paths inside a component, in the list representation of the contracts. -/
def Linked (E : Edges ℕ) (H : Finset ℕ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, ∃ p : List ℕ,
    p.head? = some x ∧ p.getLast? = some y ∧ p.Nodup ∧ p.IsChain (Adj E) ∧
    ∀ v ∈ p, v ∈ H

lemma component_linked : Linked E (component E D a) := by
  intro x hx y hy
  let u : D := ⟨x, component_subset hx⟩
  let v : D := ⟨y, component_subset hy⟩
  have hu := (mem_component (x := u)).mp hx
  have hv := (mem_component (x := v)).mp hy
  obtain ⟨p, hp⟩ := (hu.symm.trans hv).exists_isPath
  refine ⟨p.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head p.support_ne_nil, p.head_support]
    rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
    rfl
  · exact (List.nodup_map_iff Subtype.val_injective).mpr hp.support_nodup
  · exact List.isChain_map_of_isChain Subtype.val (fun _ _ he => he.1) p.isChain_adj_support
  · intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
    exact mem_component.mpr (hu.trans (p.takeUntil b hb).reachable)

/-- A relatively closed set containing one vertex of a linked set contains them all. -/
lemma Linked.propagate (hl : Linked E H) {A : Finset ℕ} (hc : Closed E H A)
    {x y : ℕ} (hx : x ∈ H) (hxA : x ∈ A) (hy : y ∈ H) : y ∈ A := by
  obtain ⟨p, ph, pe, _, pc, ps⟩ := hl x hx y hy
  have pc' : p.IsChain (fun u v => Adj E u v ∧ v ∈ H) :=
    pc.imp_of_mem_imp fun _ v _ hv huv => ⟨huv, ps v hv⟩
  apply List.IsChain.induction (fun z => z ∈ A) p pc'
    (fun _ _ huv hu => hc hu huv.2 huv.1) (fun hn => ?_) y
  · exact List.mem_of_getLast? pe
  · simpa [List.head_of_head?_eq_some ph] using hxA

/-- Every component left by deleting `w` in a linked set touches `w`. -/
lemma Linked.touches (hl : Linked E H) {w : ℕ} (hw : w ∈ H) (z : H.erase w) :
    ∃ v ∈ component E (H.erase w) z, Adj E v w := by
  by_contra! h
  have hc : Closed E H (component E (H.erase w) z) := by
    intro x hx y hy hxy
    by_cases hEq : y = w
    · subst y
      exact False.elim (h x hx hxy)
    · exact component_closed hx (Finset.mem_erase.mpr ⟨hEq, hy⟩) hxy
  have hm := hl.propagate hc (Finset.mem_erase.mp z.property).2 mem_component_self hw
  exact (Finset.mem_erase.mp (component_subset hm)).1 rfl

/-- Consecutive adjacencies give exactly what we need of `pathEdges`. -/
lemma pathEdges_subset_of_chain {l : List ℕ} (h : l.IsChain (Adj E)) : pathEdges l ⊆ E := by
  induction h with
  | nil => simp [pathEdges]
  | singleton x => simp [pathEdges]
  | @cons_cons x y l hxy _ ih =>
    intro e he
    change e ∈ (s(x,y) :: List.zipWith (fun u v => s(u,v)) (y :: l) l).toFinset at he
    rcases List.mem_cons.mp (List.mem_toFinset.mp he) with rfl | h
    · exact hxy
    · exact ih (List.mem_toFinset.mpr h)

/-- If the new endpoint `w` lies in `H`, a contact from `H` back to the old
path must be near its top. Otherwise the path segment, a simple path inside
`H`, and the contact edge form a cycle forbidden by `CircAtMost`. -/
lemma contact_near_top {t w x y : ℕ} {P : List ℕ} (hcirc : CircAtMost E t)
    (hlink : Linked E H) (hw : w ∈ H) (hx : x ∈ H) (hy : y ∈ P)
    (hn : P.Nodup) (hpath : (w :: P).IsChain (Adj E)) (hoff : ∀ z ∈ P, z ∉ H)
    (hxy : Adj E x y) : y ∈ P.take (t + 1) := by
  obtain ⟨u, v, hP⟩ := List.mem_iff_append.mp hy
  let seg := u ++ [y]
  have hsplit : P = seg ++ v := by simp [seg, hP]
  have hpre : seg <+: P := ⟨v, hsplit.symm⟩
  have hseg : (w :: seg).IsChain (Adj E) := (List.isChain_cons_split.mp (hP ▸ hpath)).1
  have hlen : seg.length ≤ t + 1 := by
    by_contra! hlong
    obtain ⟨q, qh, qe, qn, qc, qs⟩ := hlink x hx w hw
    obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp qh
    let l := (x :: r) ++ seg
    have ln : l.Nodup := List.nodup_append.mpr ⟨qn, hpre.nodup hn, by
      rintro a ha b hb rfl
      exact hoff a (hpre.subset hb) (qs a ha)⟩
    have lc : l.IsChain (Adj E) := qc.append hseg.of_cons (by
      intro a ha b hb
      have ha' : w = a := by simpa [qe] using ha
      exact ha' ▸ hseg.rel_head? hb)
    have last_eq : l.getLast? = some y := by
      change ((x :: r) ++ (u ++ [y])).getLast? = some y
      rw [← List.append_assoc, List.getLast?_concat]
    have le : cycEdges l ⊆ E := by
      apply pathEdges_subset_of_chain
      change (l ++ [x]).IsChain (Adj E)
      exact lc.append (.singleton _) (by simp [last_eq, adj_symm hxy])
    have ll : l.length = r.length + 1 + seg.length := by simp only [l, List.length_append, List.length_cons]
    have := hcirc l ln (by omega) le
    omega
  apply List.take_subset_take_left P hlen
  rw [hsplit, List.take_append_length]
  exact List.mem_concat_self

/-- `D` is large enough to supply a side. All its components are light and
all its external neighbours in `S` belong to the small, disjoint set `C`. -/
structure LightRegion (E : Edges ℕ) (S : Finset ℕ) (t : ℕ) (D C : Finset ℕ) : Prop where
  domain_sub : D ⊆ S
  sep_sub : C ⊆ S
  disjoint : Disjoint D C
  boundary : ∀ ⦃x⦄, x ∈ D → ∀ ⦃y⦄, y ∈ S → Adj E x y → y ∈ D ∨ y ∈ C
  sep_card : C.card ≤ t + 2
  domain_card : S.card ≤ 4 * D.card
  light : ∀ a : D, 2 * (component E D a).card ≤ S.card

/-- `P` is the reversed old path; `w` is its new endpoint, in the heavy
component `H`. The component has no edges out except into the old path. -/
private structure SearchState (E : Edges ℕ) (S H : Finset ℕ) (w : ℕ) (P : List ℕ) : Prop where
  heavy : S.card < 2 * H.card
  sub : H ⊆ S
  linked : Linked E H
  endpoint : w ∈ H
  path_sub : ∀ z ∈ P, z ∈ S
  nodup : P.Nodup
  chain : (w :: P).IsChain (Adj E)
  off : ∀ z ∈ P, z ∉ H
  boundary : ∀ ⦃x⦄, x ∈ H → ∀ ⦃y⦄, y ∈ S → Adj E x y → y ∈ H ∨ y ∈ P

private lemma SearchState.descend {w v : ℕ} {P : List ℕ} (st : SearchState E S H w P)
    (a : H.erase w) (hheavy : S.card < 2 * (component E (H.erase w) a).card)
    (hv : v ∈ component E (H.erase w) a) (he : Adj E v w) :
    SearchState E S (component E (H.erase w) a) v (w :: P) := by
  have hsub : component E (H.erase w) a ⊆ H := component_subset.trans (Finset.erase_subset _ _)
  refine {
    heavy := hheavy
    sub := hsub.trans st.sub
    linked := component_linked
    endpoint := hv
    path_sub := ?_
    nodup := List.Nodup.cons (fun hwP => st.off w hwP st.endpoint) st.nodup
    chain := .cons_cons he st.chain
    off := ?_
    boundary := ?_ }
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact st.sub st.endpoint
    · exact st.path_sub z h
  · intro z hz hz'
    rcases List.mem_cons.mp hz with rfl | h
    · exact (Finset.mem_erase.mp (component_subset hz')).1 rfl
    · exact st.off z h (hsub hz')
  · intro x hx y hy hxy
    rcases st.boundary (hsub hx) hy hxy with hyH | hyP
    · by_cases heq : y = w
      · exact Or.inr (List.mem_cons.mpr (Or.inl heq))
      · exact Or.inl (component_closed hx (Finset.mem_erase.mpr ⟨heq, hyH⟩) hxy)
    · exact Or.inr (List.mem_cons_of_mem _ hyP)

private lemma SearchState.finish {w t : ℕ} {P : List ℕ} (st : SearchState E S H w P)
    (hcirc : CircAtMost E t) (hsize : 8 * (t+2) ≤ S.card)
    (hlight : ∀ a : H.erase w, 2 * (component E (H.erase w) a).card ≤ S.card) :
    ∃ D C, LightRegion E S t D C := by
  let Q := (P.take (t+1)).toFinset
  have hQ : ∀ ⦃z⦄, z ∈ Q → z ∈ P := fun _ hz => List.mem_of_mem_take (List.mem_toFinset.mp hz)
  refine ⟨H.erase w, insert w Q, {
    domain_sub := (Finset.erase_subset _ _).trans st.sub
    sep_sub := ?_
    disjoint := ?_
    boundary := ?_
    sep_card := ?_
    domain_card := ?_
    light := hlight }⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hm
    · exact st.sub st.endpoint
    · exact st.path_sub z (hQ hm)
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_insert.mp hz' with rfl | hm
    · exact (Finset.mem_erase.mp hz).1 rfl
    · exact st.off z (hQ hm) (Finset.mem_erase.mp hz).2
  · intro x hx y hy hxy
    have hxH := (Finset.mem_erase.mp hx).2
    rcases st.boundary hxH hy hxy with hyH | hyP
    · by_cases heq : y = w
      · exact Or.inr (Finset.mem_insert.mpr (Or.inl heq))
      · exact Or.inl (Finset.mem_erase.mpr ⟨heq, hyH⟩)
    · have hnear := contact_near_top hcirc st.linked st.endpoint hxH hyP st.nodup st.chain st.off hxy
      exact Or.inr (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hnear))
  · have hcard : Q.card ≤ t+1 := (List.toFinset_card_le _).trans (List.length_take_le _ _)
    have := Finset.card_insert_le w Q
    omega
  · have := Finset.card_erase_add_one st.endpoint
    have := st.heavy
    omega

private lemma search {H : Finset ℕ} {t w : ℕ} {P : List ℕ} (hcirc : CircAtMost E t)
    (hsize : 8 * (t+2) ≤ S.card) (st : SearchState E S H w P) :
    ∃ D C, LightRegion E S t D C := by
  classical
  by_cases hlight : ∀ a : H.erase w, 2 * (component E (H.erase w) a).card ≤ S.card
  · exact st.finish hcirc hsize hlight
  · push Not at hlight
    obtain ⟨a, ha⟩ := hlight
    obtain ⟨v, hv, he⟩ := st.linked.touches st.endpoint a
    exact search hcirc hsize (st.descend a ha hv he)
termination_by H.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_le_card component_subset) (Finset.card_erase_lt_of_mem st.endpoint)

/-- The heavy-component search either starts with all of `S` light, or ends
with a region `H.erase w` whose entire boundary fits in the separator. -/
theorem exists_light_region {t : ℕ} (hcirc : CircAtMost E t) (hsize : 8 * (t+2) ≤ S.card) :
    ∃ D C, LightRegion E S t D C := by
  classical
  by_cases hlight : ∀ a : S, 2 * (component E S a).card ≤ S.card
  · exact ⟨S, ∅, {
      domain_sub := Finset.Subset.rfl
      sep_sub := Finset.empty_subset _
      disjoint := disjoint_bot_right
      boundary := fun _ _ _ hy _ => Or.inl hy
      sep_card := by simp
      domain_card := by omega
      light := hlight }⟩
  · push Not at hlight
    obtain ⟨a, ha⟩ := hlight
    apply search hcirc hsize (H := component E S a) (w := a) (P := [])
    exact {
      heavy := ha
      sub := component_subset
      linked := component_linked
      endpoint := mem_component_self
      path_sub := by simp
      nodup := .nil
      chain := .singleton _
      off := by simp
      boundary := fun _ hx _ hy hxy => Or.inl (component_closed hx hy hxy) }

lemma Closed.union {A B : Finset ℕ} (ha : Closed E D A) (hb : Closed E D B) :
    Closed E D (A ∪ B) := by
  intro x hx y hy hxy
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ (ha h hy hxy)
  · exact Finset.mem_union_right _ (hb h hy hxy)

/-- Group whole components to get a side between one quarter and one half of
`n`. Maximize a closed set under the half bound: if it is still too small,
an omitted component either works alone or can be added. -/
theorem group_components {n : ℕ} (hd : n ≤ 4 * D.card)
    (hlight : ∀ a : D, 2 * (component E D a).card ≤ n) :
    ∃ A ⊆ D, Closed E D A ∧ n ≤ 4 * A.card ∧ 2 * A.card ≤ n := by
  classical
  let candidates := D.powerset.filter fun U => Closed E D U ∧ 2 * U.card ≤ n
  have hmem (U : Finset ℕ) : U ∈ candidates ↔ U ⊆ D ∧ Closed E D U ∧ 2 * U.card ≤ n := by
    simp [candidates]
  have h0 : (∅ : Finset ℕ) ∈ candidates := (hmem _).mpr ⟨Finset.empty_subset _, by simp [Closed], by simp⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, h0⟩
  obtain ⟨hasub, hclosed, hhalf⟩ := (hmem A).mp hA
  by_cases hquarter : n ≤ 4 * A.card
  · exact ⟨A, hasub, hclosed, hquarter, hhalf⟩
  obtain ⟨b, hb, hbA⟩ := Finset.exists_mem_notMem_of_card_lt_card (show A.card < D.card by omega)
  let a : D := ⟨b, hb⟩
  let K := component E D a
  by_cases hK : n ≤ 4 * K.card
  · exact ⟨K, component_subset, component_closed, hK, hlight a⟩
  have hU : A ∪ K ∈ candidates := (hmem _).mpr ⟨Finset.union_subset hasub component_subset,
    hclosed.union component_closed, by have := Finset.card_union_le A K; omega⟩
  have hbU : b ∈ A ∪ K := Finset.mem_union_right _ (mem_component_self (a := a))
  have hlt : A.card < (A ∪ K).card := Finset.card_lt_card <|
    (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr ⟨b, hbU, hbA⟩
  exact False.elim (hlt.not_ge (hmax _ hU))

end EG.Separator

namespace EG

/-- A graph of bounded circumference has two anticomplete quarter-sized sides
separated by at most `t + 2` vertices. -/
theorem balanced_separator : BalSep := by
  intro S E t _ hcirc hsize
  obtain ⟨D, C, reg⟩ := Separator.exists_light_region hcirc hsize
  obtain ⟨A, hAD, hclosed, hquarter, hhalf⟩ := Separator.group_components reg.domain_card reg.light
  let B := S \ (A ∪ C)
  have hAC : A ∪ C ⊆ S := Finset.union_subset (hAD.trans reg.domain_sub) reg.sep_sub
  have hdis : Disjoint (A ∪ C) B := Finset.disjoint_sdiff
  refine ⟨A, B, C, ?_, hdis.mono_left Finset.subset_union_left, reg.disjoint.mono_left hAD,
    (hdis.mono_left Finset.subset_union_right).symm, ?_, reg.sep_card, hquarter, ?_⟩
  · calc A ∪ B ∪ C = (A ∪ C) ∪ B := by ac_rfl
         _ = S := Finset.union_sdiff_of_subset hAC
  · intro x hx y hy hxy
    obtain ⟨hyS, hyout⟩ := Finset.mem_sdiff.mp hy
    rcases reg.boundary (hAD hx) hyS hxy with hyD | hyC
    · exact hyout (Finset.mem_union_left _ (hclosed hx hyD hxy))
    · exact hyout (Finset.mem_union_right _ hyC)
  · have hsum : B.card + (A ∪ C).card = S.card := Finset.card_sdiff_add_card_eq_card hAC
    have := Finset.card_union_le A C
    have := reg.sep_card
    omega

end EG
