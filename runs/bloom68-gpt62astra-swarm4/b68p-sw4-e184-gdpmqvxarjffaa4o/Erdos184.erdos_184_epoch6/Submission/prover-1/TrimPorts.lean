import Submission.BatchDefs

/-! # Trimming heavily used ports of edge-disjoint path demands

Remove the first or last edge precisely when the corresponding original port is marked,
and omit paths made empty. New ports at a fixed vertex charge distinct edges to marked
vertices. The discarded edges split into one bipartite cut and edges internal to the marks.
-/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V J : Type*} {G : SimpleGraph V}

/-- A new end is unchanged and unmarked, or linked to its old, marked end by a lost edge. -/
private def EndFrom (Z : Finset V) (S T : Finset (Sym2 V)) (v u : V) : Prop :=
  (v = u ∧ u ∉ Z) ∨ (u ∈ Z ∧ s(v,u) ∈ S ∧ s(v,u) ∉ T)

private theorem EndFrom.mono {Z : Finset V} {S S' T T' : Finset (Sym2 V)} {v u : V}
    (h : EndFrom Z S T v u) (hs : S ⊆ S') (ht : T' ⊆ T) : EndFrom Z S' T' v u := by
  rcases h with h | ⟨hu, he, hn⟩
  · exact Or.inl h
  · exact Or.inr ⟨hu, hs he, fun he' => hn (ht he')⟩

private def Avoids (Z : Finset V) (e : Sym2 V) : Prop := ∀ x ∈ e, x ∉ Z

private noncomputable def trimFront (Z : Finset V) (p : Demand G) : Option (Demand G) :=
  if p.a ∈ Z then
    if h : p.walk.snd = p.b then none
    else some ⟨p.walk.snd, p.b, p.walk.tail, p.simple.tail, h⟩
  else some p

private structure FrontInfo (Z : Finset V) (p : Demand G) (o : Option (Demand G)) : Prop where
  keep : ∀ e ∈ p.edges, Avoids Z e → ∃ q, o = some q ∧ e ∈ q.edges
  part : ∀ q, o = some q → q.edges ⊆ p.edges ∧ q.b = p.b ∧ EndFrom Z p.edges q.edges q.a p.a

private theorem trimFront_info (Z : Finset V) (p : Demand G) : FrontInfo Z p (trimFront Z p) := by
  by_cases ha : p.a ∈ Z
  · have hn := Walk.not_nil_of_ne (p := p.walk) p.ne
    let e := s(p.a,p.walk.snd)
    have hcons := p.walk.cons_tail_eq hn
    have edges : p.edges = insert e p.walk.tail.edges.toFinset := by
      calc
        p.edges = (Walk.cons (p.walk.adj_snd hn) p.walk.tail).edges.toFinset :=
          congrArg (fun w => w.edges.toFinset) hcons.symm
        _ = insert e p.walk.tail.edges.toFinset := by simp only [Walk.edges_cons, List.toFinset_cons]; rfl
    have first : e ∉ p.walk.tail.edges :=
      (Walk.isTrail_cons _ _).mp (hcons.symm ▸ p.simple.isTrail) |>.2
    have hex : ¬ Avoids Z e := fun h => h p.a (Sym2.mem_mk_left ..) ha
    by_cases h : p.walk.snd = p.b
    · simp only [trimFront, if_pos ha, dif_pos h]
      have hnil := Walk.edges_eq_nil.mpr (p.simple.tail.nil_iff_eq.mpr h)
      refine ⟨?_, by simp⟩
      intro f hf hclean
      have : f = e := by simpa [edges, hnil] using hf
      exact (hex (this ▸ hclean)).elim
    · let q : Demand G := ⟨_, _, p.walk.tail, p.simple.tail, h⟩
      have eqo : trimFront Z p = some q := by simp [trimFront, ha, h, q]
      have eqe : p.edges = insert e q.edges := edges
      rw [eqo]
      constructor
      · intro f hf hclean
        refine ⟨q, rfl, ?_⟩
        rcases Finset.mem_insert.mp (eqe ▸ hf) with rfl | hq
        · exact (hex hclean).elim
        · exact hq
      · rintro _ hq
        cases hq
        refine ⟨eqe ▸ Finset.subset_insert .., rfl, Or.inr ⟨ha, ?_, ?_⟩⟩
        · rw [Sym2.eq_swap, eqe]
          exact Finset.mem_insert_self ..
        · rw [Sym2.eq_swap]
          exact fun he => first (q.mem_edges.mp he)
  · simp only [trimFront, if_neg ha]
    constructor
    · exact fun e he _ => ⟨p, rfl, he⟩
    · rintro _ h
      cases h
      exact ⟨(Finset.Subset.refl _), rfl, Or.inl ⟨rfl, ha⟩⟩

/-- The second front-trim is on the reverse; its initial port is still the original back. -/
private noncomputable def trimPath (Z : Finset V) (p : Demand G) : Option (Demand G) :=
  (trimFront Z p).bind fun q => (trimFront Z q.rev).map Demand.rev

private theorem trim_keep (Z : Finset V) (p : Demand G) {e : Sym2 V}
    (he : e ∈ p.edges) (hc : Avoids Z e) : ∃ t, trimPath Z p = some t ∧ e ∈ t.edges := by
  obtain ⟨q, hq, hqe⟩ := (trimFront_info Z p).keep e he hc
  obtain ⟨r, hr, hre⟩ := (trimFront_info Z q.rev).keep e (by simpa only [Demand.edges_rev] using hqe) hc
  exact ⟨r.rev, by simp [trimPath, hq, hr], by simpa only [Demand.edges_rev] using hre⟩

private theorem trim_part {Z : Finset V} {p t : Demand G} (ht : trimPath Z p = some t) :
    t.edges ⊆ p.edges ∧ EndFrom Z p.edges t.edges t.a p.a ∧ EndFrom Z p.edges t.edges t.b p.b := by
  cases hq : trimFront Z p with
  | none => simp [trimPath, hq] at ht
  | some q =>
    cases hr : trimFront Z q.rev with
    | none => simp [trimPath, hq, hr] at ht
    | some r =>
      have et : r.rev = t := by simpa [trimPath, hq, hr] using ht
      subst t
      obtain ⟨hqe, hqb, hqa⟩ := (trimFront_info Z p).part q hq
      obtain ⟨hre, hrb, hra⟩ := (trimFront_info Z q.rev).part r hr
      simp only [Demand.edges_rev] at hre hra ⊢
      change r.b = q.a at hrb
      change EndFrom Z q.edges r.edges r.a q.b at hra
      change _ ∧ EndFrom Z p.edges r.edges r.b p.a ∧ EndFrom Z p.edges r.edges r.a p.b
      rw [hrb, ← hqb]
      exact ⟨hre.trans hqe, hqa.mono (Finset.Subset.refl _) hre, hra.mono hqe (Finset.Subset.refl _)⟩

private theorem trim_verts {Z : Finset V} {p q : Demand G} (hq : trimPath Z p = some q) :
    q.verts ⊆ p.verts := by
  intro v hv
  obtain ⟨e, he, hv⟩ := q.mem_verts_iff.mp hv
  exact p.mem_verts_iff.mpr ⟨e, (trim_part hq).1 he, hv⟩

private theorem trim_pack (Z : Finset V) {P : List (Demand G)} (hp : DemandPack P) :
    DemandPack (P.filterMap (trimPath Z)) :=
  List.Pairwise.filterMap _ (fun _ _ h _ hi _ hj => h.mono (trim_part hi).1 (trim_part hj).1) hp

private theorem trim_disjointBatch (Z : Finset V) {P : List (Demand G)} (hp : DisjointBatch P) :
    DisjointBatch (P.filterMap (trimPath Z)) :=
  List.Pairwise.filterMap _ (fun _ _ h _ hi _ hj => h.mono (trim_verts hi) (trim_verts hj)) hp

private theorem trim_monoDomain (Z : Finset V) {lab : V → J} {P : List (Demand G)}
    (h : MonoDomain lab P) : MonoDomain lab (P.filterMap (trimPath Z)) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, fun q hq v hv => ?_⟩
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp hq
  exact hj p hp v (trim_verts he hv)

private theorem trim_cover_subset (Z : Finset V) (P : List (Demand G)) :
    demandCover (P.filterMap (trimPath Z)) ⊆ demandCover P := by
  intro e he
  obtain ⟨q,hq,he⟩ := mem_demandCover.mp he
  obtain ⟨p,hp,hq⟩ := List.mem_filterMap.mp hq
  exact mem_demandCover.mpr ⟨p, hp, (trim_part hq).1 he⟩

private theorem trim_cover_keeps (Z : Finset V) (P : List (Demand G)) {e : Sym2 V}
    (he : e ∈ demandCover P) (hc : Avoids Z e) : e ∈ demandCover (P.filterMap (trimPath Z)) := by
  obtain ⟨p,hp,he⟩ := mem_demandCover.mp he
  obtain ⟨q,hq,he⟩ := trim_keep Z p he hc
  exact mem_demandCover.mpr ⟨q, List.mem_filterMap.mpr ⟨p, hp, hq⟩, he⟩

/-- Possible charges at a fixed `v`, indexed by the *other* endpoint in `Z`. -/
private noncomputable def charges (Z : Finset V) (v : V) (S : Finset (Sym2 V)) : Finset V :=
  Z.filter fun z => s(v,z) ∈ S

private theorem charges_card_union (Z : Finset V) (v : V) {S T : Finset (Sym2 V)}
    (h : Disjoint S T) :
    (charges Z v (S ∪ T)).card = (charges Z v S).card + (charges Z v T).card := by
  have hun : charges Z v (S ∪ T) = charges Z v S ∪ charges Z v T := by
    ext x
    simp [charges, and_or_left]
  rw [hun, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ hs ht =>
    Finset.disjoint_left.mp h (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2

private theorem charge_one (Z : Finset V) (p : Demand G) (v : V) :
    portLoad (trimPath Z p).toList v ≤
      (if v ∉ Z ∧ (p.a = v ∨ p.b = v) then 1 else 0) + (charges Z v p.edges).card := by
  cases hq : trimPath Z p with
  | none => simp
  | some q =>
    simp only [Option.toList_some, portLoad_cons, portLoad_nil, Nat.zero_add]
    by_cases hport : q.a = v ∨ q.b = v
    · rw [if_pos hport]
      obtain ⟨_, ha, hb⟩ := trim_part hq
      have hend : ∃ u, (p.a = u ∨ p.b = u) ∧ EndFrom Z p.edges q.edges v u := by
        rcases hport with h | h
        · exact ⟨p.a, Or.inl rfl, h ▸ ha⟩
        · exact ⟨p.b, Or.inr rfl, h ▸ hb⟩
      rcases hend with ⟨u, hu, ⟨rfl, hn⟩ | ⟨hm, he, _⟩⟩
      · simp [hn, hu]
      · have pos : 0 < (charges Z v p.edges).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hm,he⟩⟩
        omega
    · simp [hport]

private theorem trim_load (Z : Finset V) {P : List (Demand G)} (hp : DemandPack P) (v : V) :
    portLoad (P.filterMap (trimPath Z)) v ≤ (if v ∈ Z then 0 else portLoad P v) +
      (charges Z v (demandCover P)).card := by
  induction P with
  | nil => simp
  | cons p P ih =>
    obtain ⟨hd, hp⟩ := demandPack_cons.mp hp
    have bound := Nat.add_le_add (charge_one Z p v) (ih hp)
    have splitLoad : portLoad ((p :: P).filterMap (trimPath Z)) v =
        portLoad (trimPath Z p).toList v + portLoad (P.filterMap (trimPath Z)) v := by
      cases h : trimPath Z p <;> simp [h, Nat.add_comm]
    rw [splitLoad, demandCover_cons, charges_card_union Z v hd, portLoad_cons]
    by_cases hm : v ∈ Z <;> by_cases hv : p.a = v ∨ p.b = v <;>
      simp only [hm, hv, not_true_eq_false, not_false_eq_true, true_and, false_and,
        if_true, if_false] at bound ⊢ <;> omega

/-- Each demand is counted twice, since its named ports are distinct. -/
theorem sum_portLoad [Fintype V] (P : List (Demand G)) : ∑ v, portLoad P v = 2 * P.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have one (v : V) : (if p.a = v ∨ p.b = v then 1 else 0 : ℕ) =
        (if p.a = v then 1 else 0) + (if p.b = v then 1 else 0) := by
      by_cases ha : p.a = v <;> by_cases hb : p.b = v
      · exact (p.ne (ha.trans hb.symm)).elim
      all_goals simp [ha, hb]
    simp [portLoad_cons, one, Finset.sum_add_distrib, ih, Nat.mul_add]

/-- The original ports with strictly more than `a` demands. -/
noncomputable def heavyPorts [Fintype V] (P : List (Demand G)) (a : ℕ) : Finset V :=
  Finset.univ.filter fun v => a < portLoad P v

@[simp] theorem mem_heavyPorts [Fintype V] (P : List (Demand G)) (a : ℕ) (v : V) :
    v ∈ heavyPorts P a ↔ a < portLoad P v := by simp [heavyPorts]

theorem heavyPorts_budget [Fintype V] (P : List (Demand G)) (a : ℕ) :
    (a+1) * (heavyPorts P a).card ≤ 2 * P.length := by
  calc
    (a+1) * (heavyPorts P a).card = ∑ _v ∈ heavyPorts P a, (a+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ heavyPorts P a, portLoad P v :=
      Finset.sum_le_sum fun v hv => (mem_heavyPorts P a v).mp hv
    _ ≤ ∑ v, portLoad P v := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = 2 * P.length := sum_portLoad P

private theorem trim_singles (S : Finset (Sym2 V)) (hadj : ∀ u v, s(u,v) ∈ S → G.Adj u v) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = S ∧ L.length = S.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert e S he ih =>
    obtain ⟨L,hp,hc,hn⟩ := ih (fun u v h => hadj u v (Finset.mem_insert_of_mem h))
    obtain ⟨⟨u,v⟩,rfl⟩ := Sym2.mk_surjective e
    have ha : G.Adj u v := hadj _ _ (Finset.mem_insert_self ..)
    refine ⟨Piece.single ha :: L, isPack_cons.mpr ⟨?_,hp⟩, ?_, ?_⟩
    · simpa [hc] using he
    · simp [hc]
    · simpa [hn] using (Finset.card_insert_of_notMem he).symm

/-- Partition all discarded edges at once, charging the oracle only for the full cut. -/
private theorem solve_trim_edges [Fintype V] (oracle : BipOracle G) (Z : Finset V)
    (S : Finset (Sym2 V)) (hadj : ∀ u v, s(u,v) ∈ S → G.Adj u v)
    (hmark : ∀ u v, s(u,v) ∈ S → u ∈ Z ∨ v ∈ Z) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = S ∧ L.length ≤ 2 * Fintype.card V + Z.card^2 := by
  let I := insideEdges S Z
  let C := S \ I
  have inside {e : Sym2 V} (he : e ∈ I) : e ∈ S ∧ e ∈ Z.sym2 := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hs, hu, hv⟩ := mem_insideEdges.mp he
      exact ⟨hs, Finset.mk_mem_sym2_iff.mpr ⟨hu,hv⟩⟩
  have hi : I ⊆ S := fun _ he => (inside he).1
  have hxor : ∀ u v, s(u,v) ∈ C → decide (u ∈ Z) ≠ decide (v ∈ Z) := by
    intro u v h
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp h
    have hor := hmark u v hs
    by_cases hu : u ∈ Z <;> by_cases hv : v ∈ Z <;> simp_all [I]
  obtain ⟨A,hA,hAc,hAn⟩ := oracle C Finset.univ (fun v => decide (v ∈ Z))
    (fun u v h => hadj u v (Finset.mem_sdiff.mp h).1) (fun _ _ _ => by simp) hxor
  obtain ⟨B,hB,hBc,hBn⟩ := trim_singles I (fun u v h => hadj u v (hi h))
  have his : I ⊆ Z.sym2 := fun _ he => (inside he).2
  have hsize : I.card ≤ Z.card^2 := calc
    I.card ≤ Z.sym2.card := Finset.card_le_card his
    _ = ((Z ×ˢ Z).image (Function.uncurry Sym2.mk)).card := by rw [Finset.sym2_eq_image]
    _ ≤ (Z ×ˢ Z).card := Finset.card_image_le
    _ = Z.card^2 := by rw [Finset.card_product, pow_two]
  refine ⟨A ++ B, isPack_append.mpr ⟨hA,hB, ?_⟩, ?_, ?_⟩
  · rw [hAc, hBc]
    exact Finset.disjoint_sdiff.symm
  · rw [covered_append, hAc, hBc]
    exact Finset.sdiff_union_of_subset hi
  · rw [List.length_append, hBn]
    exact Nat.add_le_add (by simpa only [Finset.card_univ] using hAn) hsize

/-- Trim using a direct bound on the number of marked vertices. -/
theorem trim_ports_of_card [Fintype V] (oracle : BipOracle G) (lab : V → J)
    (D : List (List (Demand G))) (hP : DemandPack D.flatten)
    (hdis : ∀ b ∈ D, DisjointBatch b) (hmono : ∀ b ∈ D, MonoDomain lab b)
    (a z : ℕ) (hz : (heavyPorts D.flatten a).card ≤ z) :
    ∃ (D' : List (List (Demand G))) (L : List (Piece G)),
      DemandPack D'.flatten ∧ (∀ b ∈ D', DisjointBatch b) ∧ (∀ b ∈ D', MonoDomain lab b) ∧
      IsPack L ∧ Disjoint (covered L) (demandCover D'.flatten) ∧
      covered L ∪ demandCover D'.flatten = demandCover D.flatten ∧
      D'.length ≤ D.length ∧ D'.flatten.length ≤ D.flatten.length ∧
      (∀ v, portLoad D'.flatten v ≤ a + z) ∧ L.length ≤ 2 * Fintype.card V + z^2 := by
  let Z := heavyPorts D.flatten a
  let D' := D.map (List.filterMap (trimPath Z))
  have hflat : D'.flatten = D.flatten.filterMap (trimPath Z) := List.filterMap_flatten.symm
  have hsub : demandCover D'.flatten ⊆ demandCover D.flatten := hflat ▸ trim_cover_subset Z D.flatten
  let S := demandCover D.flatten \ demandCover D'.flatten
  have hadj (u v : V) (he : s(u,v) ∈ S) : G.Adj u v := by
    obtain ⟨p, _, he⟩ := mem_demandCover.mp (Finset.mem_sdiff.mp he).1
    exact p.walk.edges_subset_edgeSet (p.mem_edges.mp he)
  have hm (u v : V) (he : s(u,v) ∈ S) : u ∈ Z ∨ v ∈ Z := by
    obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp he
    by_contra! hc
    apply hn
    rw [hflat]
    apply trim_cover_keeps Z _ ho
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hc.1
    · exact hc.2
  obtain ⟨L,hL,hcov,hnL⟩ := solve_trim_edges oracle Z S hadj hm
  refine ⟨D', L, hflat ▸ trim_pack Z hP, ?_, ?_, hL, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    exact trim_disjointBatch Z (hdis t ht)
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    exact trim_monoDomain Z (hmono t ht)
  · rw [hcov]
    exact Finset.disjoint_sdiff.symm
  · rw [hcov]
    exact Finset.sdiff_union_of_subset hsub
  · simp [D']
  · rw [hflat]
    exact List.length_filterMap_le ..
  · intro v
    rw [hflat]
    have hbase : (if v ∈ Z then 0 else portLoad D.flatten v) ≤ a := by
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_of_not_gt (fun hgt => h ((mem_heavyPorts _ _ _).mpr hgt))
    have hcharges : (charges Z v (demandCover D.flatten)).card ≤ Z.card := Finset.card_filter_le ..
    exact (trim_load Z hP v).trans (Nat.add_le_add hbase (hcharges.trans hz))
  · exact hnL.trans (Nat.add_le_add_left (Nat.pow_le_pow_left hz 2) _)

/-- Trim one end edge at each overloaded original port. The surviving batches and the solved
pieces partition exactly the original demand edges. No decidable instances are required. -/
theorem trim_ports [Fintype V] (oracle : BipOracle G) (lab : V → J)
    (D : List (List (Demand G))) (hP : DemandPack D.flatten)
    (hdis : ∀ b ∈ D, DisjointBatch b) (hmono : ∀ b ∈ D, MonoDomain lab b)
    (a z : ℕ) (hz : 2 * D.flatten.length ≤ (a+1) * z) :
    ∃ (D' : List (List (Demand G))) (L : List (Piece G)),
      DemandPack D'.flatten ∧ (∀ b ∈ D', DisjointBatch b) ∧ (∀ b ∈ D', MonoDomain lab b) ∧
      IsPack L ∧ Disjoint (covered L) (demandCover D'.flatten) ∧
      covered L ∪ demandCover D'.flatten = demandCover D.flatten ∧
      D'.length ≤ D.length ∧ D'.flatten.length ≤ D.flatten.length ∧
      (∀ v, portLoad D'.flatten v ≤ a + z) ∧ L.length ≤ 2 * Fintype.card V + z^2 :=
  trim_ports_of_card oracle lab D hP hdis hmono a z
    (Nat.le_of_mul_le_mul_left ((heavyPorts_budget D.flatten a).trans hz) (Nat.succ_pos a))

/-- Version using the caller's decidable equality for the union of the two edge covers. -/
theorem trim_ports_of_decidableEq [Fintype V] [DecidableEq V] (oracle : BipOracle G) (lab : V → J)
    (D : List (List (Demand G))) (hP : DemandPack D.flatten)
    (hdis : ∀ b ∈ D, DisjointBatch b) (hmono : ∀ b ∈ D, MonoDomain lab b)
    (a z : ℕ) (hz : 2 * D.flatten.length ≤ (a+1) * z) :
    ∃ (D' : List (List (Demand G))) (L : List (Piece G)),
      DemandPack D'.flatten ∧ (∀ b ∈ D', DisjointBatch b) ∧ (∀ b ∈ D', MonoDomain lab b) ∧
      IsPack L ∧ Disjoint (covered L) (demandCover D'.flatten) ∧
      covered L ∪ demandCover D'.flatten = demandCover D.flatten ∧
      D'.length ≤ D.length ∧ D'.flatten.length ≤ D.flatten.length ∧
      (∀ v, portLoad D'.flatten v ≤ a + z) ∧ L.length ≤ 2 * Fintype.card V + z^2 := by
  obtain ⟨D',L,hp,hd,hm,hL,hs,hc,hn,hf,hl,hk⟩ := trim_ports oracle lab D hP hdis hmono a z hz
  refine ⟨D',L,hp,hd,hm,hL,hs,?_,hn,hf,hl,hk⟩
  rw [← hc]
  ext e
  simp only [Finset.mem_union]

end EG184
