import Submission.Statements

/-! # Lifting a partition through a single portal

On the edges of the contracted graph the stub-label replacement is injective:
contracting the labels back to the portal recovers the old edge. Only the cycle
parts through the portal require extra edges. Their two incidences identify two
distinct ordinary centers, even when those centers have the same label.
-/

namespace EG
namespace Portal
open Finset

/- Splitting the cyclic order at a specified vertex. -/

private theorem steps_cat (u : ℕ) (l r : List ℕ) :
    steps u (l ++ r) = steps u l ++ steps ((u :: l).getLast (by simp)) r := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append, steps, List.getLast_cons_cons, ih]

private theorem pathE_cat {l r : List ℕ} (hl : l ≠ []) (hr : r ≠ []) :
    pathE (l ++ r) = insert s(l.getLast hl, r.head hr) (pathE l ∪ pathE r) := by
  cases l with
  | nil => contradiction
  | cons u l =>
    cases r with
    | nil => contradiction
    | cons v r => simp [pathE, steps_cat, steps, union_insert]

private theorem cycE_close {l : List ℕ} (hl : l ≠ []) :
    cycE l = insert s(l.getLast hl, l.head hl) (pathE l) := by
  cases l with
  | nil => contradiction
  | cons u l => simp [cycE, pathE, steps_cat, steps, union_singleton]

/-- The two cross edges in the cyclic concatenation, with their orientations
chosen in traversal order. Nonempty singleton lists are allowed on either side. -/
private theorem cycE_cat {l r : List ℕ} (hl : l ≠ []) (hr : r ≠ []) :
    cycE (l ++ r) = pathE l ∪ pathE r ∪
      {s(l.getLast hl, r.head hr), s(r.getLast hr, l.head hl)} := by
  rw [cycE_close (by simp [hl] : l ++ r ≠ []), pathE_cat hl hr]
  simp [hl, hr, union_insert, union_singleton, insert_comm]

private theorem cycE_swap (l r : List ℕ) : cycE (l ++ r) = cycE (r ++ l) := by
  by_cases hl : l = []
  · simp [hl]
  by_cases hr : r = []
  · simp [hr]
  rw [cycE_cat hl hr, cycE_cat hr hl, union_comm (pathE l), pair_comm]

private theorem rotate_to {x : ℕ} {c : List ℕ} (hx : x ∈ c) :
    ∃ l, c.Perm (x :: l) ∧ cycE c = cycE (x :: l) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  exact ⟨v ++ u, List.perm_append_comm (l₂ := x :: v), cycE_swap u (x :: v)⟩

private theorem cycE_stub {z : ℕ} {l : List ℕ} (hl : l ≠ []) :
    cycE (z :: l) = pathE l ∪ {s(l.head hl, z), s(l.getLast hl, z)} := by
  have h := cycE_cat (l := [z]) (by simp) hl
  simpa [pathE, steps, Sym2.eq_swap (a := z) (b := l.head hl)] using h

private theorem edge_at_vertex {c : List ℕ} {x : ℕ} (hx : x ∈ c) :
    ∃ e ∈ cycE c, x ∈ e := by
  obtain ⟨l, _, h⟩ := rotate_to hx
  rw [h, cycE_close (List.cons_ne_nil x l)]
  exact ⟨_, mem_insert_self .., Sym2.mem_mk_right ..⟩

private theorem vertex_of_steps {a x : ℕ} {l : List ℕ} {e : Sym2 ℕ}
    (he : e ∈ steps a l) (hx : x ∈ e) : x ∈ a :: l := by
  induction l generalizing a with
  | nil => simp [steps] at he
  | cons b l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ih he)

private theorem vertex_of_pathE {l : List ℕ} {e : Sym2 ℕ} (he : e ∈ pathE l)
    {x : ℕ} (hx : x ∈ e) : x ∈ l := by
  cases l with
  | nil => simp [pathE] at he
  | cons a l => exact vertex_of_steps (List.mem_toFinset.mp he) hx

private theorem vertex_of_cycE {l : List ℕ} {e : Sym2 ℕ} (he : e ∈ cycE l)
    {x : ℕ} (hx : x ∈ e) : x ∈ l := by
  by_cases hn : l = []
  · simp [hn, cycE] at he
  rw [cycE_close hn] at he
  rcases mem_insert.mp he with rfl | he
  · rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact List.getLast_mem hn
    · exact List.head_mem hn
  · exact vertex_of_pathE he hx

/- Edgewise lift and classification of the parts of a contracted partition. -/

private def liftStub (z : ℕ) (lab : ℕ → ℕ) (e : Sym2 ℕ) : Sym2 ℕ :=
  if h : z ∈ e then s(Sym2.Mem.other' h, lab (Sym2.Mem.other' h)) else e

private theorem liftStub_star (z b : ℕ) (lab : ℕ → ℕ) :
    liftStub z lab s(b,z) = s(b,lab b) := by
  have hz := Sym2.mem_mk_right b z
  have hb : Sym2.Mem.other' hz = b :=
    Sym2.congr_right.mp ((Sym2.other_spec' hz).trans Sym2.eq_swap)
  simp [liftStub, hz, hb]

private theorem image_fixed {f : Sym2 ℕ → Sym2 ℕ} {P : Edges} (h : ∀ e ∈ P, f e = e) :
    P.image f = P := (image_congr h).trans image_id'

private theorem lift_image {O C : Vert} {base : Edges} {z : ℕ} (lab : ℕ → ℕ)
    (hOn : On O base) (hz : z ∉ O) :
    (base ∪ starEdges C (fun _ => z)).image (liftStub z lab) = base ∪ starEdges C lab := by
  rw [image_union, image_fixed (P := base) (fun e he => dif_neg (fun hm => hz ((hOn e he).2 z hm)))]
  simp [starEdges, image_image, liftStub_star, Function.comp_def]

private theorem lift_inj {O C L : Vert} {base : Edges} {z : ℕ} {lab : ℕ → ℕ}
    (hOn : On O base) (hz : z ∉ O) (hC : C ⊆ O) (hL : ∀ b ∈ C, lab b ∈ L)
    (hd : Disjoint O L) : Set.InjOn (liftStub z lab) (base ∪ starEdges C (fun _ => z) : Edges) := by
  let f (x : ℕ) := if x ∈ O then x else z
  have inv (e : Sym2 ℕ) (he : e ∈ base ∪ starEdges C (fun _ => z)) :
      Sym2.map f (liftStub z lab e) = e := by
    rcases mem_union.mp he with he | he
    · rw [liftStub, dif_neg (fun hm => hz ((hOn e he).2 z hm))]
      induction e using Sym2.ind with
      | h b c => simp [f, (hOn _ he).2 _ (Sym2.mem_mk_left ..), (hOn _ he).2 _ (Sym2.mem_mk_right ..)]
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      rw [liftStub_star, Sym2.map_mk]
      simp [f, hC hb, Finset.disjoint_right.mp hd (hL _ hb)]
  intro e he d hd h
  exact (inv e he).symm.trans ((congrArg (Sym2.map f) h).trans (inv d hd))

private structure Visit (O C : Vert) (z : ℕ) (P : Edges) where
  vs : List ℕ
  ne : vs ≠ []
  nd : vs.Nodup
  long : 2 ≤ vs.length
  ordinary : ∀ x ∈ vs, x ∈ O
  firstC : vs.head ne ∈ C
  lastC : vs.getLast ne ∈ C
  original : P = cycE (z :: vs)

private theorem classify {O C : Vert} {base P : Edges} {z : ℕ} (lab : ℕ → ℕ)
    (hOn : On O base) (hz : z ∉ O) (hC : C ⊆ O)
    (sub : P ⊆ base ∪ starEdges C (fun _ => z)) (piece : Piece P) :
    Nonempty (Visit O C z P) ∨ Piece (P.image (liftStub z lab)) := by
  rcases piece with ⟨e, rfl⟩ | ⟨c, hn, hlen, rfl⟩
  · exact Or.inr (Or.inl ⟨_, image_singleton ..⟩)
  by_cases hc : z ∈ c
  · left
    obtain ⟨l, perm, heq⟩ := rotate_to hc
    have len := perm.length_eq
    have long : 2 ≤ l.length := by simp only [List.length_cons] at len; omega
    have ne : l ≠ [] := by rintro rfl; simp at long
    have nd := List.nodup_cons.mp (perm.nodup_iff.mp hn)
    have ends {b : ℕ} (hb : s(b,z) ∈ cycE (z :: l)) : b ∈ C := by
      rcases mem_union.mp (sub (heq.symm ▸ hb)) with hb | hb
      · exact (hz ((hOn _ hb).2 _ (Sym2.mem_mk_right ..))).elim
      · obtain ⟨b', hb', h⟩ := mem_image.mp hb
        exact Sym2.congr_left.mp h ▸ hb'
    refine ⟨l, ne, nd.2, long, ?_, ends (by rw [cycE_stub ne]; simp),
      ends (by rw [cycE_stub ne]; simp), heq⟩
    intro x hx
    obtain ⟨e, he, hxe⟩ := edge_at_vertex (List.mem_cons_of_mem z hx)
    rcases mem_union.mp (sub (heq.symm ▸ he)) with he | he
    · exact (hOn _ he).2 _ hxe
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp he
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hC hb
      · exact (nd.1 hx).elim
  · right
    rw [image_fixed (fun e he => dif_neg (fun h => hc (vertex_of_cycE he h)))]
    exact Or.inr ⟨c, hn, hlen, rfl⟩

namespace Visit
variable {O C : Vert} {z : ℕ} {P : Edges} (v : Visit O C z P)

-- The route runs from the last ordinary vertex's label to the first one's label.
private abbrev src := v.vs.getLast v.ne
private abbrev dst := v.vs.head v.ne
private def centers : Vert := {v.src, v.dst}

private theorem distinct : v.src ≠ v.dst := by
  intro h
  obtain ⟨x, hx⟩ := (List.Nodup.head_eq_getLast_iff v.ne v.nd).mp h.symm
  have := v.long
  simp [hx] at this

private theorem centers_sub : v.centers ⊆ C :=
  insert_subset v.lastC (singleton_subset_iff.mpr v.firstC)

private theorem stub {b : ℕ} (hb : b ∈ v.centers) : s(b,z) ∈ P := by
  rw [v.original, cycE_stub v.ne]
  rcases mem_insert.mp hb with rfl | hb
  · simp [src]
  · rw [mem_singleton.mp hb]; simp [dst]

end Visit

/-- Charges count endpoint *occurrences*, not distinct labels. At a fixed label
we count a disjoint union of fibers of centers, so equality of the two labels
in one request does not invalidate the estimate. -/
private theorem request_bounds {O C A : Vert} {z D t : ℕ} {lab : ℕ → ℕ}
    {F : Finset Edges} (hdis : (F : Set Edges).PairwiseDisjoint id)
    {owner : Fin t → Edges} (hinj : Function.Injective owner) (hF : ∀ i, owner i ∈ F)
    (v : ∀ i, Visit O C z (owner i)) (hA : ∀ b ∈ C, lab b ∈ A)
    (hD : ∀ x, (C.filter fun b => lab b = x).card ≤ D) :
    (∀ x, routeOccurrences univ (fun i => lab (v i).src) (fun i => lab (v i).dst) x ≤ D) ∧
      t ≤ A.card * D := by
  classical
  have dis : Pairwise (fun i j => Disjoint (v i).centers (v j).centers) := by
    intro i j hij
    have d : Disjoint (owner i) (owner j) := hdis (hF i) (hF j) (hinj.ne hij)
    exact Finset.disjoint_left.mpr fun _ hb hc =>
      Finset.disjoint_left.mp d ((v i).stub hb) ((v j).stub hc)
  constructor
  · intro x
    let fiber (i : Fin t) := (v i).centers.filter fun b => lab b = x
    calc
      _ = ∑ i, (fiber i).card := by
        apply sum_congr rfl
        intro i _
        dsimp only [fiber, Visit.centers]
        rw [card_filter, sum_insert (by simpa using (v i).distinct), sum_singleton]
        simp only [eq_comm (a := x)]
      _ = (univ.biUnion fiber).card := (card_biUnion (fun i _ j _ hij =>
        (dis hij).mono (filter_subset ..) (filter_subset ..))).symm
      _ ≤ (C.filter fun b => lab b = x).card := by
        apply card_le_card
        intro b hb
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
        exact mem_filter.mpr ⟨(v i).centers_sub (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
      _ ≤ D := hD x
  · have one (i : Fin t) : (v i).src ∈ (v i).centers := mem_insert_self ..
    calc
      t ≤ C.card := by
        simpa using card_le_card_of_injOn (s := univ) (fun i => (v i).src)
          (t := C) (fun i _ => (v i).lastC) (by
            intro i _ j _ heq
            by_contra hij
            exact Finset.disjoint_left.mp (dis hij) (one i) (by
              rw [show (v i).src = (v j).src from heq]; exact one j))
      _ = ∑ x ∈ A, (C.filter fun b => lab b = x).card :=
        card_eq_sum_card_fiberwise fun b hb => hA b hb
      _ ≤ ∑ _ ∈ A, D := sum_le_sum fun x _ => hD x
      _ = _ := by simp

/-- Close the ordinary list using its routed path, with exactly the lifted
old edges and the internal path edges. This includes a one-vertex route. -/
private theorem Visit.close {O C L : Vert} {z n : ℕ} {P J : Edges} {lab : ℕ → ℕ}
    (v : Visit O C z P) (hz : z ∉ O) (hd : Disjoint O L) {r : List ℕ}
    (p : RoutePath J L n (lab v.src) (lab v.dst) r) :
    Piece (P.image (liftStub z lab) ∪ pathE r) := by
  have ne := List.ne_nil_of_mem (List.mem_of_head? p.head_eq)
  have fixed : (pathE v.vs).image (liftStub z lab) = pathE v.vs := image_fixed fun e he =>
    dif_neg fun h => hz (v.ordinary z (vertex_of_pathE he h))
  have edges : P.image (liftStub z lab) = pathE v.vs ∪ {s(v.dst,lab v.dst), s(v.src,lab v.src)} := by
    calc
      _ = (pathE v.vs ∪ {s(v.dst,z), s(v.src,z)}).image (liftStub z lab) :=
        congrArg (Finset.image _) (v.original.trans (cycE_stub v.ne))
      _ = _ := by simp [fixed, liftStub_star]
  refine Or.inr ⟨r ++ v.vs, List.nodup_append.mpr ⟨p.nodup, v.nd, ?_⟩, ?_, ?_⟩
  · intro x hx y hy h
    subst y
    exact Finset.disjoint_left.mp hd (v.ordinary x hy) (p.vertices x hx)
  · rw [List.length_append]
    have := List.length_pos_of_ne_nil ne
    have := v.long
    omega
  · rw [edges, cycE_cat ne v.ne, List.head_of_head?_eq_some p.head_eq,
      List.getLast_of_getLast?_eq_some p.last_eq, Sym2.eq_swap (a := lab v.dst) (b := v.dst)]
    ac_rfl

/-- Assign the extra edges to their original partition indices. Non-visiting
pieces get the empty set; in particular single stub edges require no routing. -/
private theorem connectors {A H O C : Vert} {J base : Edges} {z D B : ℕ} {a : ℝ} {lab : ℕ → ℕ}
    (budget : ClusterBudget A H a D B) (dense : CutDense J A a)
    (hOn : On O base) (hd : Disjoint O (A \ H)) (hz : z ∉ O) (hC : C ⊆ O)
    (hL : ∀ b ∈ C, lab b ∈ A \ H) (hD : ∀ x, (C.filter fun b => lab b = x).card ≤ D)
    {F : Finset Edges} (part : Part (base ∪ starEdges C (fun _ => z)) F) :
    ∃ extra : Edges → Edges, Uses J (A \ H) (F.biUnion extra) (a * A.card / 10) ∧
      (F : Set Edges).PairwiseDisjoint extra ∧
      ∀ P ∈ F, Piece (P.image (liftStub z lab) ∪ extra P) := by
  classical
  let T := F.filter fun P => Nonempty (Visit O C z P)
  let idx := T.equivFin
  let owner (i : Fin T.card) : Edges := (idx.symm i).val
  have hoT (i : Fin T.card) : owner i ∈ T := (idx.symm i).property
  have hoF (i : Fin T.card) : owner i ∈ F := (mem_filter.mp (hoT i)).1
  have inj : Function.Injective owner := Subtype.val_injective.comp idx.symm.injective
  let v (i : Fin T.card) : Visit O C z (owner i) := Classical.choice (mem_filter.mp (hoT i)).2
  let u (i : Fin T.card) := lab (v i).src
  let w (i : Fin T.card) := lab (v i).dst
  obtain ⟨hocc, hnum⟩ := request_bounds part.2.1 inj hoF v
    (fun b hb => (mem_sdiff.mp (hL b hb)).1) hD
  have single (i : Fin T.card) : (routePacket id i).card ≤ B := by
    have h : routePacket id i = {i} := by ext j; simp [routePacket]
    rw [h, card_singleton]; exact budget.posB
  have nreal : (T.card : ℝ) ≤ (A.card : ℝ) * D := by exact_mod_cast hnum
  obtain ⟨p, hp, usage, _⟩ := route_packets_standard dense budget.apos budget.power u w id H
    (fun i => ⟨hL _ (v i).lastC, hL _ (v i).firstC⟩) hocc single budget.rw_bound
    ((mul_le_mul_of_nonneg_right nreal (Nat.cast_nonneg (routingLength a))).trans budget.total_bound)
  have path (i : Fin T.card) : RoutePath J (A \ H) (routingLength a) (u i) (w i) (p i) :=
    (hp i).mono Subset.rfl (sdiff_subset_sdiff Subset.rfl subset_union_left)
  let extra (P : Edges) := if h : P ∈ T then pathE (p (idx ⟨P,h⟩)) else ∅
  have eo (i : Fin T.card) : extra (owner i) = pathE (p i) := by
    simp only [extra, dif_pos (hoT i), show idx ⟨owner i, hoT i⟩ = i from idx.apply_symm_apply i]
  have total : F.biUnion extra = routeUsed univ p := by
    ext e
    constructor
    · intro he
      obtain ⟨P, _, h⟩ := mem_biUnion.mp he
      by_cases ht : P ∈ T
      · exact mem_biUnion.mpr ⟨idx ⟨P,ht⟩, mem_univ _, by simpa only [extra, dif_pos ht] using h⟩
      · simp [extra, ht] at h
    · intro he
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨owner i, hoF i, (eo i).symm ▸ hi⟩
  refine ⟨extra, total.symm ▸ ⟨routeUsed_subset_inside (fun i _ => path i), usage.degree_le⟩, ?_, ?_⟩
  · intro P _ Q _ hne
    change Disjoint (extra P) (extra Q)
    by_cases hP : P ∈ T
    · by_cases hQ : Q ∈ T
      · simp only [extra, dif_pos hP, dif_pos hQ]
        apply usage.disjoint
        intro hij
        exact hne (congrArg Subtype.val (show (⟨P,hP⟩ : T) = ⟨Q,hQ⟩ from idx.injective hij))
      · simp [extra, hQ]
    · simp [extra, hP]
  · intro P hP
    by_cases ht : P ∈ T
    · let i := idx ⟨P,ht⟩
      have h : Piece ((owner i).image (liftStub z lab) ∪ extra (owner i)) := by
        rw [eo]; exact (v i).close hz hd (path i)
      have eq : owner i = P := congrArg Subtype.val (idx.symm_apply_apply ⟨P,ht⟩)
      rwa [eq] at h
    · rw [show extra P = ∅ from dif_neg ht, union_empty]
      exact (classify lab hOn hz hC (part.subset_of_mem hP) (part.1 P hP)).resolve_left
        fun hv => ht (mem_filter.mpr ⟨hP, hv⟩)

private theorem disjoint_reservoir {O C L : Vert} {base J : Edges} (lab : ℕ → ℕ)
    (hOn : On O base) (hC : C ⊆ O) (hd : Disjoint O L) :
    Disjoint (base ∪ starEdges C lab) (inside J L) := by
  classical
  refine Finset.disjoint_left.mpr fun e he hr => ?_
  have hv : ∀ x ∈ e, x ∈ L := (mem_filter.mp hr).2
  rcases mem_union.mp he with hb | hs
  · induction e using Sym2.ind with
    | h b c =>
      exact Finset.disjoint_left.mp hd ((hOn _ hb).2 b (Sym2.mem_mk_left ..))
        (hv b (Sym2.mem_mk_left ..))
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hs
    exact Finset.disjoint_left.mp hd (hC hb) (hv _ (Sym2.mem_mk_left ..))

/-- Images of the old parts, augmented by their private connector edges, give
one piece per old index. Taking the image finset cannot increase cardinality. -/
private theorem cost_extend {E : Edges} {F : Finset Edges} {f : Sym2 ℕ → Sym2 ℕ}
    {extra : Edges → Edges} (part : Part E F) (inj : Set.InjOn f E)
    (cross : Disjoint (E.image f) (F.biUnion extra)) (dis : (F : Set Edges).PairwiseDisjoint extra)
    (piece : ∀ P ∈ F, Piece (P.image f ∪ extra P)) :
    cost (E.image f ∪ F.biUnion extra) ≤ F.card := by
  classical
  let newP (P : Edges) := P.image f ∪ extra P
  have cross' {P Q : Edges} (hP : P ∈ F) (hQ : Q ∈ F) : Disjoint (P.image f) (extra Q) :=
    cross.mono (image_subset_image (part.subset_of_mem hP)) (subset_biUnion_of_mem _ hQ)
  have pw {P Q : Edges} (hP : P ∈ F) (hQ : Q ∈ F) (hn : P ≠ Q) : Disjoint (newP P) (newP Q) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, cross' hP hQ⟩,
      disjoint_union_right.mpr ⟨(cross' hQ hP).symm, dis hP hQ hn⟩⟩
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.mp he
    obtain ⟨c, hc, h⟩ := mem_image.mp hf
    have eq := inj (part.subset_of_mem hQ hc) (part.subset_of_mem hP hb) h
    exact Finset.disjoint_left.mp (show Disjoint P Q from part.2.1 hP hQ hn) hb (eq ▸ hc)
  have cover : (F.image newP).biUnion id = E.image f ∪ F.biUnion extra := by
    rw [image_biUnion]
    change F.biUnion (fun P => P.image f ∪ extra P) = _
    rw [biUnion_union, ← part.2.2, biUnion_image]
    rfl
  have newPart : Part (E.image f ∪ F.biUnion extra) (F.image newP) := by
    refine ⟨?_, ?_, cover⟩
    · intro Q hQ
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hQ
      exact piece _ hP
    · intro X hX Y hY hn
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hX
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hY
      exact pw hP hQ (fun eq => hn (congrArg newP eq))
  exact (cost_le newPart).trans card_image_le

end Portal

open Finset Portal in
/-- Lift a minimum partition through a fresh portal using one singleton-packet
request per visiting cycle. The only additional edges are the routed ones. -/
theorem portal_proved : PortalLemma := by
  intro A H O C J base lab z D B a budget dense hOn hd hz hC hL hD
  obtain ⟨F, part, hcost⟩ := exists_part_cost (base ∪ starEdges C (fun _ => z))
  obtain ⟨extra, use, dis, piece⟩ := connectors budget dense hOn hd hz hC hL hD part
  refine ⟨F.biUnion extra, use, ?_⟩
  have eq := lift_image (C := C) lab hOn hz
  rw [← eq, ← hcost]
  apply cost_extend part (lift_inj hOn hz hC hL hd) _ dis piece
  rw [eq]
  exact (disjoint_reservoir lab hOn hC hd).mono_right use.1

end EG
