import FormalConjecturesUtil

/-!
# A local edge-deletion bound forcing four-colorability

We define a divergent function `E74Core.slow`. Under the local deletion bound for
this function, short odd closed walks admit small hitting sets: if they did not,
a finite tree of walks would witness the failure on a small subgraph. At stage `i`
we hit the odd closed walks of length at most `16 * (i+2)^3` with at most `i` edges.
Neighborhoods of the endpoints of these sets partition the graph into bipartite
layers and a bipartite remainder. Two alternating palettes suffice for the layers.
-/

namespace E74Core
open SimpleGraph Filter
noncomputable section

private def witnessSize (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => b + b * witnessSize b k

/-- Bounded-size certificate that the minimum transversal of a bounded-rank family exceeds k. -/
private theorem transversalCert {α : Type*} (b k : ℕ) (P : Finset α → Prop)
    (h : ∀ D : Finset α, D.card ≤ k → ∃ S, P S ∧ S.card ≤ b ∧ Disjoint S D) :
    ∃ U : Finset α, U.card ≤ witnessSize b k ∧ ∀ D : Finset α, D.card ≤ k →
      ∃ S, P S ∧ S ⊆ U ∧ Disjoint S D := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨S,hS,hs,-⟩ := h ∅ (by simp)
    refine ⟨S, hs, fun D hd ↦ ?_⟩
    have : D = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨S,hS,Finset.Subset.rfl, by simp [this]⟩
  | succ k ih =>
    obtain ⟨A,hA,ha,-⟩ := h ∅ (by simp)
    have hc (a : α) := ih (fun S ↦ P S ∧ a ∉ S) (by
      intro D hd
      obtain ⟨S,hS,hs,hD⟩ := h (insert a D) ((Finset.card_insert_le _ _).trans (by omega))
      rw [Finset.disjoint_insert_right] at hD
      exact ⟨S,⟨hS,hD.1⟩,hs,hD.2⟩)
    choose U hU cover using hc
    refine ⟨A ∪ A.biUnion U, ?_, fun D hd ↦ ?_⟩
    · exact (Finset.card_union_le _ _).trans <| Nat.add_le_add ha <|
        (Finset.card_biUnion_le_card_mul A U _ (fun a _ ↦ hU a)).trans <| Nat.mul_le_mul_right _ ha
    · by_cases hdj : Disjoint A D
      · exact ⟨A,hA,Finset.subset_union_left,hdj⟩
      · obtain ⟨a,haA,haD⟩ := Finset.not_disjoint_iff.mp hdj
        obtain ⟨S,⟨hS,hn⟩,hsU,hsD⟩ := cover a (D.erase a) (by
          rw [Finset.card_erase_of_mem haD]; omega)
        refine ⟨S,hS,hsU.trans ((Finset.subset_biUnion_of_mem U haA).trans Finset.subset_union_right), ?_⟩
        rw [← Finset.insert_erase haD, Finset.disjoint_insert_right]
        exact ⟨hn, hsD⟩

variable {V : Type*}
private def ends (D : Finset (Sym2 V)) : Finset V := by
  classical
  exact D.biUnion Sym2.toFinset

private theorem ends_card (D : Finset (Sym2 V)) : (ends D).card ≤ D.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul D _ 2 fun e _ => by rw [Sym2.card_toFinset]; split <;> decide

private theorem left_end {D : Finset (Sym2 V)} {x y : V} (he : s(x,y) ∈ D) : x ∈ ends D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨_,he,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩

private theorem parity {G : SimpleGraph V} (c : V → Fin 2) {u v : V} (p : G.Walk u v)
    (hc : ∀ x y, s(x,y) ∈ p.edges → c x ≠ c y) : Even p.length ↔ c u = c v := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have h1 : c u ≠ c w := hc _ _ (by simp)
    have h2 := ih (fun x y hxy ↦ hc x y (by simp [hxy]))
    simp only [Walk.length_cons, Nat.even_add_one, h2]
    have h3 : ∀ a b d : Fin 2, a ≠ b → (¬ b = d ↔ a = d) := by decide
    exact h3 _ _ _ h1

/-- Full-vertex encoding of the hypotheses on finite induced subgraphs. -/
def Local (G : SimpleGraph V) (f : ℕ → ℕ) := ∀ s : Finset V,
  ∃ D : Finset (Sym2 V), D.card ≤ f s.card ∧ ∃ c : V → Fin 2,
    ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → s(x,y) ∉ D → c x ≠ c y

private def ShortEven (G : SimpleGraph V) (L : ℕ) :=
  ∀ (x : V) (p : G.Walk x x), p.length ≤ L → Even p.length

/-- Local two-colorings with at most `k` exceptional edges give one global set
of at most `k` edges hitting all odd closed walks of length at most `L`. -/
private theorem shortEven_of_local {G : SimpleGraph V} {f : ℕ → ℕ} (hlocal : Local G f)
    {k L : ℕ} (hf : ∀ n ≤ witnessSize L k * 2, f n ≤ k) :
    ∃ D : Finset (Sym2 V), D.card ≤ k ∧ ShortEven (G.deleteEdges D) L := by
  classical
  by_contra! hn
  let P (S : Finset (Sym2 V)) := ∃ (x : V) (w : G.Walk x x),
    S = w.edges.toFinset ∧ ¬ Even w.length
  have bad (D : Finset (Sym2 V)) (hd : D.card ≤ k) : ∃ S, P S ∧ S.card ≤ L ∧ Disjoint S D := by
    have hh := hn D hd
    simp only [ShortEven, not_forall, exists_prop] at hh
    obtain ⟨x,w,hw,ho⟩ := hh
    let p := w.mapLe (G.deleteEdges_le D)
    refine ⟨w.edges.toFinset,⟨x,p,?_,?_⟩,?_,?_⟩
    · simp [p]
    · simpa [p] using ho
    · exact (List.toFinset_card_le _).trans ((Walk.length_edges _).le.trans hw)
    · rw [Finset.disjoint_left]; intro e he
      induction e using Sym2.inductionOn with | _ a b =>
        exact (SimpleGraph.deleteEdges_adj.mp (w.adj_of_mem_edges <| List.mem_toFinset.mp he)).2
  obtain ⟨U,hU,hcover⟩ := transversalCert L k P bad
  obtain ⟨D,hD,c,hc⟩ := hlocal (ends U)
  obtain ⟨S,⟨x,w,rfl,ho⟩,hs,hd⟩ := hcover D (hD.trans <| hf _ ((ends_card U).trans (Nat.mul_le_mul_right 2 hU)))
  apply ho <| (parity c w ?_).2 rfl
  intro a b hab
  have hS := List.mem_toFinset.mpr hab
  have hU' := hs hS
  exact hc a (left_end hU') b (left_end <| (Sym2.eq_swap ▸ hU')) (w.adj_of_mem_edges hab)
    (Finset.disjoint_left.mp hd hS)

-- Distances via bounded walks (in particular unreachable vertices are never included).
private def Near (G : SimpleGraph V) (r : ℕ) (x a : V) := ∃ p : G.Walk x a, p.length ≤ r
private def reg (G : SimpleGraph V) (r : ℕ) (C : Finset V) (x : V) :=
  ∃ a ∈ C, Near G r x a
private def BiOn (G : SimpleGraph V) (S : V → Prop) :=
  ∃ c : V → Fin 2, ∀ x, S x → ∀ y, S y → G.Adj x y → c x ≠ c y

private theorem near_self (G : SimpleGraph V) (r : ℕ) (x : V) : Near G r x x := ⟨.nil, Nat.zero_le _⟩
private theorem near_mono {G : SimpleGraph V} {r s : ℕ} {x a : V} (h : Near G r x a)
    (hrs : r ≤ s) : Near G s x a := ⟨h.choose,h.choose_spec.trans hrs⟩
private theorem near_join {G : SimpleGraph V} {r s t : ℕ} {x a b : V} (hx : Near G r x a)
    (ha : Near G s a b) (hn : r + s ≤ t) : Near G t x b := by
  obtain ⟨p,hp⟩ := hx; obtain ⟨q,hq⟩ := ha
  exact ⟨p.append q, by rw [Walk.length_append]; omega⟩
private theorem near_across {G : SimpleGraph V} {r : ℕ} {x y a b : V} (hx : Near G r x a)
    (xy : G.Adj x y) (hy : Near G r y b) : Near G (2*r+1) a b := by
  obtain ⟨p,hp⟩ := hx; obtain ⟨q,hq⟩ := hy
  exact ⟨(p.reverse.concat xy).append q, by simp; omega⟩

private theorem ball_bi {G : SimpleGraph V} {r : ℕ} (h : ShortEven G (2*r+1)) (a : V) :
    BiOn G (fun x ↦ Near G r x a) := by
  refine ⟨fun x ↦ ⟨(G.dist x a) % 2,Nat.mod_lt _ (by decide)⟩, fun x hx y hy xy he ↦ ?_⟩
  obtain ⟨p,hp⟩ := hx; obtain ⟨q,hq⟩ := hy
  have hxr := (G.dist_le p).trans hp; have hyr := (G.dist_le q).trans hq
  obtain ⟨p',hp'⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨q',hq'⟩ := q.reachable.exists_walk_length_eq_dist
  have hP := h a ((p'.reverse.concat xy).append q') (by simp; omega)
  have hsame : G.dist x a % 2 = G.dist y a % 2 := congrArg Fin.val he
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hp', hq', Nat.even_iff] at hP
  omega

-- In the auxiliary graph on the centres, one step walks at most 2*r+1 in G.
private def radiusLimit (k r : ℕ) := 2 * (r + k * (2*r+1)) + 1

/-- Cluster the centers of the balls by walks of length at most `2*r+1`.
Adjacent vertices of the union have centers in the same cluster, and an entire cluster
with its balls fits inside a single larger bipartite ball. -/
private theorem balls_bi {G : SimpleGraph V} (k r : ℕ) (C : Finset V) (hC : C.card ≤ k)
    (h : ShortEven G (radiusLimit k r)) : BiOn G (reg G r C) := by
  classical
  let B : SimpleGraph C := {
    Adj := fun a b ↦ a ≠ b ∧ Near G (2*r+1) a.val b.val
    symm := ⟨fun _ _ ⟨hab,p,hp⟩ ↦ ⟨hab.symm,p.reverse,by simpa using hp⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have lift {a b : C} (p : B.Walk a b) : Near G (p.length*(2*r+1)) a.val b.val := by
    induction p with
    | nil => exact near_self ..
    | cons h _ ih => exact near_join h.2 ih (by simp [Nat.add_mul]; omega)
  have toRoot {a b : C} (he : B.connectedComponentMk a = B.connectedComponentMk b) :
      Near G (k*(2*r+1)) a.val b.val := by
    obtain ⟨p,hp⟩ := (ConnectedComponent.exact he).exists_isPath
    have hlen : p.length < C.card := by simpa using hp.length_lt
    exact near_mono (lift p) (Nat.mul_le_mul_right _ (by omega))
  let centre (x : V) (hx : reg G r C x) : C := ⟨hx.choose,hx.choose_spec.1⟩
  have hcen {x} (hx : reg G r C x) : Near G r x (centre x hx).val := hx.choose_spec.2
  let root (c : B.ConnectedComponent) : C := c.nonempty_supp.choose
  have hroot (c : B.ConnectedComponent) : B.connectedComponentMk (root c) = c :=
    c.nonempty_supp.choose_spec
  let comp (x : V) (hx : reg G r C x) := B.connectedComponentMk (centre x hx)
  have hball {x} (hx : reg G r C x) : Near G (r + k*(2*r+1)) x (root (comp x hx)).val :=
    near_join (hcen hx) (toRoot (hroot _).symm) le_rfl
  have colors (c : B.ConnectedComponent) := ball_bi (G := G) (r := r + k*(2*r+1)) h (root c).val
  choose color valid using colors
  refine ⟨fun x ↦ if hx : reg G r C x then color (comp x hx) x else 0, fun x hx y hy xy ↦ ?_⟩
  have he : comp x hx = comp y hy := by
    by_cases he : centre x hx = centre y hy
    · exact congrArg B.connectedComponentMk he
    · exact ConnectedComponent.connectedComponentMk_eq_of_adj (G := B)
        (v := centre x hx) (w := centre y hy) ⟨he,near_across (hcen hx) xy (hcen hy)⟩
  dsimp only; rw [dif_pos hx,dif_pos hy,← he]
  exact valid _ x (hball hx) y (he ▸ hball hy) xy

/-- Bounded walks to centres persist after deleting edges whose endpoints are centres:
stop just before the first deleted edge. -/
private theorem near_drop {G : SimpleGraph V} {D : Finset (Sym2 V)} {C : Finset V}
    (hDC : ends D ⊆ C) {x a} (p : G.Walk x a) (ha : a ∈ C) :
    reg (G.deleteEdges D) p.length C x := by
  induction p with
  | nil => exact ⟨_,ha,near_self _ _ _⟩
  | @cons u w v huw p ih =>
    by_cases he : s(u,w) ∈ D
    · exact ⟨_,hDC (left_end he),near_self _ _ _⟩
    · obtain ⟨b,hb,q,hq⟩ := ih ha
      exact ⟨b,hb,.cons (SimpleGraph.deleteEdges_adj.mpr ⟨huw,he⟩) q, by simp; omega⟩

private def lengthCap (i : ℕ) : ℕ := 16 * (i+2)^3
private theorem lengthCap_covers (i : ℕ) : radiusLimit ((i+2)*((i+1)*2)) (i+1) ≤ lengthCap i := by
  unfold lengthCap radiusLimit; ring_nf; omega
private theorem lengthCap_cofinal (i : ℕ) : i ≤ lengthCap i := by
  unfold lengthCap; ring_nf; omega
private def sizeCap (i : ℕ) : ℕ := witnessSize (lengthCap i) i * 2 + i
private theorem cap_exists (n : ℕ) : ∃ i, n ≤ sizeCap i := ⟨n, Nat.le_add_left _ _⟩

/-- Computationally huge thresholds are harmless: the problem quantifies over *all* divergent f. -/
def slow (n : ℕ) : ℕ := Nat.find (cap_exists n)

theorem slow_diverges : Tendsto slow atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨(Finset.range b).sup sizeCap + 1,fun n hn ↦ ?_⟩
  by_contra! h
  have h1 : sizeCap (slow n) ≤ (Finset.range b).sup sizeCap := Finset.le_sup <| Finset.mem_range.mpr h
  have h2 : n ≤ sizeCap (slow n) := Nat.find_spec (cap_exists _)
  omega

theorem four_colorable {G : SimpleGraph V} (hlocal : Local G slow) : G.Colorable 4 := by
  classical
  have cuts (i : ℕ) := shortEven_of_local hlocal (k := i) (L := lengthCap i) (by
    intro n hn; apply Nat.find_min' (cap_exists n); unfold sizeCap; omega)
  choose D hD hEven using cuts
  let C (i : ℕ) : Finset V := (Finset.range (i+1)).biUnion fun j ↦ ends (D j)
  have ends_sub {j i : ℕ} (hji : j ≤ i) : ends (D j) ⊆ C i :=
    Finset.subset_biUnion_of_mem (s := Finset.range (i+1)) (fun t ↦ ends (D t)) <| Finset.mem_range.mpr (Nat.lt_succ_of_le hji)
  have Cmono {i j : ℕ} (hij : i ≤ j) : C i ⊆ C j := by
    intro v hv; rw [show C i = _ from rfl, Finset.mem_biUnion] at hv
    obtain ⟨a,ha,hva⟩ := hv
    exact ends_sub (Nat.le_trans (by simpa using ha) hij) hva
  have Ccard (i : ℕ) : (C i).card ≤ (i+1)*(i*2) := by
    refine (Finset.card_biUnion_le_card_mul _ _ (i*2) (fun j hj ↦ (ends_card _).trans
      (Nat.mul_le_mul_right 2 ((hD _).trans (by simpa using hj))))).trans ?_
    simp
  -- `W i` is the `i`-neighborhood of the endpoints of all cuts up to stage `i`.
  let W (i : ℕ) (x : V) := reg G i (C i) x
  have hW0 (x : V) : ¬W 0 x := by
    have hzero : D 0 = ∅ := Finset.card_eq_zero.mp (by have := hD 0; omega)
    rintro ⟨a,ha,_⟩
    simp [C,ends,hzero] at ha
  have hstep {i : ℕ} {x y : V} (hx : W i x) (xy : G.Adj x y) : W (i+1) y := by
    obtain ⟨a,ha,p,hp⟩ := hx
    exact ⟨a,Cmono (Nat.le_succ _) ha,.cons xy.symm p,by simp; omega⟩
  -- Inside the new layer, deleting `D i` changes no edges. In the resulting graph,
  -- the whole layer is covered by a controlled number of balls.
  have layers (i : ℕ) : BiOn G (fun x ↦ W (i+1) x ∧ ¬W i x) := by
    let Q := G.deleteEdges (D i)
    obtain ⟨c,hc⟩ := balls_bi (G := Q) _ _ _ (Ccard (i+1))
      (fun x p hp ↦ hEven i x p (hp.trans (lengthCap_covers i)))
    have lift {x} (hx : W (i+1) x) : reg Q (i+1) (C (i+1)) x := by
      obtain ⟨a,ha,p,hp⟩ := hx
      obtain ⟨b,hb,hq⟩ := near_drop (D := D i) (ends_sub (Nat.le_succ i)) p ha
      exact ⟨b,hb,near_mono hq hp⟩
    refine ⟨c,fun x ⟨hx,hn⟩ y ⟨hy,_⟩ xy ↦ hc x (lift hx) y (lift hy) (deleteEdges_adj.mpr ⟨xy,?_⟩)⟩
    intro he
    exact hn ⟨x,ends_sub (Nat.le_refl i) (left_end he),near_self _ _ _⟩
  choose cl hcl using layers
  let Dall : Set (Sym2 V) := ⋃ i, (D i : Set (Sym2 V))
  have rest : (G.deleteEdges Dall).Colorable 2 := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let i := p.length
    let q := p.mapLe (G.deleteEdges_anti (Set.subset_iUnion (fun j ↦ (D j : Set (Sym2 V))) i))
    have hq : q.length = p.length := Walk.length_mapLe _ _
    have := hEven i x q (by rw [hq]; exact lengthCap_cofinal i)
    simpa only [hq] using this
  obtain ⟨cz⟩ := rest
  -- Alternate pairs of colors by the parity of the first neighborhood containing `x`.
  -- The remaining vertices have no edges to any layer.
  let code (x : V) : Fin 2 × Fin 2 := if hx : ∃ i, W i x then
    let j := Nat.find hx
    (⟨j % 2,Nat.mod_lt _ (by decide)⟩, cl (j-1) x)
    else (0,cz x)
  have hrank {x} (hx : ∃ i, W i x) : W ((Nat.find hx - 1)+1) x ∧ ¬W (Nat.find hx - 1) x := by
    have h := Nat.find_spec hx
    have hpos : Nat.find hx ≠ 0 := fun he ↦ hW0 _ (he ▸ h)
    exact ⟨(by simpa only [show Nat.find hx - 1 + 1 = Nat.find hx by omega] using h),Nat.find_min hx (by omega)⟩
  let col : G.Coloring (Fin 2 × Fin 2) := Coloring.mk code (by
    intro x y xy he
    by_cases hx : ∃ i, W i x
    · have hy : ∃ i, W i y := ⟨_,hstep (Nat.find_spec hx) xy⟩
      have h1 := Nat.find_min' hy (hstep (Nat.find_spec hx) xy)
      have h2 := Nat.find_min' hx (hstep (Nat.find_spec hy) xy.symm)
      simp only [code,dif_pos hx,dif_pos hy,Prod.mk.injEq] at he
      have hp := congrArg Fin.val he.1
      change Nat.find hx % 2 = Nat.find hy % 2 at hp
      have eqr : Nat.find hx = Nat.find hy := by omega
      have hly := hrank hy
      rw [← eqr] at hly
      exact hcl _ x (hrank hx) y hly xy ((eqr ▸ he.2) : _)
    · have hy : ¬∃ i, W i y := fun ⟨_,hi⟩ ↦ hx ⟨_,hstep hi xy.symm⟩
      simp only [code,dif_neg hx,dif_neg hy,Prod.mk.injEq,true_and] at he
      apply cz.valid (deleteEdges_adj.mpr ⟨xy,?_⟩) he
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact hx ⟨i,x,ends_sub (Nat.le_refl i) (left_end hi),near_self _ _ _⟩)
  simpa using col.colorable

end
end E74Core
