import Mathlib

/-!
# A slowly diverging local edge-deletion budget forcing four colors

At level `i`, `witnessMax i` is a vertex bound on witnesses to the nonexistence
of an `i`-edge transversal of all short odd closed walks. Taking `diverger` to
be the generalized inverse of these bounds gives a budget tending to infinity,
yet forces a global transversal `D i` at every level.

To color a finite vertex set, use expanding neighborhoods of the endpoints of
these transversals. In each successive layer, paths to its centers are short
even after deleting `D i`. The layer is therefore bipartite: each component of
a union of few small balls lies in one ball of bounded radius, and an odd edge
conflict in such a ball would give a short odd closed walk. Layer parity and
the bipartite coloring together give four colors, after which compactness
applies.
-/

open SimpleGraph Filter

namespace Erdos74.Witness

variable {α : Type*}
def Hits (F : Finset α → Prop) (D : Finset α) : Prop :=
  ∀ U, F U → ∃ e ∈ U, e ∈ D

/-- If a family of sets of size at most `L` cannot be hit by `k` points, this is
witnessed on a ground set of size at most `(L + 1) ^ (k + 1)`. Branch on the
point used to hit a fixed member; each branch has one less point available. -/
theorem bounded_search {L k : ℕ} {F : Finset α → Prop}
    (rank : ∀ U, F U → U.card ≤ L) (bad : ¬ ∃ D, D.card ≤ k ∧ Hits F D) :
    ∃ W : Finset α, W.card ≤ (L+1)^(k+1) ∧
      ¬ ∃ D, D.card ≤ k ∧ Hits (fun U ↦ F U ∧ U ⊆ W) D := by
  classical
  induction k generalizing F with
  | zero =>
    have h : ∃ U, F U := by
      by_contra! h
      exact bad ⟨∅, by simp, fun U hU ↦ False.elim (h U hU)⟩
    obtain ⟨U,hU⟩ := h
    refine ⟨U, by simpa using (Nat.le_succ_of_le (rank U hU)), ?_⟩
    rintro ⟨D, hcard, hD⟩
    obtain ⟨e, _, he⟩ := hD U ⟨hU, subset_rfl⟩
    simp_all
  | succ k ih =>
    have h : ∃ U, F U := by
      by_contra! h
      exact bad ⟨∅, by simp, fun U hU ↦ False.elim (h U hU)⟩
    obtain ⟨C,hC⟩ := h
    have hver (e : α) : ¬ ∃ D, D.card ≤ k ∧ Hits (fun U ↦ F U ∧ e ∉ U) D := by
      rintro ⟨D, hD, hhit⟩
      refine bad ⟨insert e D, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
      intro U hU
      by_cases he : e ∈ U
      · exact ⟨e, he, Finset.mem_insert_self ..⟩
      · obtain ⟨a, ha, hd⟩ := hhit U ⟨hU,he⟩
        exact ⟨a, ha, Finset.mem_insert_of_mem hd⟩
    have hrec (e : α) := ih (F := fun U ↦ F U ∧ e ∉ U) (fun U hU ↦ rank U hU.1) (hver e)
    choose W hWcard hWbad using hrec
    let B := C ∪ C.biUnion W
    refine ⟨B, ?_, ?_⟩
    · have hc := rank C hC
      calc B.card ≤ C.card + (C.biUnion W).card := Finset.card_union_le ..
        _ ≤ L + L * (L+1)^(k+1) := Nat.add_le_add hc <| (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ ↦ hWcard a)).trans (Nat.mul_le_mul_right _ hc)
        _ ≤ _ := by
          have hh : L+1 ≤ (L+1)^(k+1) := Nat.le_pow (by omega)
          rw [pow_succ _ (k+1)]; nlinarith
    · rintro ⟨D, hD, hh⟩
      obtain ⟨e, heC, heD⟩ := hh C ⟨hC, Finset.subset_union_left⟩
      refine hWbad e ⟨D.erase e, by rw [Finset.card_erase_of_mem heD]; omega, ?_⟩
      rintro U ⟨⟨hU, hne⟩, hsub⟩
      obtain ⟨a, ha, hd⟩ := hh U ⟨hU, hsub.trans <| (Finset.subset_biUnion_of_mem W heC).trans Finset.subset_union_right⟩
      exact ⟨a, ha, Finset.mem_erase.mpr ⟨by rintro rfl; exact hne ha, hd⟩⟩

end Erdos74.Witness

namespace Erdos74.Obstruction

variable {V : Type*} {G : SimpleGraph V}

/-- Every finite vertex set admits a two-coloring off a small set of exceptional edges. -/
def LocalBudget (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ S : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f S.card ∧ ∃ c : V → Fin 2,
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → s(x,y) ∉ D → c x ≠ c y

def Short (G : SimpleGraph V) (r : ℕ) (x y : V) := ∃ p : G.Walk x y, p.length ≤ r
lemma short_refl (G : SimpleGraph V) (r : ℕ) (x : V) : Short G r x x := ⟨.nil, Nat.zero_le _⟩
lemma Short.mono {r s : ℕ} {x y : V} (h : Short G r x y) (hrs : r ≤ s) : Short G s x y :=
  h.imp fun _ hp ↦ hp.trans hrs
lemma Short.rev {r : ℕ} {x y : V} (h : Short G r x y) : Short G r y x := by
  obtain ⟨p,hp⟩ := h; exact ⟨p.reverse, by simpa using hp⟩
lemma Short.join {r s : ℕ} {x y z : V} (h : Short G r x y) (h' : Short G s y z) :
    Short G (r+s) x z := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := h'; exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩
lemma short_adj {x y : V} (h : G.Adj x y) : Short G 1 x y := ⟨h.toWalk, le_rfl⟩
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) (v : V) := ∃ a ∈ S, Short G r v a
def Good (G : SimpleGraph V) (L : ℕ) := ∀ x (p : G.Walk x x), p.length ≤ L → p.length % 2 = 0
def Bicolor (G : SimpleGraph V) (U : Set V) := ∃ c : V → Fin 2, ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x ≠ c y

lemma walk_lift_short {A : Type*} {H : SimpleGraph A} {s : ℕ} (f : A → V)
    (hf : ∀ {x y}, H.Adj x y → Short G s (f x) (f y)) {x y : A} (p : H.Walk x y) :
    Short G (p.length*s) (f x) (f y) := by
  induction p with
  | nil => exact short_refl ..
  | cons h p ih => simpa [Nat.add_mul, add_comm] using (hf h).join ih

/-- Finite union of balls is bipartite for sufficiently high odd girth. -/
lemma balls_color {r L : ℕ} (S : Finset V) (good : Good G L)
    (big : 2*(S.card*(2*r+1)+r)+1 ≤ L) : Bicolor G (Near G S r) := by
  classical
  -- Link centers whose balls can touch or have an edge between them.
  let H : SimpleGraph S := ⟨fun x y ↦ x ≠ y ∧ Short G (2*r+1) x.val y.val,
    ⟨fun _ _ h ↦ ⟨h.1.symm,h.2.rev⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩
  let rep (C : H.ConnectedComponent) : S := C.exists_rep.choose
  have hrep (C : H.ConnectedComponent) : H.connectedComponentMk (rep C) = C := C.exists_rep.choose_spec
  let U : Set V := Near G S r
  have hc (x : U) : ∃ a : S, Short G r x a := by
    obtain ⟨a,ha,h⟩ := x.2; exact ⟨⟨a,ha⟩,h⟩
  choose center hcenter using hc
  let comp (x : U) := H.connectedComponentMk (center x)
  have hshort (x : U) : Short G (S.card*(2*r+1)+r) x.val (rep (comp x)).val := by
    have hr : H.Reachable (center x) (rep (comp x)) := ConnectedComponent.exact (hrep _).symm
    obtain ⟨p,hp,_⟩ := hr.exists_path_of_dist
    have hk : p.length ≤ S.card := (by simpa using hp.length_lt : p.length < S.card).le
    have lift := walk_lift_short (G := G) (H := H) (s := 2*r+1) Subtype.val (fun h ↦ h.2) p
    simpa [add_comm] using (hcenter x).join (lift.mono (Nat.mul_le_mul_right _ hk))
  choose path hpath using hshort
  have same (x y : U) (h : G.Adj x.val y.val) : comp x = comp y := by
    change H.connectedComponentMk _ = H.connectedComponentMk _
    by_cases he : center x = center y
    · rw [he]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    refine ⟨he, ?_⟩
    exact (((hcenter x).rev.join (short_adj h)).join (hcenter y)).mono (by omega)
  -- Color by the parity of a short walk to the representative center.
  let c (x : U) : Fin 2 := ⟨(path x).length % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun v ↦ if hv : v ∈ U then c ⟨v,hv⟩ else 0, ?_⟩
  intro v hv w hw hadj
  change v ∈ U at hv; change w ∈ U at hw; simp only [dif_pos hv, dif_pos hw]
  let x : U := ⟨v,hv⟩; let y : U := ⟨w,hw⟩
  have he := same x y hadj
  have he' := congrArg (fun C ↦ (rep C).val) he
  let p := ((path x).reverse.append (hadj.toWalk.append (path y))).copy rfl he'.symm
  have hlen : p.length = (path x).length + (1+(path y).length) := by simp [p]; omega
  have hx := hpath x; have hy := hpath y
  have hg := good _ p (by omega)
  intro hc
  have heq := congrArg Fin.val hc
  change (path x).length % 2 = (path y).length % 2 at heq
  omega

/-- Bound for the number of centers needed for layer `i`. -/
def centersMax (i : ℕ) := (i+2)*(2*(i+1)) + (i+1)

/-- Odd closed walks up to this length would obstruct the ball coloring. -/
def lengthMax (i : ℕ) := 2*(centersMax i*(2*(i+1)+1)+(i+1))+1

/-- Vertex bound for the finite obstruction in `Witness.bounded_search`. -/
def witnessMax (i : ℕ) := 2*(lengthMax i+1)^(i+1)
lemma lengthMax_ge (i : ℕ) : i ≤ lengthMax i := by unfold lengthMax; omega
lemma witnessMax_ge (i : ℕ) : i ≤ witnessMax i := by
  have h : lengthMax i+1 ≤ (lengthMax i+1)^(i+1) := Nat.le_pow (by omega)
  have := lengthMax_ge i; unfold witnessMax; omega
lemma witnessMax_mono : Monotone witnessMax := by
  intro i j hij; unfold witnessMax lengthMax centersMax; gcongr; omega

/-- The least level whose witness bound covers `n` vertices. -/
def diverger (n : ℕ) := Nat.find (show ∃ i, n ≤ witnessMax i from ⟨n,witnessMax_ge n⟩)
lemma diverger_spec (n : ℕ) : n ≤ witnessMax (diverger n) := by unfold diverger; exact Nat.find_spec (p := fun i ↦ n ≤ witnessMax i) _
lemma diverger_le {n i : ℕ} (h : n ≤ witnessMax i) : diverger n ≤ i := Nat.find_min' _ h
lemma diverger_tendsto : Tendsto diverger atTop atTop := by
  apply tendsto_atTop.2; intro i; filter_upwards [eventually_ge_atTop (witnessMax i + 1)] with n hn
  by_contra! h; have := (diverger_spec n).trans (witnessMax_mono h.le); omega
noncomputable def ends (D : Finset (Sym2 V)) : Finset V := by classical exact D.biUnion Sym2.toFinset
lemma ends_card (D : Finset (Sym2 V)) : (ends D).card ≤ D.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul _ _ _ fun a _ ↦ by rw [Sym2.card_toFinset]; split <;> decide
lemma in_ends {D : Finset (Sym2 V)} {e : Sym2 V} {x : V} (he : e ∈ D) (hx : x ∈ e) : x ∈ ends D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hx⟩

lemma even_loop_of_alternating_edges (c : V → Fin 2) {v : V} (p : G.Walk v v)
    (h : ∀ a b, s(a,b) ∈ p.edges → c a ≠ c b) : Even p.length := by
  let H := (⊤ : SimpleGraph (Fin 2)).comap c
  have hH : H.IsBipartite := ⟨Hom.comap c _⟩
  have he : ∀ e ∈ p.edges, e ∈ H.edgeSet := by rintro ⟨a,b⟩ hab; exact h _ _ hab
  simpa using two_colorable_iff_forall_loop_even.mp hH v (p.transfer H he)

/-- All odd closed walks of length at most `lengthMax i` can be hit with at most
`i` exceptional edges, simultaneously in the entire graph. -/
lemma short_transversals (hp : LocalBudget G diverger) (i : ℕ) :
    ∃ D : Finset (Sym2 V), D.card ≤ i ∧ Good (G.deleteEdges D) (lengthMax i) := by
  classical
  let F (U : Finset (Sym2 V)) := ∃ (v : V) (p : G.Walk v v), p.length ≤ lengthMax i ∧ p.length % 2 = 1 ∧ U = p.edges.toFinset
  have rank : ∀ U, F U → U.card ≤ lengthMax i := by
    rintro U ⟨v,p,hp,_,rfl⟩
    exact p.edges.toFinset_card_le.trans (p.length_edges ▸ hp)
  have existsHit : ∃ D, D.card ≤ i ∧ Witness.Hits F D := by
    by_contra h
    obtain ⟨W, hW, bad⟩ := Witness.bounded_search rank h
    obtain ⟨D,hD,c,hc⟩ := hp (ends W)
    have hbig : (ends W).card ≤ witnessMax i := by
      calc (ends W).card ≤ W.card * 2 := ends_card W
        _ ≤ ((lengthMax i+1)^(i+1))*2 := Nat.mul_le_mul_right _ hW
        _ = _ := Nat.mul_comm ..
    refine bad ⟨D,hD.trans (diverger_le hbig),?_⟩
    rintro U ⟨⟨v,p,hlen,hodd,rfl⟩,hsub⟩
    by_contra! avoid
    have hh (a b : V) (hab : s(a,b) ∈ p.edges) : c a ≠ c b := by
      have hin : s(a,b) ∈ p.edges.toFinset := List.mem_toFinset.mpr hab
      have hw := hsub hin
      exact hc a (in_ends hw (Sym2.mem_mk_left ..)) b (in_ends hw (Sym2.mem_mk_right ..)) (p.edges_subset_edgeSet hab) (avoid _ hin)
    simpa [Nat.even_iff, hodd] using even_loop_of_alternating_edges c p hh
  obtain ⟨D,hD,hit⟩ := existsHit
  refine ⟨D,hD,?_⟩
  intro x p hle
  by_contra hn
  let q := p.mapLe (G.deleteEdges_le D)
  have hlen : q.length = p.length := p.length_mapLe _
  have hF : F q.edges.toFinset := ⟨x,q,by omega,by omega,rfl⟩
  obtain ⟨e,he,heD⟩ := hit _ hF
  have hp : e ∈ p.edges := (p.edges_mapLe_eq_edges _) ▸ (List.mem_toFinset.mp he : e ∈ q.edges)
  exact (show e ∉ D from (show e ∈ G.edgeSet \ (D : Set (Sym2 V)) from G.edgeSet_deleteEdges D ▸ p.edges_subset_edgeSet hp).2) heD

/-- A walk of length at most `r+1` starting outside the radius-`r`
neighborhood of all cut endpoints cannot use a cut edge. -/
lemma avoids_cut {D : Finset (Sym2 V)} {S : Finset V} {r : ℕ} {v a : V}
    (far : ¬ Near G S r v) (hD : ends D ⊆ S) (h : Short G (r+1) v a) :
    Short (G.deleteEdges D) (r+1) v a := by
  classical
  obtain ⟨p, hlen⟩ := h
  have avoid : ∀ e ∈ p.edges, e ∉ (D : Set (Sym2 V)) := by
    rintro ⟨x,y⟩ hedge hd
    obtain ⟨j,hj,he⟩ := p.mk_mem_edges_iff_exists.mp hedge
    have hmem : s(p.getVert j, p.getVert (j+1)) ∈ D := he ▸ (show s(x,y) ∈ D from hd)
    apply far
    refine ⟨_, hD (in_ends hmem (Sym2.mem_mk_left ..)),p.take j,?_⟩
    rw [Walk.take_length]; omega
  exact ⟨p.toDeleteEdges D avoid, by simpa [Walk.toDeleteEdges] using hlen⟩

/-- For a given finite test set `Z`, enlarge the sets of centers until they include
`Z`. Its vertices are then covered by successive bipartite layers. -/
lemma layers_finite (D : ℕ → Finset (Sym2 V)) (hd : ∀ i, (D i).card ≤ i)
    (hg : ∀ i, Good (G.deleteEdges (D i)) (lengthMax i)) (Z : Finset V) :
    ∃ c : V → Fin 2 × Fin 2, ∀ x ∈ Z, ∀ y ∈ Z, G.Adj x y → c x ≠ c y := by
  classical
  let S (i : ℕ) := (Finset.range (i+1)).biUnion (fun j ↦ ends (D j)) ∪ (if Z.card ≤ i then Z else ∅)
  have sZero : S 0 = ∅ := by
    have h0 : D 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd 0))
    simp [S, h0, ends]
  have smono (i : ℕ) : S i ⊆ S (i+1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · apply Finset.mem_union_left; obtain ⟨j,hj,hjv⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨j, Finset.range_mono (by omega) hj, hjv⟩
    · apply Finset.mem_union_right
      by_cases hc : Z.card ≤ i
      · simpa [hc.trans (Nat.le_succ i)] using (by simpa [hc] using h : v ∈ Z)
      · simp [hc] at h
  have cutSub (i : ℕ) : ends (D i) ⊆ S i :=
    (Finset.subset_biUnion_of_mem (fun j ↦ ends (D j)) (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans Finset.subset_union_left
  have ssize (i : ℕ) : (S (i+1)).card ≤ centersMax i := by
    apply (Finset.card_union_le ..).trans
    have hh : ((if Z.card ≤ i+1 then Z else ∅) : Finset V).card ≤ i+1 := by split <;> simp_all
    apply Nat.add_le_add _ hh
    convert (Finset.card_biUnion_le_card_mul (Finset.range (i+1+1)) (fun j ↦ ends (D j)) (2*(i+1)) ?_) using 1 <;> simp
    intro j hj
    have hh := (ends_card (D j)).trans (Nat.mul_le_mul_right 2 (hd j)); omega
  let U (i : ℕ) : Set V := Near G (S i) i
  have step (i : ℕ) {x y : V} (hx : x ∈ U i) (hxy : G.Adj x y) : y ∈ U (i+1) := by
    obtain ⟨a,ha,hp⟩ := hx
    exact ⟨a,smono _ ha, ((short_adj hxy.symm).join hp).mono (by omega)⟩
  -- Inside the new layer, the short walks to centers and all internal edges
  -- survive the deletion. Thus the ball coloring in the cut graph works.
  have layer (i : ℕ) : Bicolor G (U (i+1) \ U i) := by
    obtain ⟨c,hc⟩ := balls_color (G := G.deleteEdges (D i)) (r := i+1) (S (i+1)) (hg i) (by unfold lengthMax; gcongr; exact ssize i)
    have near {v} (hv : v ∈ U (i+1) \ U i) : Near (G.deleteEdges (D i)) (S (i+1)) (i+1) v := by
      rcases hv with ⟨⟨a,ha,hp⟩,far⟩; exact ⟨a,ha,avoids_cut far (cutSub i) hp⟩
    refine ⟨c,?_⟩; intro x hx y hy hxy
    apply hc x (near hx) y (near hy)
    apply SimpleGraph.deleteEdges_adj.mpr; refine ⟨hxy, ?_⟩; intro h
    exact hx.2 ⟨x,cutSub _ (in_ends (show s(x,y) ∈ D i from h) (Sym2.mem_mk_left ..)),short_refl ..⟩
  choose colors hcolors using layer
  have enter (x : Z) : ∃ i, x.val ∈ U (i+1) := by
    refine ⟨Z.card, x.val, Finset.mem_union_right _ ?_, short_refl ..⟩
    simp
  let lvl (x : Z) := Nat.find (enter x)
  have present (x : Z) : x.val ∈ U (lvl x+1) := Nat.find_spec (enter x)
  have outside (x : Z) : x.val ∉ U (lvl x) := by
    intro hn
    rcases h : lvl x with _ | i
    · change Near G (S (lvl x)) (lvl x) x.val at hn; rw [h, sZero] at hn
      obtain ⟨_, ha, _⟩ := hn; simp at ha
    · have hh : lvl x ≤ i := Nat.find_min' (enter x) (show x.val ∈ U (i+1) from h ▸ hn); omega
  have bnd (x y : Z) (hxy : G.Adj x.val y.val) : lvl y ≤ lvl x + 1 :=
    Nat.find_min' (enter y) (step _ (present x) hxy)
  -- Edges cannot skip a layer. Use disjoint color pairs on even and odd layers.
  let p (x : Z) : Fin 2 := ⟨lvl x % 2, Nat.mod_lt _ (by decide)⟩
  let c (x : Z) := (p x, colors (lvl x) x.val)
  refine ⟨fun v ↦ if h : v ∈ Z then c ⟨v,h⟩ else (0,0),?_⟩
  intro x hx y hy hxy; simp only [dif_pos hx,dif_pos hy]; intro he
  let a : Z := ⟨x,hx⟩; let b : Z := ⟨y,hy⟩
  have eqp : lvl a % 2 = lvl b % 2 := congrArg (fun t : Fin 2 × Fin 2 ↦ t.1.val) he
  have eqc : colors (lvl a) x = colors (lvl b) y := congrArg Prod.snd he
  have h1 := bnd a b hxy; have h2 := bnd b a hxy.symm
  have heq : lvl a = lvl b := by omega
  rw [heq] at eqc
  exact hcolors _ x (heq ▸ ⟨present a, outside a⟩) y ⟨present b, outside b⟩ hxy eqc

/-- The local budget `diverger` forces global four-colorability. -/
lemma four_color (hp : LocalBudget G diverger) : G.Colorable 4 := by
  classical
  choose D hd hg using short_transversals hp
  suffices h : Nonempty (G.Coloring (Fin 2 × Fin 2)) by simpa using h.some.colorable
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  let E := layers_finite (G := G) D hd hg hA.toFinset
  exact ⟨fun x ↦ E.choose x, fun {x y} h ↦ E.choose_spec x (hA.mem_toFinset.mpr x.2)
    y (hA.mem_toFinset.mpr y.2) (A.adj_sub h)⟩

end Erdos74.Obstruction
