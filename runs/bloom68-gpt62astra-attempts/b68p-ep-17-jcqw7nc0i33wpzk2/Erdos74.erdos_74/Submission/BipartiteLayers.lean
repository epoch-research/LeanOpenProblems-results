import FormalConjecturesUtil

/-!
# A slow edge-deletion bound forcing a four-coloring

First `witness` bounds the size needed to certify that *no single* set of `k`
edges repairs all small induced subgraphs. Next `near_bip` turns local
bipartiteness into bipartiteness on a neighborhood of finitely many centers:
only the center and the parity of a short path matter for the color of each
vertex. In `four_local` we use the endpoints of the successive deletion sets
as centers. Layers of the resulting neighborhoods are bipartite in the
original graph and can be colored with alternating pairs of colors.
-/

namespace Erdos74.Counterexample

open SimpleGraph Finset Filter
variable {V : Type*}

def Good (G : SimpleGraph V) (X : Set V) (c : V → Fin 2) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → c x ≠ c y

def Bip (G : SimpleGraph V) (X : Set V) : Prop := ∃ c, Good G X c

theorem Good.subset {G : SimpleGraph V} {X Y : Set V} {c} (h : Good G Y c)
    (hXY : X ⊆ Y) : Good G X c := fun x hx y hy ↦ h x (hXY hx) y (hXY hy)

theorem Bip.subset {G : SimpleGraph V} {X Y : Set V} (h : Bip G Y) (hXY : X ⊆ Y) : Bip G X :=
  ⟨h.choose, h.choose_spec.subset hXY⟩

/-- Uniform bound for the finite certificate when the deletion budget is k. -/
def witnessBound (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + (L + 1)^2 * witnessBound L k

/-- Either k edges suffice simultaneously for all small vertex sets, or there
is a bounded vertex set which cannot be repaired with any k edges. -/
theorem witness {L : ℕ} (k : ℕ) (G : SimpleGraph V)
    (h : ∀ E : Finset (Sym2 V), E.card ≤ k →
      ∃ S : Finset V, S.card ≤ L ∧ ¬Bip (G.deleteEdges ↑E) ↑S) :
    ∃ W : Finset V, W.card ≤ witnessBound L k ∧
      ∀ E : Finset (Sym2 V), E.card ≤ k → ¬Bip (G.deleteEdges ↑E) ↑W := by
  classical
  induction k generalizing G with
  | zero =>
    obtain ⟨W,hc,hw⟩ := h ∅ (by simp)
    exact ⟨W,hc, fun E hE => by simpa [Finset.card_eq_zero.mp (by omega : E.card = 0)] using hw⟩
  | succ k ih =>
    obtain ⟨S,hSc,hS⟩ := h ∅ (by simp)
    simp only [coe_empty, deleteEdges_empty] at hS
    have further (e : Sym2 V) : ∃ T : Finset V, T.card ≤ witnessBound L k ∧
        ∀ D : Finset (Sym2 V), D.card ≤ k → ¬Bip ((G.deleteEdges {e}).deleteEdges ↑D) ↑T := by
      apply ih
      intro D hD
      have h' := h (insert e D) ((card_insert_le e D).trans (Nat.succ_le_succ hD))
      simpa [SimpleGraph.deleteEdges_deleteEdges] using h'
    choose T hTc hT using further
    let W := S ∪ S.sym2.biUnion T
    refine ⟨W, ?_, ?_⟩
    · have hec : S.sym2.card ≤ (L+1)^2 := by
        rw [Finset.card_sym2]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      exact (Finset.card_union_le _ _).trans <| Nat.add_le_add hSc <|
        (Finset.card_biUnion_le_card_mul _ _ _ fun e _ ↦ hTc e).trans (Nat.mul_le_mul_right _ hec)
    · intro D hD hB
      have hSB : Bip (G.deleteEdges ↑D) ↑S := hB.subset (by dsimp [W]; simp)
      obtain ⟨e,heS,heD⟩ : ∃ e ∈ S.sym2, e ∈ D := by
        by_contra! hh
        apply hS
        obtain ⟨c,hc⟩ := hSB
        refine ⟨c, fun x hx y hy hxy ↦ hc x hx y hy (SimpleGraph.deleteEdges_adj.mpr ⟨hxy,?_⟩)⟩
        exact hh _ (mk_mem_sym2_iff.mpr ⟨hx,hy⟩)
      have hTD : Bip (G.deleteEdges ↑D) ↑(T e) := hB.subset (by
        intro v hv; exact mem_union_right _ (mem_biUnion.mpr ⟨e,heS,hv⟩))
      apply hT e (D.erase e) (by rw [card_erase_of_mem heD]; omega)
      have hdel : ({e} : Set (Sym2 V)) ∪ (D.erase e : Set (Sym2 V)) = ↑D := by
        ext a; simp; grind
      simpa only [SimpleGraph.deleteEdges_deleteEdges, hdel] using hTD

/-- Vertices at distance at most r from C. -/
def near (G : SimpleGraph V) (C : Finset V) : ℕ → Set V
  | 0 => ↑C
  | r + 1 => near G C r ∪ {x | ∃ y ∈ near G C r, G.Adj y x}

theorem center_near (G : SimpleGraph V) (C : Finset V) (r : ℕ) : (C : Set V) ⊆ near G C r := by
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih => exact ih.trans Set.subset_union_left

theorem near_mono (G : SimpleGraph V) {C D : Finset V} (h : C ⊆ D) (r : ℕ) :
    near G C r ⊆ near G D r := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro x hx; rcases hx with hx | ⟨y,hy,hxy⟩
    · exact Or.inl (ih hx)
    · exact Or.inr ⟨y,ih hy,hxy⟩

theorem near_delete (G : SimpleGraph V) (C : Finset V) (E : Finset (Sym2 V))
    (h : ∀ x y, s(x,y) ∈ E → y ∈ C) (r : ℕ) : near G C r ⊆ near (G.deleteEdges ↑E) C r := by
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih =>
    intro x hx; rcases hx with hx | ⟨y,hy,hyx⟩
    · exact Or.inl (ih hx)
    · by_cases hd : s(y,x) ∈ E
      · exact center_near _ _ _ (h _ _ hd)
      · exact Or.inr ⟨y, ih hy, SimpleGraph.deleteEdges_adj.mpr ⟨hyx,hd⟩⟩

private theorem flip (a b : Fin 2) (h : a ≠ b) : 1 + a = b := by
  revert a b; decide

/-- Picking a short path to a center determines the color, up to a fixed bit. -/
theorem pathPin (G : SimpleGraph V) (C : Finset V) {r : ℕ} {x : V} (hx : x ∈ near G C r) :
    ∃ (P : Finset V) (s : C) (z : Fin 2), x ∈ P ∧ P.card ≤ r+1 ∧
      ∀ c : V → Fin 2, Good G ↑P c → z + c s = c x := by
  classical
  induction r generalizing x with
  | zero => exact ⟨{x},⟨x,hx⟩,0,by simp,by simp,fun _ _ ↦ zero_add _⟩
  | succ r ih =>
    rcases hx with hx | ⟨y,hy,hyx⟩
    · obtain ⟨P,s,z,hx,hP,he⟩ := ih hx
      exact ⟨P,s,z,hx,by omega,he⟩
    · obtain ⟨P,s,z,hy,hP,he⟩ := ih hy
      refine ⟨insert x P,s,1 + z, by simp,(card_insert_le _ _).trans (Nat.succ_le_succ hP),?_⟩
      intro c hc
      rw [add_assoc,he c (hc.subset (by simp))]
      exact flip _ _ (hc _ (mem_insert_of_mem hy) _ (mem_insert_self ..) hyx)

/-- A neighborhood of d centers at radius r is bipartite whenever all vertex
sets of size at most (2d)^2 (2r+2) induce bipartite graphs. -/
theorem near_bip (G : SimpleGraph V) (C : Finset V) (r : ℕ)
    (h : ∀ P : Finset V, P.card ≤ ((C.card*2)*(C.card*2)) * (2*(r+1)) → Bip G ↑P) :
    Bip G (near G C r) := by
  classical
  let B := near G C r
  choose P s z hmem hcard hcert using fun x : B ↦ pathPin G C x.property
  let tag (x : B) : C × Fin 2 := (s x,z x)
  let ev (d : V → Fin 2) (p : C × Fin 2) := p.2 + d p.1
  let occurs (p q : C × Fin 2) := ∃ x y : B, G.Adj x y ∧ tag x = p ∧ tag y = q
  have one (p q : C × Fin 2) : ∃ W : Finset V, W.card ≤ 2*(r+1) ∧
      ∀ d : V → Fin 2, Good G ↑W d → occurs p q → ev d p ≠ ev d q := by
    by_cases hocc : occurs p q
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := hocc
      refine ⟨P x ∪ P y,(card_union_le ..).trans (by have := hcard x; have := hcard y; omega),?_⟩
      intro d hd _
      have ex : ev d (tag x) = d x := hcert x d (hd.subset (by simp))
      have ey : ev d (tag y) = d y := hcert y d (hd.subset (by simp))
      rw [ex,ey]
      exact hd _ (mem_union_left _ (hmem x)) _ (mem_union_right _ (hmem y)) hxy
    · exact ⟨∅,by simp,fun _ _ h' ↦ (hocc h').elim⟩
  choose W hW hc using fun t : (C × Fin 2) × (C × Fin 2) ↦ one t.1 t.2
  let U := Finset.univ.biUnion W
  have hu : U.card ≤ ((C.card*2)*(C.card*2)) * (2*(r+1)) := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ W _ fun a _ ↦ hW a
  obtain ⟨d,hd⟩ := h U hu
  refine ⟨fun x ↦ if hx : x ∈ B then ev d (tag ⟨x,hx⟩) else 0,?_⟩
  intro x hx y hy hxy
  let X : B := ⟨x,hx⟩; let Y : B := ⟨y,hy⟩
  simp only [dif_pos (show x ∈ B from hx),dif_pos (show y ∈ B from hy)]
  apply hc (tag X,tag Y) d (hd.subset (by
    intro a ha; exact mem_biUnion.mpr ⟨_,mem_univ _,ha⟩))
  exact ⟨X,Y,hxy,rfl,rfl⟩

def centBound (i : ℕ) := (i+1) * (i*2) + i
def localBound (i : ℕ) := ((centBound (i+1)*2)*(centBound (i+1)*2)) * (2*(i+1+1))

/-- Hitting the small obstructions simultaneously at each scale yields 4 colors. -/
theorem four_local (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V)) (he : ∀ i, (E i).card ≤ i)
    (hlocal : ∀ i (P : Finset V), P.card ≤ localBound i → Bip (G.deleteEdges ↑(E i)) ↑P)
    (T : Finset V) : ∃ c : T → Fin 2 × Fin 2,
      ∀ x y : T, G.Adj x y → c x ≠ c y := by
  classical
  let A (i : ℕ) := (E i).biUnion Sym2.toFinset
  have ha i : (A i).card ≤ i*2 := by
    apply le_trans (Finset.card_biUnion_le_card_mul _ _ 2 fun e _ ↦ ?_) (Nat.mul_le_mul_right 2 (he i))
    rw [Sym2.card_toFinset]; split <;> decide
  have hend i (x y : V) (h : s(x,y) ∈ E i) : y ∈ A i := by
    exact mem_biUnion.mpr ⟨_,h,by simp⟩
  -- Accumulate the ends of the deleted edges. Add the test set only once its size
  -- fits in the center budget.
  let C (i : ℕ) := (range (i+1)).biUnion A ∪ (if T.card ≤ i then T else ∅)
  have hc (i : ℕ) : (C i).card ≤ centBound i := by
    apply le_trans (Finset.card_union_le ..) (Nat.add_le_add ?_ ?_)
    · have := Finset.card_biUnion_le_card_mul (range (i+1)) A (i*2) (fun j hj ↦
          (ha j).trans (Nat.mul_le_mul_right 2 (by simpa using Finset.mem_range.mp hj)))
      simpa using this
    · split <;> simp_all
  have ac (i j : ℕ) (h : i ≤ j) : A i ⊆ C j := fun _ hx ↦ mem_union_left _ <|
    mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hx⟩
  have hmono (i : ℕ) : C i ⊆ C (i+1) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
      exact ac j _ (by have := mem_range.mp hj; omega) hx
    · by_cases ht : T.card ≤ i
      · have ht' : T.card ≤ i+1 := by omega
        exact mem_union_right _ (by simpa [ht,ht'] using hx)
      · simp [ht] at hx
  -- The layers are indexed by the first neighborhood to contain the vertex.
  let D (i : ℕ) := near G (C i) i
  have had (i : ℕ) {x y : V} (hx : x ∈ D i) (hxy : G.Adj x y) : y ∈ D (i+1) :=
    Or.inr ⟨x, near_mono G (hmono i) i hx,hxy⟩
  let S (i : ℕ) := {x | x ∈ D i ∧ ∀ j < i, x ∉ D j}
  have hbs (i : ℕ) : Bip G (S i) := by
    cases i with
    | zero =>
      have hc0 : C 0 = ∅ := card_eq_zero.mp (by simpa [centBound] using hc 0)
      refine ⟨fun _ ↦ 0, fun x hx ↦ ?_⟩
      have h := hx.1; simp [D,near,hc0] at h
    | succ i =>
      let H := G.deleteEdges ↑(E i)
      obtain ⟨c,h⟩ := near_bip H (C (i+1)) (i+1) fun P hp ↦ hlocal i P <|
        hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right 2 (hc _))
          (Nat.mul_le_mul_right 2 (hc _))))
      have hd : D (i+1) ⊆ near H (C (i+1)) (i+1) := near_delete G _ _
        (fun x y h ↦ ac i _ (by omega) (hend i x y h)) _
      refine ⟨c,fun x hx y hy hxy ↦ h x (hd hx.1) y (hd hy.1) (deleteEdges_adj.mpr ⟨hxy,?_⟩)⟩
      intro hyx
      exact hy.2 i (by omega) (center_near G (C i) i (ac i i le_rfl (hend i _ _ hyx)))
  -- Edges stay in a layer or join consecutive layers. One bit records the layer
  -- parity, and the other is the color within that layer.
  choose b hb using hbs
  have touched (x : T) : ∃ i, (x : V) ∈ D i := ⟨T.card,center_near G _ _ (mem_union_right _ (by simp))⟩
  let rk (x : T) := Nat.find (touched x)
  have hr (x : T) : (x : V) ∈ S (rk x) := ⟨Nat.find_spec (touched x),fun j hj ↦ Nat.find_min _ hj⟩
  refine ⟨fun x ↦ (⟨rk x % 2, by omega⟩, b (rk x) x), ?_⟩
  intro x y hxy hEq
  have h1 : rk y ≤ rk x + 1 := Nat.find_min' (touched y) (had _ (hr x).1 hxy)
  have h2 : rk x ≤ rk y + 1 := Nat.find_min' (touched x) (had _ (hr y).1 hxy.symm)
  have h3 : rk x % 2 = rk y % 2 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) hEq
  have h4 : rk x = rk y := by omega
  have h5 : b (rk x) x = b (rk y) y := congrArg Prod.snd hEq
  exact hb _ x (hr x) y (h4.symm ▸ hr y) hxy (h4.symm ▸ h5)

private theorem cap (L k : ℕ) : witnessBound L k + 1 ≤ (L+1)^(2*k+1) := by
  induction k with
  | zero => simp [witnessBound]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, pow_add, witnessBound]
    calc
      _ ≤ (witnessBound L k+1)*(L+1)^2 := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- Size threshold at which the search-tree witness for budget `k` still fits. -/
def cutoff (k : ℕ) := k + (128*(k+2)^5)^(2*k+1)

private theorem large_cutoff (k : ℕ) : witnessBound (localBound k) k ≤ cutoff k := by
  have hc : localBound k + 1 ≤ 128*(k+2)^5 := by unfold localBound centBound; ring_nf; omega
  apply (Nat.le_succ _).trans <| (cap (localBound k) k).trans <|
    (Nat.pow_le_pow_left hc _).trans (Nat.le_add_left ..)

/-- A function tending to infinity so slowly that `slow n ≤ k` throughout the
range of witness sizes needed at scale `k`. -/
def slow (n : ℕ) : ℕ := Nat.find (show ∃ k, n ≤ cutoff k from ⟨n,Nat.le_add_right ..⟩)

theorem tends_slow : Tendsto slow atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(range b).sup cutoff + 1,fun n hn ↦ ?_⟩
  by_contra! h
  have hk : cutoff (slow n) ≤ (range b).sup cutoff := le_sup (f := cutoff) (mem_range.mpr h)
  have hspec : n ≤ cutoff (slow n) := by unfold slow; exact Nat.find_spec (p := fun k ↦ n ≤ cutoff k) _
  omega

theorem four_global (G : SimpleGraph V)
    (h : ∀ P : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ slow P.card ∧ Bip (G.deleteEdges ↑E) ↑P) :
    G.Colorable 4 := by
  classical
  have hit (i : ℕ) : ∃ E : Finset (Sym2 V), E.card ≤ i ∧
      ∀ P : Finset V, P.card ≤ localBound i → Bip (G.deleteEdges ↑E) ↑P := by
    by_contra! h'
    obtain ⟨W,hw,hn⟩ := witness i G h'
    obtain ⟨E,hE,hB⟩ := h W
    exact hn E (hE.trans <| Nat.find_min' _ (hw.trans (large_cutoff i))) hB
  choose E he hlocal using hit
  obtain ⟨col⟩ : Nonempty (G.Coloring (Fin 2 × Fin 2)) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro A hA
    let claim := four_local G E he hlocal hA.toFinset
    let c := claim.choose
    have hc := claim.choose_spec
    exact Coloring.mk (fun x ↦ c ⟨x.val,hA.mem_toFinset.mpr x.property⟩) fun {x y} hxy ↦
      hc _ _ (A.adj_sub hxy)
  simpa using col.colorable

end Erdos74.Counterexample
