import Mathlib

/-!
# Coloring from transversals of short odd walks

Suppose that at every scale `j` at most `j` exceptional edges suffice to hit every
odd closed walk of length at most `walkBound j`. Then the graph is four-colorable.
For each connected component we grow neighborhoods about a root and the endpoints
of the exceptional edges. The vertices that enter at a given step form a bipartite
layer, and adjacent vertices' layer indices differ by at most one.
-/

open SimpleGraph Finset

namespace Erdos74.Obstruction

universe u v
variable {V : Type u} {W : Type v}

noncomputable def ends (F : Finset (Sym2 V)) : Finset V := by
  classical exact F.biUnion Sym2.toFinset

lemma ends_card (F : Finset (Sym2 V)) : (ends F).card ≤ F.card * 2 := by
  classical
  calc
    (ends F).card ≤ ∑ e ∈ F, e.toFinset.card := card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := sum_le_sum (fun e _ ↦ by rw [Sym2.card_toFinset]; split <;> decide)
    _ = F.card * 2 := by simp

lemma end_mem {F : Finset (Sym2 V)} {x : V} {e : Sym2 V} (he : e ∈ F) (hx : x ∈ e) : x ∈ ends F := by
  classical exact mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.2 hx⟩

/-- Number of centers allowed at step `i`, including one component-root. -/
def centerBound : ℕ → ℕ
  | 0 => 1
  | i + 1 => centerBound i + (i + 1) * 2

/-- Length needed to detect an odd walk in a non-bipartite layer at step `j + 1`. -/
def walkBound (j : ℕ) : ℕ := 2 * (centerBound (j + 1) * (2 * (j + 1) + 1) + (j + 1)) + 1

/-- All closed walks up to the given length are even. -/
def ShortEven (G : SimpleGraph V) (r : ℕ) := ∀ z, ∀ w : G.Walk z z, w.length ≤ r → Even w.length

/-- Glue bounded colorings of consecutive layers, using two palettes. -/
theorem color_layered {V : Type*} (G : SimpleGraph V) (idx : V → ℕ) (k : ℕ)
    (hnear : ∀ {x y}, G.Adj x y → idx x ≤ idx y + 1)
    (hc : ∀ i : ℕ, (G.induce {x | idx x = i}).Colorable k) : G.Colorable (2 * k) := by
  classical
  let c (i : ℕ) := (hc i).some
  let bulk (v : V) : Fin k := c (idx v) ⟨v, rfl⟩
  let parity (v : V) : Fin 2 := ⟨idx v % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk (fun v ↦ finProdFinEquiv (parity v, bulk v)) ?_⟩
  intro x y hxy heq
  have hp := finProdFinEquiv.injective heq
  have h1 : idx x % 2 = idx y % 2 := congrArg Fin.val (congrArg Prod.fst hp)
  have hl := hnear hxy
  have hr := hnear hxy.symm
  have hidx : idx x = idx y := by omega
  have hcol : bulk x = bulk y := congrArg Prod.snd hp
  have hc' := (c (idx x)).valid (show (G.induce {z | idx z = idx x}).Adj ⟨x, rfl⟩ ⟨y, hidx.symm⟩ from hxy)
  apply hc'
  have hb (v : V) (j : ℕ) (hv : idx v = j) : bulk v = c j ⟨v, hv⟩ := by
    subst j
    rfl
  exact hcol.trans (hb y (idx x) hidx.symm)

/-- A union of balls about `T` is unchanged by deleting edges whose endpoints lie in `T`:
this is the nontrivial direction, as a statement about walks. -/
theorem stopBeforeDeletion {V : Type*} {G : SimpleGraph V} (F : Set (Sym2 V)) (T : Set V)
    (hT : ∀ x y : V, s(x, y) ∈ F → x ∈ T) {v z : V} (p : G.Walk v z) (hz : z ∈ T) :
    ∃ z' ∈ T, ∃ q : (G.deleteEdges F).Walk v z', q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, hz, .nil, le_rfl⟩
  | @cons x y z hxy p ih =>
    by_cases hf : s(x, y) ∈ F
    · exact ⟨x, hT x y hf, .nil, Nat.zero_le _⟩
    · obtain ⟨z', hz', q, hq⟩ := ih hz
      exact ⟨z', hz', .cons (deleteEdges_adj.mpr ⟨hxy, hf⟩) q, Nat.succ_le_succ hq⟩

def Within (D : SimpleGraph V) (k : ℕ) (x y : V) := ∃ p : D.Walk x y, p.length ≤ k

def Around (D : SimpleGraph V) (T : Finset V) (R : ℕ) (x : V) := ∃ y ∈ T, Within D R x y

def hops (D : SimpleGraph V) (T : Finset V) (k : ℕ) : SimpleGraph T where
  Adj a b := a ≠ b ∧ Within D k a.1 b.1
  symm := ⟨by
    rintro a b ⟨hne, p, hp⟩
    exact ⟨hne.symm, p.reverse, by simpa only [Walk.length_reverse] using hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma lift_hops {D : SimpleGraph V} {T : Finset V} {k : ℕ} {a b : ↥T}
    (p : (hops D T k).Walk a b) : Within D (p.length * k) a.1 b.1 := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons h w ih =>
    obtain ⟨p, hp⟩ := h.2
    obtain ⟨q, hq⟩ := ih
    refine ⟨p.append q, ?_⟩
    rw [Walk.length_append, Walk.length_cons, Nat.add_mul]
    omega

/-- A union of R-balls about t centers is bipartite when ambient short odd walks
are absent at length `2 * (t * (2R + 1) + R) + 1`. The mapped subgraph need not be induced. -/
theorem color_around (D : SimpleGraph V) (J : SimpleGraph W) (m : W → V)
    (ha : ∀ {x y}, J.Adj x y → D.Adj (m x) (m y))
    (T : Finset V) (R : ℕ) (hb : ∀ x, Around D T R (m x))
    (hn : ShortEven D (2 * (T.card * (2 * R + 1) + R) + 1)) : J.Colorable 2 := by
  classical
  have hc (x : W) : ∃ t : ↥T, ∃ p : D.Walk (m x) t.val, p.length ≤ R := by
    obtain ⟨t, ht, p, hp⟩ := hb x
    exact ⟨⟨t, ht⟩, p, hp⟩
  choose t p hp using hc
  -- Centers of adjacent vertices either agree or are connected by a single hop.
  let B := hops D T (2 * R + 1)
  have link {x y : W} (h : J.Adj x y) : B.Reachable (t x) (t y) := by
    by_cases he : t x = t y
    · exact he ▸ Reachable.rfl
    · apply Adj.reachable
      refine ⟨he, (p x).reverse.append ((p y).cons (ha h)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, Walk.length_cons]
      have := hp x; have := hp y; omega
  have chain {x y : W} (w : J.Walk x y) : B.Reachable (t x) (t y) := by
    induction w with
    | nil => exact Reachable.rfl
    | cons h _ ih => exact (link h).trans ih
  apply colorable_iff_forall_connectedComponent.2
  intro C
  obtain ⟨a, haC⟩ := C.nonempty_supp
  -- A simple path in the finite graph of centers uses at most `T.card` hops.
  have walk (x : C) : ∃ q : D.Walk (t a).val (m x.val), q.length ≤ T.card * (2 * R + 1) + R := by
    have hr : J.Reachable a x.val := ConnectedComponent.exact ((C.mem_supp_iff _).1 haC |>.trans ((C.mem_supp_iff _).1 x.prop).symm)
    obtain ⟨w, hw⟩ := (chain hr.some).exists_isPath
    have hle : w.length ≤ T.card := by simpa using hw.length_lt.le
    obtain ⟨q, hq⟩ := lift_hops w
    refine ⟨q.append (p x.val).reverse, ?_⟩
    simp only [Walk.length_append, Walk.length_reverse]
    exact Nat.add_le_add (hq.trans (Nat.mul_le_mul_right _ hle)) (hp _)
  choose q hq using walk
  -- A conflict for the walk-parity coloring closes a short odd walk through the anchor.
  refine ⟨Coloring.mk (fun x ↦ (⟨(q x).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro x y hxy he
  have hv : (q x).length % 2 = (q y).length % 2 := congrArg Fin.val he
  let w := (q x).append ((q y).reverse.cons (ha (show J.Adj x.val y.val from hxy)))
  have hl : w.length = (q x).length + ((q y).length + 1) := by simp [w]
  obtain ⟨b, hb⟩ := hn _ w (hl ▸ (by have := hq x; have := hq y; omega))
  omega

noncomputable def centers (F : ℕ → Finset (Sym2 V)) (z : V) : ℕ → Finset V
  | 0 => {z}
  | i + 1 => by classical exact centers F z i ∪ ends (F (i + 1))

private lemma centers_mono_step (F : ℕ → Finset (Sym2 V)) (z : V) (i : ℕ) :
    centers F z i ⊆ centers F z (i + 1) := by classical exact subset_union_left

private lemma root_mem_centers (F : ℕ → Finset (Sym2 V)) (z : V) (i : ℕ) : z ∈ centers F z i := by
  induction i with
  | zero => exact mem_singleton_self _
  | succ i ih => exact centers_mono_step F z i ih

private lemma end_mem_centers {F : ℕ → Finset (Sym2 V)} (hF : ∀ i, (F i).card ≤ i) (z : V) (i : ℕ)
    {x y : V} (h : s(x, y) ∈ F i) : x ∈ centers F z i := by
  classical
  cases i with
  | zero => simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero (hF 0))] at h
  | succ i => exact mem_union_right _ (end_mem h (Sym2.mem_mk_left ..))

private lemma card_centers_le {F : ℕ → Finset (Sym2 V)} (hF : ∀ i, (F i).card ≤ i) (z : V) (i : ℕ) :
    (centers F z i).card ≤ centerBound i := by
  classical
  induction i with
  | zero => simp [centers, centerBound]
  | succ i ih => exact (card_union_le ..).trans <| Nat.add_le_add ih <| (ends_card _).trans (Nat.mul_le_mul_right _ (hF _))

/-- Four colors suffice: grow successive neighborhoods about all previous exceptional edges,
choose a first layer for each vertex of a component, and alternate two bipartite palettes. -/
theorem fourColorable_of_cuts (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V))
    (hF : ∀ i, (F i).card ≤ i) (hn : ∀ i, ShortEven (G.deleteEdges (F i)) (walkBound i)) : G.Colorable 4 := by
  classical
  apply colorable_iff_forall_connectedComponent.2
  intro C
  obtain ⟨z, hz⟩ := C.nonempty_supp
  have ex (x : C) : ∃ i, Around G (centers F z i) i x.val := by
    have hr : G.Reachable x.val z := ConnectedComponent.exact (((C.mem_supp_iff _).1 x.prop).trans ((C.mem_supp_iff _).1 hz).symm)
    obtain ⟨p⟩ := hr
    exact ⟨p.length, z, root_mem_centers _ _ _, p, le_rfl⟩
  -- Take the first neighborhood containing the vertex. The root ensures coverage.
  let idx (x : C) := Nat.find (ex x)
  have hi (x : C) : Around G (centers F z (idx x)) (idx x) x.val := Nat.find_spec (ex x)
  apply color_layered C.toSimpleGraph idx 2
  · intro x y hxy
    obtain ⟨a, ha, p, hp⟩ := hi y
    exact Nat.find_min' (ex x) ⟨a, centers_mono_step _ _ _ ha, p.cons (show G.Adj x.val y.val from hxy), Nat.succ_le_succ hp⟩
  · rintro (_ | j)
    · have hz' (x : {x : C | idx x = 0}) : x.val.val = z := by
        have hh := hi x.val
        rw [show idx x.val = 0 from x.prop] at hh
        obtain ⟨a, ha, p, hp⟩ := hh
        exact (Walk.eq_of_length_eq_zero (p := p) (Nat.eq_zero_of_le_zero hp)).trans (mem_singleton.mp ha)
      refine ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) ?_⟩
      intro x y hxy
      exact ((show G.Adj x.val.val y.val.val from hxy).ne ((hz' x).trans (hz' y).symm)).elim
    · let T := centers F z (j + 1)
      refine color_around (G.deleteEdges (F j)) _ (fun x ↦ x.val.val) ?_ T (j + 1) ?_ ?_
      · intro x y hxy
        refine deleteEdges_adj.mpr ⟨hxy, ?_⟩
        intro he
        have hidx : idx x.val ≤ j := Nat.find_min' (ex x.val) ⟨x.val.val, end_mem_centers hF z j he, Walk.nil, Nat.zero_le _⟩
        have hx : idx x.val = j + 1 := x.prop
        omega
      · intro x
        have hh := hi x.val
        rw [show idx x.val = j + 1 from x.prop] at hh
        obtain ⟨a, ha, p, hp⟩ := hh
        obtain ⟨b, hb, q, hq⟩ := stopBeforeDeletion (F j) T (fun _ _ he ↦ centers_mono_step _ _ _ (end_mem_centers hF z j he)) p ha
        exact ⟨b, hb, q, hq.trans hp⟩
      · intro x w hw
        apply hn j x w (hw.trans ?_)
        unfold walkBound
        gcongr
        exact card_centers_le hF z (j + 1)

end Erdos74.Obstruction
