import Submission.Local

/-! # Coloring by layers of expanding neighborhoods

Work in one connected component at a time. At scale `n > 0` the centers contain a
root and both endpoints of all repairs through scale `n`. Expanding by radius `n`
ensures that neighbors enter the filtration at most one step apart. The repair at
scale `n` two-colors the next shell, since its deleted edges lie in the inner layer.
-/

namespace E74

/-- A closed-walk test at scale `k` long enough for the ball lemma on the next layer. -/
def layerLimit (b : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  max k (b ((k + 1) * (k + 3)) (k + 1))

variable {V : Type*} {G : SimpleGraph V}

private theorem mem_near_of_center {S : Finset V} {r : ℕ} {x : V} (hx : x ∈ S) :
    x ∈ Near G S r := ⟨x, hx, .nil, Nat.zero_le _⟩

private theorem near_next {S T : Finset V} {r : ℕ} {x y : V}
    (hST : S ⊆ T) (hx : x ∈ Near G S r) (hxy : G.Adj x y) : y ∈ Near G T (r + 1) := by
  obtain ⟨a, ha, p, hp⟩ := hx
  refine ⟨a, hST ha, p.concat hxy, ?_⟩
  simpa only [SimpleGraph.Walk.length_concat] using Nat.add_le_add_right hp 1

section Centers

variable [DecidableEq V]

private def endpoints (F : Finset (Sym2 V)) : Finset V := F.biUnion Sym2.toFinset

private theorem mem_endpoints {F : Finset (Sym2 V)} {e : Sym2 V} {x : V}
    (he : e ∈ F) (hx : x ∈ e) : x ∈ endpoints F :=
  Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hx⟩

private theorem card_endpoints (F : Finset (Sym2 V)) : (endpoints F).card ≤ F.card * 2 := by
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

/-- Start with the empty layer; at each positive scale insert the root and the
endpoints of that scale's repair, retaining all earlier centers. -/
private def centers (a : V) (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V
  | 0 => ∅
  | n + 1 => insert a (centers a E n ∪ endpoints (E (n + 1)))

private theorem centers_step (a : V) (E : ℕ → Finset (Sym2 V)) (n : ℕ) :
    centers a E n ⊆ centers a E (n + 1) :=
  fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

private theorem endpoints_subset_centers (a : V) (E : ℕ → Finset (Sym2 V))
    (h0 : E 0 = ∅) (n : ℕ) : endpoints (E n) ⊆ centers a E n := by
  cases n with
  | zero => simp [h0, endpoints]
  | succ n => exact fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

private theorem card_centers (a : V) (E : ℕ → Finset (Sym2 V))
    (hE : ∀ n, (E n).card ≤ n) (n : ℕ) : (centers a E n).card ≤ n * (n + 2) := by
  induction n with
  | zero => simp [centers]
  | succ n ih =>
    have he := (card_endpoints (E (n + 1))).trans (Nat.mul_le_mul_right 2 (hE (n + 1)))
    calc
      (centers a E (n + 1)).card ≤ (centers a E n ∪ endpoints (E (n + 1))).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ((centers a E n).card + (endpoints (E (n + 1))).card) + 1 :=
        Nat.succ_le_succ (Finset.card_union_le _ _)
      _ ≤ (n * (n + 2) + (n + 1) * 2) + 1 := Nat.succ_le_succ (Nat.add_le_add ih he)
      _ = (n + 1) * (n + 1 + 2) := by ring

/-- Removing edges whose endpoints are centers preserves the radius bound: follow
an original walk, restarting with a length-zero walk whenever a deleted edge is crossed. -/
private theorem near_after_deletion {F : Finset (Sym2 V)} {S : Finset V} {r : ℕ}
    (hF : endpoints F ⊆ S) : Near G S r ⊆ Near (G.deleteEdges (F : Set (Sym2 V))) S r := by
  have aux {a v : V} (p : G.Walk a v) :
      a ∈ S → v ∈ Near (G.deleteEdges (F : Set (Sym2 V))) S p.length := by
    induction p using SimpleGraph.Walk.concatRec with
    | Hnil => exact mem_near_of_center
    | @Hconcat a v w p hvw ih =>
      intro ha
      by_cases he : s(v, w) ∈ F
      · exact mem_near_of_center (hF (mem_endpoints he (Sym2.mem_mk_right v w)))
      · rw [SimpleGraph.Walk.length_concat]
        exact near_next (fun _ hx => hx) (ih ha) (SimpleGraph.deleteEdges_adj.mpr ⟨hvw, he⟩)
  rintro v ⟨a, ha, p, hp⟩
  obtain ⟨a', ha', q, hq⟩ := aux p ha
  exact ⟨a', ha', q, hq.trans hp⟩

private theorem bipOn_shell {S T : Finset V} {F : Finset (Sym2 V)} {r : ℕ}
    (hF : endpoints F ⊆ S) (hST : S ⊆ T)
    (hb : BipOn (G.deleteEdges (F : Set (Sym2 V)))
      (Near (G.deleteEdges (F : Set (Sym2 V))) T (r + 1))) :
    BipOn G (Near G T (r + 1) \ Near G S r) := by
  obtain ⟨c, hc⟩ := hb
  have hnear := near_after_deletion (G := G) (r := r + 1) (hF.trans hST)
  refine ⟨c, ?_⟩
  intro x y hx hy hxy
  apply hc (hnear hx.1) (hnear hy.1) (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, ?_⟩)
  intro he
  exact hx.2 (mem_near_of_center (hF (mem_endpoints he (Sym2.mem_mk_left x y))))

end Centers

/-- Use parity of the first shell index to separate consecutive shells, and the
shell's own two-coloring to separate adjacent vertices of the same index. -/
private theorem component_colorable_of_shells (K : G.ConnectedComponent) (W : ℕ → Set V)
    (h0 : W 0 = ∅) (hit : ∀ x : K, ∃ i, (x : V) ∈ W (i + 1))
    (step : ∀ {i : ℕ} {x y : V}, x ∈ W i → G.Adj x y → y ∈ W (i + 1))
    (hshell : ∀ i, BipOn G (W (i + 1) \ W i)) : K.toSimpleGraph.Colorable 4 := by
  classical
  choose col hcol using hshell
  let index (x : K) := Nat.find (hit x)
  have hmem (x : K) : (x : V) ∈ W (index x + 1) := Nat.find_spec (hit x)
  have hmin (x : K) {i : ℕ} (hx : (x : V) ∈ W (i + 1)) : index x ≤ i :=
    Nat.find_min' (hit x) hx
  have inShell (x : K) : (x : V) ∈ W (index x + 1) \ W (index x) := by
    refine ⟨hmem x, ?_⟩
    cases hi : index x with
    | zero => simp [h0]
    | succ i =>
      intro hx
      have := hmin x hx
      omega
  let color (x : K) : Fin 2 × Fin 2 :=
    (⟨index x % 2, Nat.mod_lt _ (by decide)⟩, col (index x) x)
  refine ⟨SimpleGraph.Coloring.mk (fun x => finProdFinEquiv (color x)) ?_⟩
  intro x y hxy heq
  change G.Adj (x : V) (y : V) at hxy
  have he : color x = color y := finProdFinEquiv.injective heq
  have parity : index x % 2 = index y % 2 := congrArg (fun t : Fin 2 × Fin 2 => t.1.val) he
  have hx := hmin x (step (hmem y) hxy.symm)
  have hy := hmin y (step (hmem x) hxy)
  have same : index x = index y := by omega
  have hcolors : col (index x) x = col (index y) y := congrArg Prod.snd he
  have hys := inShell y
  rw [← same] at hys hcolors
  exact hcol (index x) (inShell x) hys hxy hcolors

/-- Uniform short-even repairs at the prescribed scales imply finite colorability.
In fact the shells give a four-coloring, with the same four colors in every component. -/
theorem colorable_of_scales {V : Type*} (G : SimpleGraph V) (b : ℕ → ℕ → ℕ)
    (balls : ∀ {H : SimpleGraph V} {S : Finset V} {m r L : ℕ},
      S.card ≤ m → b m r ≤ L → ShortEven H L → BipOn H (Near H S r))
    (h : ∀ k, ∃ E : Finset (Sym2 V), E.card ≤ k ∧
      ShortEven (G.deleteEdges (E : Set (Sym2 V))) (layerLimit b k)) :
    ∃ C : ℕ, G.Colorable C := by
  classical
  choose E hcard hshort using h
  have hempty : E 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard 0))
  refine ⟨4, SimpleGraph.colorable_iff_forall_connectedComponent.mpr ?_⟩
  intro K
  obtain ⟨a, ha⟩ := K.nonempty_supp
  let W (i : ℕ) := Near G (centers a E i) i
  apply component_colorable_of_shells K W
  · simp [W, Near, centers]
  · intro x
    obtain ⟨p⟩ := K.reachable_of_mem_supp ha x.property
    exact ⟨p.length, a, Finset.mem_insert_self _ _, p, Nat.le_succ _⟩
  · intro i x y hx hxy
    exact near_next (centers_step a E i) hx hxy
  · intro i
    apply bipOn_shell (endpoints_subset_centers a E hempty i) (centers_step a E i)
    exact balls (card_centers a E hcard (i + 1)) (Nat.le_max_right _ _) (hshort i)

end E74
