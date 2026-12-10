import Submission.ShortWalks

/-!
# Four colors from the short-walk transversals

Use the endpoints of the exceptional edges as centers. Successively larger
neighborhoods of these centers have bipartite shells: inside the corresponding
edge-deleted graph each shell is near a bounded number of centers, and there
are no short odd closed walks. Two alternating palettes suffice for the shells.
-/

open SimpleGraph
namespace Erdos74Bounds
variable {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}

/-- Bounded walk distance. -/
def Near (H : SimpleGraph V) (x y : V) (b : ℕ) := ∃ p : H.Walk x y, p.length ≤ b

lemma Near.self (x : V) (b : ℕ) : Near H x x b := ⟨Walk.nil, Nat.zero_le b⟩
lemma Near.symm {x y : V} {b : ℕ} (h : Near H x y b) : Near H y x b := by
  obtain ⟨p,hp⟩ := h; exact ⟨p.reverse, by simpa using hp⟩
lemma Near.mono {x y : V} {a b : ℕ} (h : Near H x y a) (hab : a ≤ b) : Near H x y b := by
  obtain ⟨p,hp⟩ := h; exact ⟨p,hp.trans hab⟩
lemma Near.trans {x y z : V} {a b : ℕ} (h : Near H x y a) (h' : Near H y z b) :
    Near H x z (a+b) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := h'; exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩
lemma Near.edge {x y : V} (h : H.Adj x y) : Near H x y 1 := ⟨h.toWalk,by simp⟩

/-- Each vertex maps within `b` steps of one of a finite set of centers. If short closed
walks of the ambient graph have even length then the domain is 2-colorable. -/
theorem bipartite_of_near (φ : G →g H) (C : Finset V) (b R : ℕ)
    (hcover : ∀ x, ∃ c ∈ C, Near H c (φ x) b) (heven : ShortEven H R)
    (hR : 2*(C.card*(2*b+1)+b)+1 ≤ R) : G.Colorable 2 := by
  classical
  have cover (x : W) : ∃ c : C, Near H c (φ x) b := by
    obtain ⟨c,hc,h⟩ := hcover x; exact ⟨⟨c,hc⟩,h⟩
  choose c hnear using cover
  let d := 2*b+1
  let K : SimpleGraph C := {
    Adj a z := a ≠ z ∧ Near H a z d
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have liftWalk {a z : C} (p : K.Walk a z) : Near H a z (p.length*d) := by
    induction p with
    | nil => exact Near.self _ _
    | cons ha p ih =>
      have h := ha.2.trans ih
      exact h.mono (by rw [Walk.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm])
  let root (x : W) : C := (K.connectedComponentMk (c x)).out
  have paths (x : W) : Near H (root x) (φ x) (C.card*d+b) := by
    have reach : K.Reachable (root x) (c x) := ConnectedComponent.exact (K.connectedComponentMk (c x)).out_eq
    obtain ⟨p,hp⟩ := reach.exists_isPath
    have hn : p.length ≤ C.card := by simpa using hp.length_lt.le
    exact ((liftWalk p).mono (Nat.mul_le_mul_right d hn)).trans (hnear x)
  choose p hp using paths
  refine ⟨Coloring.mk (fun x => (⟨(p x).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro x y hxy he
  have heq : root x = root y := by
    apply congrArg Quot.out
    by_cases hc : c x = c y
    · rw [hc]
    · apply ConnectedComponent.connectedComponentMk_eq_of_adj
      refine ⟨hc, ?_⟩
      exact (((hnear x).trans (.edge (φ.map_adj hxy))).trans (hnear y).symm).mono (by dsimp [d]; omega)
  let q := (p y).copy (congrArg Subtype.val heq.symm) rfl
  let loop := ((p x).concat (φ.map_adj hxy)).append q.reverse
  have hl : loop.length = (p x).length + 1 + (p y).length := by simp [loop, q]
  have ev := heven _ loop (by rw [hl]; exact le_trans (by dsimp [d] at hp; linarith [hp x,hp y]) hR)
  have hm := congrArg Fin.val he
  change (p x).length % 2 = (p y).length % 2 at hm
  rw [hl, Nat.even_iff] at ev
  omega

end Erdos74Bounds

/- Coloring alternating nested shells, including the complement of their union. -/

open SimpleGraph
namespace Erdos74Bounds
variable {V : Type*} {G : SimpleGraph V}

/-- If adjacent vertices get levels at most one apart, and each level is bipartite,
four colors suffice. -/
lemma colorable_of_levels (l : V → ℕ) (ha : ∀ x y, G.Adj x y → l x ≤ l y + 1)
    (hc : ∀ i, (G.induce {x | l x = i}).Colorable 2) : G.Colorable 4 := by
  classical
  let col (x : V) := (hc (l x)).some ⟨x,rfl⟩
  let c (x : V) : Fin 2 × Fin 2 := (⟨l x % 2, Nat.mod_lt _ (by decide)⟩,col x)
  have C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk c <| by
    intro x y hxy h
    have h' := congrArg (fun z : Fin 2 × Fin 2 => z.1.val) h
    change l x % 2 = l y % 2 at h'
    have h1 := ha _ _ hxy; have h2 := ha _ _ hxy.symm
    have h3 : l x = l y := by omega
    have hh := congrArg Prod.snd h
    change col x = col y at hh
    have col' {i} (x : V) (hx : l x = i) : col x = (hc i).some ⟨x,hx⟩ := by subst i; rfl
    rw [col' x h3, col' y rfl] at hh
    exact (hc (l y)).some.valid (show (G.induce {a | l a = l y}).Adj ⟨x,h3⟩ ⟨y,rfl⟩ from hxy) hh
  simpa using C.colorable

/-- `W i` are nested, with a one-step buffer; the base, shells and outside are bipartite. -/
theorem fourColors_of_shells (W : ℕ → Set V)
    (ha : ∀ i x y, x ∈ W i → G.Adj x y → y ∈ W (i+1))
    (hb : (G.induce (W 0)).Colorable 2)
    (hs : ∀ i, (G.induce (W (i+1) \ W i)).Colorable 2)
    (ho : (G.induce {x | ¬∃ i, x ∈ W i}).Colorable 2) : G.Colorable 4 := by
  classical
  let l (x : V) := if hx : ∃ i, x ∈ W i then Nat.find hx + 1 else 0
  apply colorable_of_levels l
  · intro x y hxy
    by_cases hx : ∃ i, x ∈ W i
    · have hy : ∃ i, y ∈ W i := ⟨_, ha _ _ _ (Nat.find_spec hx) hxy⟩
      have hle := Nat.find_min' hx (ha _ _ _ (Nat.find_spec hy) hxy.symm)
      simp only [l, dif_pos hx, dif_pos hy]; omega
    · simp [l, hx]
  · intro i
    cases i with
    | zero =>
      apply ho.of_hom (G.induceHomOfLE (show {x | l x = 0} ⊆ {x | ¬∃ i, x ∈ W i} from ?_)).toHom
      rintro x hx hex
      change l x = 0 at hx
      simp [l,hex] at hx
    | succ i =>
      have hentry (x : V) (hx : l x = i+1) : x ∈ W i ∧ ∀ j < i, x ∉ W j := by
        by_cases hex : ∃ j, x ∈ W j
        · have he : Nat.find hex = i := by simpa [l, hex] using hx
          subst i
          exact ⟨Nat.find_spec hex, fun _ hj => Nat.find_min hex hj⟩
        · simp [l,hex] at hx
      cases i with
      | zero => exact hb.of_hom (G.induceHomOfLE (fun x hx => (hentry x hx).1)).toHom
      | succ i => exact (hs i).of_hom (G.induceHomOfLE (show {x | l x = i+1+1} ⊆ W (i+1) \ W i from fun x hx =>
          ⟨(hentry x hx).1,(hentry x hx).2 i (by omega)⟩)).toHom

end Erdos74Bounds

/- The neighborhoods used for the witness `slow`. -/

open SimpleGraph
namespace Erdos74Bounds
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Truncate a bounded walk to a center at the first deleted edge; every endpoint
of a deleted edge is a center. -/
private lemma truncate {S : Finset V} {F : Set (Sym2 V)}
    (hF : ∀ x y : V, s(x,y) ∈ F → x ∈ S) {x c : V} (p : G.Walk x c) (hc : c ∈ S) :
    ∃ z ∈ S, Near (G.deleteEdges F) x z p.length := by
  induction p with
  | nil => exact ⟨_, hc, Near.self _ _⟩
  | @cons x y c h p ih =>
    by_cases hxy : s(x,y) ∈ F
    · exact ⟨x,hF x y hxy,Near.self _ _⟩
    · obtain ⟨z,hz,q,hq⟩ := ih hc
      exact ⟨z,hz,.cons (deleteEdges_adj.mpr ⟨h,hxy⟩) q,by simpa using Nat.add_le_add_right hq 1⟩

/-- The particular divergent positive `slow` actually forces every admissible graph
to be 4-colorable. -/
theorem colorable_of_slow (hg : LocalDeletion G slow) :
    G.Colorable 4 := by
  classical
  choose F hcard hshort using fun i : ℕ => shortEven_exists hg (i+1) (by omega)
  let ep (i : ℕ) := (F i).biUnion Sym2.toFinset
  have hEp (i : ℕ) : (ep i).card ≤ (i+1)*2 := calc
    (ep i).card ≤ ∑ e ∈ F i, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ (F i).card * 2 := by
      simpa using Finset.sum_le_card_nsmul (F i) (fun e => e.toFinset.card) 2
        (fun e _ => by simp [Sym2.card_toFinset]; split <;> decide)
    _ ≤ (i+1)*2 := Nat.mul_le_mul_right _ (hcard i)
  let C (i : ℕ) := (Finset.range (i+1)).biUnion ep
  have hC (i : ℕ) : (C i).card ≤ 2*(i+1)^2 := calc
    (C i).card ≤ ∑ j ∈ Finset.range (i+1), (ep j).card := Finset.card_biUnion_le
    _ ≤ (i+1)*((i+1)*2) := by
      simpa using Finset.sum_le_card_nsmul (Finset.range (i+1)) (fun j => (ep j).card) ((i+1)*2)
        (fun j hj => (hEp j).trans (by have := Finset.mem_range.mp hj; omega))
    _ = 2*(i+1)^2 := by ring
  have hCmono (i : ℕ) : C i ⊆ C (i+1) :=
    Finset.biUnion_subset_biUnion_of_subset_left ep (Finset.range_mono (by omega))
  have hEnd (i : ℕ) (x y : V) (h : s(x,y) ∈ F i) : x ∈ C i :=
    Finset.mem_biUnion.mpr ⟨i, by simp, Finset.mem_biUnion.mpr
      ⟨_,h,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩⟩
  let W (i : ℕ) : Set V := {x | ∃ c ∈ C i, Near G x c i}
  have hCW (i : ℕ) {x : V} (hx : x ∈ C i) : x ∈ W i := ⟨x,hx,Near.self _ _⟩
  apply fourColors_of_shells W
  · rintro i x y ⟨c,hc,h⟩ hxy
    exact ⟨c,hCmono i hc, ((Near.edge hxy.symm).trans h).mono (by omega)⟩
  · have hsub : W 0 ⊆ (C 0 : Set V) := by
      rintro x ⟨c,hc,p,hp⟩
      exact Walk.eq_of_length_eq_zero (Nat.le_zero.mp hp) ▸ hc
    have hb := (G.induce (C 0 : Set V)).colorable_of_fintype
    have hle : Fintype.card (C 0) ≤ 2 := by simpa using hC 0
    exact (hb.mono hle).of_hom (G.induceHomOfLE hsub).toHom
  · intro i
    let H := G.deleteEdges (F i : Set (Sym2 V))
    let shell := W (i+1) \ W i
    let φ : G.induce shell →g H := {
      toFun := Subtype.val
      map_rel' := fun {x y} h => deleteEdges_adj.mpr ⟨h,fun hF => x.property.2 (hCW i (hEnd i x y hF))⟩ }
    apply bipartite_of_near φ (C (i+1)) (i+1) (r (i+1)) _ (hshort i)
    · exact calc
        _ ≤ 2*((2*(i+1+1)^2)*(2*(i+1)+1)+(i+1))+1 := by gcongr; exact hC (i+1)
        _ ≤ r (i+1) := by unfold r; ring_nf; omega
    · intro x
      obtain ⟨c,hc,p,hp⟩ := x.property.1
      obtain ⟨z,hz,hn⟩ := truncate (S := C (i+1)) (F := (F i : Set (Sym2 V)))
                            (fun a b h => hCmono i (hEnd i a b h)) p hc
      exact ⟨z,hz,(hn.mono hp).symm⟩
  · apply two_colorable_iff_forall_loop_even.mpr
    intro x p
    let i := p.length
    let φ : G.induce {v | ¬∃ j, v ∈ W j} →g G.deleteEdges (F i : Set (Sym2 V)) := {
      toFun := Subtype.val
      map_rel' := fun {x y} h => deleteEdges_adj.mpr
        ⟨h,fun he => x.property ⟨i,hCW i (hEnd i x y he)⟩⟩ }
    have h := hshort i _ (p.map φ) (by simp [i,r]; ring_nf; omega)
    simpa using h

end Erdos74Bounds
