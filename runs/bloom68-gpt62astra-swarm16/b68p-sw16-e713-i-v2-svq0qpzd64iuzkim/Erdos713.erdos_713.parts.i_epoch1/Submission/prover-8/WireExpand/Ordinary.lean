import Submission.WireExpand.Base

/-! # Ordinary host stars and finite-indexed routes

`none` is the center; `some none` is the distinguished leaf, and `some (some j)`
are the three remaining leaves. All five positions are in the *same* host, and
adjacency is that of the host simple graph.
-/

namespace Erdos713.WireExpand

abbrev Tracks := Option (Fin 3)
abbrev Pos := Option Tracks

variable {P V : Type*}

/-- A true ordered four-leaf star, with no identification of any of its five labels. -/
structure Star (G : SimpleGraph P) where
  lab : Pos ↪ P
  flag : ∀ i : Tracks, G.Adj (lab none) (lab (some i))

/-- The step test on *unbundled* layers used by graph assembly: spokes at both
ends and the four corresponding leaf-to-leaf host edges. No center edge is required. -/
def StarStep (G : SimpleGraph P) (s t : Pos → P) : Prop :=
  (∀ i : Tracks, G.Adj (s none) (s (some i))) ∧
  (∀ i : Tracks, G.Adj (t none) (t (some i))) ∧
  ∀ i : Tracks, G.Adj (s (some i)) (t (some i))

theorem StarStep.symm {G : SimpleGraph P} {s t : Pos → P} (h : StarStep G s t) :
    StarStep G t s := ⟨h.2.1, h.1, fun i => (h.2.2 i).symm⟩

instance (G : SimpleGraph P) : Std.Symm (StarStep G) := ⟨fun _ _ h => h.symm⟩

namespace Star

variable {G : SimpleGraph P} {x y : Star G} {B : Finset P}

@[ext] theorem ext (h : ∀ p, x.lab p = y.lab p) : x = y := by
  cases x; cases y
  congr 1
  exact Function.Embedding.ext h

/-- Bundled stars are exactly the clean (injective, flagged) ordinary assignments. -/
def cleanEquiv (G : SimpleGraph P) : Star G ≃
    {s : Pos → P // Function.Injective s ∧ ∀ i : Tracks, G.Adj (s none) (s (some i))} where
  toFun x := ⟨x.lab, x.lab.injective, x.flag⟩
  invFun s := ⟨⟨s.1, s.2.1⟩, s.2.2⟩
  left_inv _ := ext fun _ => rfl
  right_inv _ := Subtype.ext rfl

/-- The actual five ordinary host labels, not tagged point/line copies. -/
def labels (x : Star G) : Finset P := Finset.univ.map x.lab

theorem labels_eq_image [DecidableEq P] (x : Star G) : x.labels = Finset.univ.image x.lab :=
  Finset.map_eq_image ..

@[simp] theorem card_labels (x : Star G) : x.labels.card = 5 := by
  simp [labels, Pos, Tracks, Fintype.card_option]

theorem mem_labels {p : P} : p ∈ x.labels ↔ ∃ k : Pos, x.lab k = p := by
  simp [labels]

@[simp] theorem lab_mem_labels (x : Star G) (p : Pos) : x.lab p ∈ x.labels :=
  mem_labels.mpr ⟨p, rfl⟩

theorem clean_iff : Disjoint x.labels B ↔ ∀ p : Pos, x.lab p ∉ B := by
  refine ⟨fun h p => Finset.disjoint_left.mp h (x.lab_mem_labels p), ?_⟩
  intro h
  apply Finset.disjoint_left.mpr
  intro q hq
  obtain ⟨p, rfl⟩ := mem_labels.mp hq
  exact h p

theorem disjoint_labels_iff : Disjoint x.labels y.labels ↔ ∀ p q : Pos, x.lab p ≠ y.lab q := by
  rw [clean_iff]
  constructor
  · rintro h p q eq
    exact h p (eq ▸ y.lab_mem_labels q)
  · intro h p hp
    obtain ⟨q, e⟩ := mem_labels.mp hp
    exact h p q e.symm

/-- Consecutive stars match leaves in the given order, including the distinguished leaf. -/
def cross (x y : Star G) : Prop := ∀ i : Tracks, G.Adj (x.lab (some i)) (y.lab (some i))

theorem cross_symm (h : x.cross y) : y.cross x := fun i => (h i).symm

instance : Std.Symm (cross (G := G)) := ⟨fun _ _ h => cross_symm h⟩

theorem cross_comm : x.cross y ↔ y.cross x := ⟨cross_symm, cross_symm⟩

theorem cross_iff_step : x.cross y ↔ StarStep G x.lab y.lab :=
  ⟨fun h => ⟨x.flag, y.flag, h⟩, fun h => h.2.2⟩

end Star

/-- An ordinary route keeps true stars as states, and tests only their strict interiors
against `S`. Its disjointness includes *both* endpoint stars. -/
abbrev OrdRoute (G : SimpleGraph P) (a z : Star G) (n : ℕ) (S : Finset P) :=
  Route Star.labels Star.cross a z n S

namespace Route

variable {lab : V → Finset P} {adj : V → V → Prop} {a z : V} {n : ℕ} {S B : Finset P}

/-- A smaller forbidden set can be used without changing any vertex of a route. -/
def weaken (r : Route lab adj a z n S) (h : B ⊆ S) : Route lab adj a z n B :=
  { r with safe := fun x hx => (r.safe x hx).mono_right h }

/-- Reverse the actual list, retaining exactly the same blocker guarantee and length. -/
def reverse (r : Route lab adj a z n S) (hs : ∀ {x y}, adj x y → adj y x) :
    Route lab adj z a n S where
  inside := r.inside.reverse
  length_eq := by simpa only [List.length_reverse] using r.length_eq
  chain := by
    have h := List.isChain_reverse.mpr (r.chain.imp (S := fun x y => adj y x) (fun _ _ hxy => hs hxy))
    simpa using h
  apart := by
    have h := List.pairwise_reverse.mpr (r.apart.imp (S := fun x y => Disjoint (lab y) (lab x))
      (fun hxy => hxy.symm))
    simpa using h
  safe := fun x hx => r.safe x (List.mem_reverse.mp hx)

@[simp] theorem reverse_inside (r : Route lab adj a z n S)
    (hs : ∀ {x y}, adj x y → adj y x) :
    (r.reverse hs).inside = r.inside.reverse := rfl

@[simp] theorem reverse_reverse (r : Route lab adj a z n S)
    (hs : ∀ {x y}, adj x y → adj y x) :
    (r.reverse hs).reverse hs = r := by cases r; simp [reverse]

/-- The uncompressed word, in the direction from `a` to `z`. -/
def states (r : Route lab adj a z n S) : List V := a :: r.inside ++ [z]

@[simp] theorem length_states (r : Route lab adj a z n S) : r.states.length = n + 1 := by
  simp [states, ← r.length_eq]

private theorem index_lt_length (r : Route lab adj a z n S) (i : Fin (n + 1)) :
    i.val < r.states.length := by rw [length_states]; exact i.isLt

/-- Every layer of the ordered route, including both endpoint layers. -/
def state (r : Route lab adj a z n S) (i : Fin (n + 1)) : V :=
  r.states[i.val]'(r.index_lt_length i)

@[simp] theorem state_zero (r : Route lab adj a z n S) : r.state 0 = a := rfl

@[simp] theorem state_last (r : Route lab adj a z n S) : r.state (Fin.last n) = z := by
  change ((a :: r.inside) ++ [z])[n]'_ = z
  exact List.getElem_concat_length r.length_eq.symm _

theorem step (r : Route lab adj a z n S) (i : Fin n) :
    adj (r.state i.castSucc) (r.state i.succ) :=
  r.chain.getElem i.val (r.index_lt_length i.succ)

/-- Pairwise apartness on the word gives apartness at *unequal indices*, not just
an implication conditioned on the states there being different. -/
theorem state_disjoint (r : Route lab adj a z n S) {i j : Fin (n + 1)} (h : i ≠ j) :
    Disjoint (lab (r.state i)) (lab (r.state j)) := by
  have forward {k l : Fin (n + 1)} (hlt : k < l) :
      Disjoint (lab (r.state k)) (lab (r.state l)) :=
    List.pairwise_iff_getElem.mp r.apart k.val l.val (r.index_lt_length k) (r.index_lt_length l) hlt
  exact (lt_or_gt_of_ne h).elim forward (fun h' => (forward h').symm)

theorem state_mem_inside (r : Route lab adj a z n S) (i : Fin (n + 1)) (hi : 0 < i.val)
    (hj : i.val < n) : r.state i ∈ r.inside := by
  rcases i with ⟨_ | k, hk⟩
  · exact (Nat.not_lt_zero _ hi).elim
  · change k + 1 < n at hj
    have hk' : k < r.inside.length := by have := r.length_eq; omega
    change (r.inside ++ [z])[k]'_ ∈ r.inside
    rw [List.getElem_append_left hk']
    exact List.getElem_mem hk'

theorem state_safe (r : Route lab adj a z n S) (i : Fin (n + 1)) (hi : 0 < i.val)
    (hj : i.val < n) : Disjoint (lab (r.state i)) S :=
  r.safe _ (r.state_mem_inside i hi hj)

end Route

namespace OrdRoute

variable {G : SimpleGraph P} {a z : Star G} {n : ℕ} {S : Finset P}

/-- All five positions of *every* layer of this one route embed simultaneously. -/
def embedding (r : OrdRoute G a z n S) : (Fin (n + 1) × Pos) ↪ P where
  toFun u := (r.state u.1).lab u.2
  inj' := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    by_cases hij : i = j
    · subst j
      exact Prod.ext rfl ((r.state i).lab.injective h)
    · exact (Star.disjoint_labels_iff.mp (r.state_disjoint hij) p q h).elim

@[simp] theorem embedding_apply (r : OrdRoute G a z n S) (i : Fin (n + 1)) (p : Pos) :
    r.embedding (i, p) = (r.state i).lab p := rfl

theorem starStep (r : OrdRoute G a z n S) (i : Fin n) :
    StarStep G (r.state i.castSucc).lab (r.state i.succ).lab :=
  Star.cross_iff_step.mp (r.step i)

theorem interior_avoid (r : OrdRoute G a z n S) (i : Fin (n + 1))
    (h₀ : 0 < i.val) (hn : i.val < n) (p : Pos) : (r.state i).lab p ∉ S :=
  Star.clean_iff.mp (r.state_safe i h₀ hn) p

/-- Crossing ordinary stars is symmetric, so no extra symmetry input is needed. -/
def symm (r : OrdRoute G a z n S) : OrdRoute G z a n S := r.reverse Star.cross_symm

end OrdRoute

end Erdos713.WireExpand
