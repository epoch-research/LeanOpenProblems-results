import Submission.CombSpec

/-!
# A clique-free graph from a homogeneous ternary star

A splitting level specifies a base and a set of roles that it marks. A forward edge
from a vertex of the base role to a vertex of a marked role must split at that level.
-/

namespace Erdos595Proof

universe u

variable {I : Type u}

/-- Keep the tie-breaking well-order separate from the inclusion order on sets. -/
private structure Marks (I : Type u) where
  carrier : Set I

private noncomputable instance : LinearOrder (Marks I) :=
  (exists_wellFoundedLT (Marks I)).choose

private instance : WellFoundedLT (Marks I) :=
  (exists_wellFoundedLT (Marks I)).choose_spec

variable [LinearOrder I]

private structure Legal (T : I → I → I → Prop) (a : I) (S : Set I) : Prop where
  above : ∀ {b}, b ∈ S → a < b
  triangle : ∀ {b d}, b ∈ S → d ∈ S → b < d → T a b d
  noTriangle : ∀ {b d e}, b ∈ S → d ∈ S → e ∈ S → b < d → d < e → ¬ T b d e

private abbrev Level (T : I → I → I → Prop) :=
  {p : I ×ₗ Marks I // Legal T (ofLex p).1 (ofLex p).2.carrier}

variable {T : I → I → I → Prop}

private abbrev base (s : Level T) : I := (ofLex s.val).1
private abbrev marks (s : Level T) : Set I := (ofLex s.val).2.carrier

private theorem level_lt {s t : Level T} (h : base s < base t) : s < t :=
  show s.val < t.val from Prod.Lex.lt_iff.mpr (Or.inl h)

private abbrev Table (I : Type u) := I → I → ℕ

variable (C : Comb (Level T) (Table I))

private def Forward (v w : I × C.X) : Prop :=
  ∃ s : Level T, base s = v.1 ∧ w.1 ∈ marks s ∧ C.split s v.2 w.2

private theorem forward_lt {v w : I × C.X} (h : Forward C v w) : v.1 < w.1 := by
  obtain ⟨s, hs, hw, _⟩ := h
  exact hs ▸ s.property.above hw

private def graph : SimpleGraph (I × C.X) where
  Adj v w := Forward C v w ∨ Forward C w v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => (lt_irrefl v.1) (forward_lt C (h.elim id id))⟩

private theorem forward_of_adj {v w : I × C.X} (h : (graph C).Adj v w) (hle : v.1 ≤ w.1) :
    Forward C v w :=
  Or.resolve_right h fun h' => (forward_lt C h').not_ge hle

/-- A forward edge must use the unique level at which its leaves split. -/
private theorem marked_at_split {v w : I × C.X} (h : Forward C v w) {s : Level T}
    (hsp : C.split s v.2 w.2) : w.1 ∈ marks s := by
  obtain ⟨t, _, ht, hsplit⟩ := h
  exact C.uniq hsplit hsp ▸ ht

private theorem cliqueFree : (graph C).CliqueFree 4 := by
  rw [SimpleGraph.cliqueFree_iff, isEmpty_iff]
  intro F
  let role (i : Fin 4) := (F i).1
  let π := Tuple.sort role
  let v (i : Fin 4) := F (π i)
  have edge (i j : Fin 4) (hij : i < j) : Forward C (v i) (v j) := by
    apply forward_of_adj C
    · exact F.toHom.map_adj (show π i ≠ π j from π.injective.ne hij.ne)
    · exact Tuple.monotone_sort role hij.le
  -- The consecutive edges force the splitting levels on every longer edge.
  obtain ⟨s, _, hb, h₀₁⟩ := edge 0 1 (by decide)
  obtain ⟨t, ht, hd, h₁₂⟩ := edge 1 2 (by decide)
  obtain ⟨w, hw, he, h₂₃⟩ := edge 2 3 (by decide)
  have hst : s < t := level_lt (by rw [ht]; exact s.property.above hb)
  have htw : t < w := level_lt (by rw [hw]; exact t.property.above hd)
  have h₁₃ := C.trans htw h₁₂ h₂₃
  have hds := marked_at_split C (edge 0 2 (by decide)) (C.trans hst h₀₁ h₁₂)
  have hes := marked_at_split C (edge 0 3 (by decide)) (C.trans hst h₀₁ h₁₃)
  have het := marked_at_split C (edge 1 3 (by decide)) h₁₃
  have hbd : (v 1).1 < (v 2).1 := ht ▸ t.property.above hd
  have hde : (v 2).1 < (v 3).1 := hw ▸ w.property.above he
  exact s.property.noTriangle hb hds hes hbd hde (ht ▸ t.property.triangle hd het hde)

/-- A natural-number coloring repeats on an increasing pair in any uncountable set. -/
private theorem repeated_color {S : Set I} (hS : ¬ S.Countable) (g : I → ℕ) :
    ∃ b ∈ S, ∃ e ∈ S, b < e ∧ g b = g e := by
  by_contra h
  apply hS
  refine Set.countable_iff_exists_injOn.mpr ⟨g, ?_⟩
  intro b hb e he hbe
  rcases lt_trichotomy b e with hlt | heq | hgt
  · exact (h ⟨b, hb, e, he, hlt, hbe⟩).elim
  · exact heq
  · exact (h ⟨e, he, b, hb, hgt, hbe.symm⟩).elim

private theorem monochromatic (hT : StarProperty T) (c : (I × C.X) → (I × C.X) → ℕ) :
    ∃ x y z, (graph C).Adj x y ∧ (graph C).Adj x z ∧ (graph C).Adj y z ∧
      c x y = c x z ∧ c x y = c y z := by
  let f (r u : C.X) (a b : I) := c (a, r) (b, u)
  obtain ⟨x, z, hz, hx⟩ := C.realize f
  let q (s : Level T) (b : I) := c (base s, x s) (b, z)
  -- List all colors available for a marked pair, without selecting a level yet.
  let d (a b : I) : Set ℕ := {k | ∃ s : Level T, base s = a ∧ b ∈ marks s ∧ q s b = k}
  obtain ⟨a, S, P, hS, hc, hp, hn⟩ := hT d
  let s : Level T := ⟨toLex (a, ⟨S⟩),
    ⟨fun {_} hb => (hc _ hb).1,
     fun {_ _} hb he hbe => (hp _ hb _ he hbe).1,
     fun {_ _ _} hb hd he hbd hde => hn _ hb _ hd _ he hbd hde⟩⟩
  obtain ⟨b, hb, e, he, hbe, hsame⟩ := repeated_color hS (q s)
  have hk : q s b ∈ P := by
    rw [← (hc b hb).2]
    exact ⟨s, rfl, hb, rfl⟩
  have havail : q s b ∈ d b e := (hp b hb e he hbe).2.symm ▸ hk
  obtain ⟨t, ht, hte, hcolor⟩ := havail
  have hst : s < t := level_lt (by rw [ht]; exact (hc b hb).1)
  obtain ⟨hsplit, htable⟩ := hx hst
  have hxy : c (a, x s) (b, x t) = q s b := congrFun (congrFun htable a) b
  have hyz : c (b, x t) (e, z) = q s b := by simpa only [q, ht] using hcolor
  exact ⟨(a, x s), (b, x t), (e, z), Or.inl ⟨s, rfl, hb, hsplit⟩,
    Or.inl ⟨s, rfl, he, hz s⟩, Or.inl ⟨t, ht, hte, hz t⟩, hxy.trans hsame, hxy.trans hyz.symm⟩

/-- From combs and a ternary star, construct an infinite four-clique-free graph in which
any coloring of ordered pairs by natural numbers has a forward monochromatic triangle. -/
theorem graph_of_star (HC : HasCombs.{u}) {I : Type u} [LinearOrder I] [WellFoundedLT I]
    (T : I → I → I → Prop) (hT : StarProperty T) :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
        c x y = c x z ∧ c x y = c y z := by
  obtain ⟨C⟩ := HC (Level T) (Table I)
  obtain ⟨_, S, _, hS, _⟩ := hT (fun _ _ => ∅)
  have : Infinite I := not_finite_iff_infinite.mp (fun _ => hS S.to_countable)
  obtain ⟨_, z, _⟩ := C.realize (fun _ _ _ _ => 0)
  have : Nonempty C.X := ⟨z⟩
  exact ⟨I × C.X, inferInstance, graph C, cliqueFree C, monochromatic C hT⟩

end Erdos595Proof
