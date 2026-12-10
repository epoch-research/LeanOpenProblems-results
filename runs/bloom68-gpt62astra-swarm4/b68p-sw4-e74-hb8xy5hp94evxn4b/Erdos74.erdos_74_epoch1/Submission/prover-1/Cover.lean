import FormalConjecturesUtil

/-! # Covering a shell by graph balls -/

open SimpleGraph

namespace Erdos74

variable {V : Type*}

/-- If a vertex is at finite bounded extended graph distance, there is a walk of
that bounded length. -/
theorem short_walk_of_edist_le {H : SimpleGraph V} {x y : V} {r : ℕ}
    (h : H.edist x y ≤ (r : ℕ∞)) : ∃ w : H.Walk x y, w.length ≤ r := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top (lt_of_le_of_lt h (ENat.natCast_lt_top r)).ne
  exact ⟨w, by exact_mod_cast hw.trans_le h⟩

/-- Large odd girth gives a two-coloring on each ball of about half that radius. -/
theorem ball_bip_of_short (H : SimpleGraph V) (R : ℕ)
    (hs : ∀ x (w : H.Walk x x), w.length ≤ 2*R+1 → Even w.length) (c : V) :
    (H.induce {x | H.edist c x ≤ (R : ℕ∞)}).IsBipartite := by
  classical
  let B : Set V := {x | H.edist c x ≤ (R : ℕ∞)}
  have paths (x : B) : ∃ w : H.Walk c x, w.length ≤ R := short_walk_of_edist_le x.property
  choose p hp using paths
  let col (x : B) : Fin 2 := ⟨(p x).length % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk col ?_⟩
  intro x y h heq
  have hpmod : (p x).length % 2 = (p y).length % 2 := congrArg Fin.val heq
  have hxy : H.Adj x.val y.val := h
  let w := ((p x).concat hxy).append (p y).reverse
  have len : w.length = (p x).length + 1 + (p y).length :=
    (Walk.length_append _ _).trans (congrArg₂ Nat.add (Walk.length_concat (p x) hxy)
      (Walk.length_reverse (p y)))
  have hlx := hp x
  have hly := hp y
  have he := Nat.even_iff.mp (hs c w (by omega))
  omega

private lemma edist_add_bound {H : SimpleGraph V} {x y z : V} {r s : ℕ}
    (h : H.edist x y ≤ (r : ℕ∞)) (k : H.edist y z ≤ (s : ℕ∞)) :
    H.edist x z ≤ ((r+s : ℕ) : ℕ∞) := by
  simpa using H.edist_triangle.trans (add_le_add h k)

/-- A set covered by `C.card` small balls can be two-colored if all balls
large enough to span an interconnected cluster of centers can be two-colored. -/
theorem cover_twoColor_balls (H : SimpleGraph V) (C : Finset V) (A : Set V) (r R : ℕ)
    (hc : ∀ x ∈ A, ∃ c ∈ C, H.edist c x ≤ (r : ℕ∞))
    (hR : (2*r+1)*C.card + r ≤ R)
    (hb : ∀ c, (H.induce {x | H.edist c x ≤ (R : ℕ∞)}).IsBipartite) :
    ∃ col : V → Fin 2, ∀ x ∈ A, ∀ y ∈ A, H.Adj x y → col x ≠ col y := by
  classical
  -- Cluster centers at distance at most two radii plus one.
  let s := 2*r+1
  let Q : SimpleGraph C := {
    Adj a b := a ≠ b ∧ H.edist a.val b.val ≤ (s : ℕ∞)
    symm := ⟨fun a b h ↦ ⟨h.1.symm, by simpa [edist_comm (u := b.val)] using h.2⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have chain {a b : C} (w : Q.Walk a b) : H.edist a.val b.val ≤ ((s*w.length : ℕ) : ℕ∞) := by
    induction w with
    | nil => simp
    | @cons a b c hab w ih =>
      have h₁ : H.edist a.val b.val ≤ (s : ℕ∞) := hab.2
      convert edist_add_bound h₁ ih using 1
      simp [Nat.mul_add, Nat.add_comm]
  have pick (x : A) : ∃ a : C, H.edist a.val x.val ≤ (r : ℕ∞) := by
    obtain ⟨c, hcm, hcx⟩ := hc x x.property
    exact ⟨⟨_, hcm⟩, hcx⟩
  choose center hcenter using pick
  let comp (x : A) := Q.connectedComponentMk (center x)
  let root (cc : Q.ConnectedComponent) : C := cc.nonempty_supp.choose
  have near (x : A) : H.edist (root (comp x)).val x.val ≤ (R : ℕ∞) := by
    have hroot : Q.connectedComponentMk (root (comp x)) = comp x :=
      (comp x).nonempty_supp.choose_spec
    have hr : Q.Reachable (root (comp x)) (center x) := ConnectedComponent.exact hroot
    obtain ⟨p, hpath⟩ := hr.exists_isPath
    have hcount : p.length ≤ C.card := by simpa using hpath.length_lt.le
    have hs : s*p.length + r ≤ R := (Nat.add_le_add_right (Nat.mul_le_mul_left s hcount) r).trans hR
    exact (edist_add_bound (chain p) (hcenter x)).trans (by exact_mod_cast hs)
  have same {x y : A} (hxy : H.Adj x.val y.val) : comp x = comp y := by
    by_cases eq : center x = center y
    · exact congrArg Q.connectedComponentMk eq
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    refine ⟨eq, ?_⟩
    have hxy' : H.edist x.val y.val ≤ ((1 : ℕ) : ℕ∞) := (edist_eq_one_iff_adj.mpr hxy).le
    have hy : H.edist y.val (center y).val ≤ (r : ℕ∞) := by
      rw [edist_comm]; exact hcenter y
    have h := edist_add_bound (edist_add_bound (hcenter x) hxy') hy
    simpa only [show r + 1 + r = s by dsimp [s]; omega] using h
  -- Use the root's ball coloring on all vertices whose center belongs to its component.
  let col (c x : V) : Fin 2 := if h : H.edist c x ≤ (R : ℕ∞) then (hb c).some ⟨x, h⟩ else 0
  have valid (c x y : V) (hx : H.edist c x ≤ (R : ℕ∞)) (hy : H.edist c y ≤ (R : ℕ∞))
      (h : H.Adj x y) : col c x ≠ col c y := by
    simp only [col, dif_pos hx, dif_pos hy]
    exact (hb c).some.valid (show (H.induce _).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h)
  let onA (x : A) := col (root (comp x)) x
  have vA (x y : A) (h : H.Adj x.val y.val) : onA x ≠ onA y := by
    have he := same h
    dsimp only [onA]
    rw [← he]
    exact valid _ _ _ (near x) (he ▸ near y) h
  refine ⟨fun x ↦ if hx : x ∈ A then onA ⟨x, hx⟩ else 0, ?_⟩
  intro x hx y hy h
  simpa only [dif_pos hx, dif_pos hy] using vA ⟨x,hx⟩ ⟨y,hy⟩ h

end Erdos74
