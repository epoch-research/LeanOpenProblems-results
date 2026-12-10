import Submission.Balls

/-!
We color by layers around the endpoints of the deleted edges at successive scales.
Layer `i` is bipartite: it misses the edges deleted at the preceding scale, yet all
its vertices remain within a bounded walk of one of a small number of centers.
-/

open SimpleGraph Finset

namespace E74

variable {V : Type*}

/-- Glue two-colorings of individual levels using alternating pairs of colors. -/
private theorem colorLevels (G : SimpleGraph V) (rank : V → ℕ)
    (hstep : ∀ {x y}, G.Adj x y → rank y ≤ rank x + 1)
    (hc : ∀ i, (G.induce {x | rank x = i}).Colorable 2) : G.Colorable 4 := by
  classical
  let c (i : ℕ) := (hc i).some
  let tint (i : ℕ) (x : V) : Fin 2 := if h : rank x = i then c i ⟨x, h⟩ else 0
  let code (x : V) : Fin 2 × Fin 2 := (⟨rank x % 2, by omega⟩, tint (rank x) x)
  let C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk code (by
    intro x y hxy heq
    have h₁ : rank x % 2 = rank y % 2 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) heq
    have h₂ : tint (rank x) x = tint (rank y) y := congrArg Prod.snd heq
    have h₃ := hstep hxy
    have h₄ := hstep hxy.symm
    have hr : rank y = rank x := by omega
    rw [hr] at h₂
    have hn := (c (rank x)).valid (show (G.induce {x' | rank x' = rank x}).Adj
        (⟨x, rfl⟩ : {x' | rank x' = rank x}) ⟨y, hr⟩ from hxy)
    exact hn (by simpa only [tint, dif_pos rfl, dif_pos hr] using h₂))
  simpa using C.colorable

/-- Cumulative set of centers up to and including `n`. -/
private noncomputable def hubs (F : ℕ → Finset (Sym2 V)) (n : ℕ) : Finset V := by
  classical
  exact (range (n+1)).biUnion (fun j ↦ (F j).biUnion Sym2.toFinset)

private theorem mem_hubs (F : ℕ → Finset (Sym2 V)) {n : ℕ} {x : V} :
    x ∈ hubs F n ↔ ∃ j ≤ n, ∃ e ∈ F j, x ∈ e := by
  classical
  simp [hubs, Sym2.mem_toFinset]

private theorem hubs_card (F : ℕ → Finset (Sym2 V)) (hF : ∀ j, (F j).card ≤ j) (n : ℕ) :
    (hubs F n).card ≤ (n+1)*(2*n) := by
  classical
  unfold hubs
  refine (card_biUnion_le_card_mul _ _ (2*n) ?_).trans_eq (by simp)
  intro j hj
  have ht : ∀ e ∈ F j, e.toFinset.card ≤ 2 := by
    intro e he
    rw [Sym2.card_toFinset]
    split <;> omega
  have := card_biUnion_le_card_mul (F j) Sym2.toFinset 2 ht
  have hjn := mem_range.mp hj
  have hjc := hF j
  omega

private def nearSet (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V :=
  {x | ∃ c ∈ hubs F i, ∃ p : G.Walk x c, p.length ≤ i}

private theorem hub_near {G : SimpleGraph V} {F : ℕ → Finset (Sym2 V)} {i : ℕ}
    {v : V} (hv : v ∈ hubs F i) : v ∈ nearSet G F i :=
  ⟨v, hv, Walk.nil, Nat.zero_le _⟩

private theorem nearStep {G : SimpleGraph V} {F : ℕ → Finset (Sym2 V)} {i : ℕ}
    {x y : V} (h : G.Adj x y) (hx : x ∈ nearSet G F i) : y ∈ nearSet G F (i + 1) := by
  rcases hx with ⟨c, hc, p, hp⟩
  obtain ⟨j, hj, e, he, hec⟩ := (mem_hubs F).mp hc
  exact ⟨c, (mem_hubs F).mpr ⟨j, by omega, e, he, hec⟩, .cons h.symm p,
    by simpa using hp⟩

/-- When both ends of every deleted edge are centers, we can truncate a walk
at the first deleted edge instead of traversing it. -/
private theorem truncate {G : SimpleGraph V} {D : Finset (Sym2 V)} {C : Finset V}
    (hD : ∀ a b : V, s(a,b) ∈ D → a ∈ C) {x c : V} (p : G.Walk x c) (hc : c ∈ C) :
    ∃ z ∈ C, ∃ q : (G.deleteEdges (D : Set (Sym2 V))).Walk x z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, hc, .nil, le_rfl⟩
  | @cons a b _ hab p ih =>
    by_cases he : s(a,b) ∈ D
    · exact ⟨a, hD a b he, .nil, Nat.zero_le _⟩
    · obtain ⟨z, hz, q, hq⟩ := ih hc
      exact ⟨z, hz, .cons (deleteEdges_adj.mpr ⟨hab, he⟩) q, by simpa using hq⟩

private theorem heven_bound (i : ℕ) {k : ℕ} (hk : k ≤ (i+2)*(2*(i+1))) :
    2 * ((2*(i+1)+1)*k + (i+1)) + 1 ≤ 100*(i+2)^4 := by
  calc
    _ ≤ 2*((2*(i+1)+1)*((i+2)*(2*(i+1)))+(i+1))+1 := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (i^2), Nat.zero_le (i^3), Nat.zero_le (i^4)]

/-- Few deleted edges hitting odd walks on each polynomial length scale force
finite colorability, even for an infinite graph. -/
theorem layerColorable (G : SimpleGraph V) (F : ℕ → Finset (Sym2 V)) (hF : ∀ i, (F i).card ≤ i)
    (heven : ∀ i v (p : (G.deleteEdges (F i : Set (Sym2 V))).Walk v v),
      p.length ≤ 100*(i+2)^4 → Even p.length) : G.Colorable 4 := by
  classical
  -- Rank 0 is the residual region. The first non-residual rank is one plus the
  -- least index of a neighborhood containing the vertex.
  let P (x : V) (i : ℕ) := x ∈ nearSet G F i
  let rank (x : V) := if h : ∃ i, P x i then Nat.find h + 1 else 0
  have rpos {x : V} {n : ℕ} (hx : P x n) : 0 < rank x ∧ rank x ≤ n + 1 := by
    have h : ∃ i, P x i := ⟨_, hx⟩
    simpa only [rank, dif_pos h, Nat.zero_lt_succ, Nat.succ_le_succ_iff, true_and] using
      Nat.find_min' h hx
  have rmem {x : V} {n : ℕ} (h : rank x = n+1) : P x n := by
    by_cases hp : ∃ i, P x i
    · simp only [rank, dif_pos hp, Nat.succ.injEq] at h
      exact h ▸ Nat.find_spec hp
    · simp [rank, hp] at h
  have step {x y : V} (hxy : G.Adj x y) : rank y ≤ rank x + 1 := by
    rcases hx : rank x with _ | n
    · rcases hy : rank y with _ | j
      · omega
      · have := (rpos (nearStep hxy.symm (rmem hy))).1
        omega
    · exact (rpos (nearStep hxy (rmem hx))).2
  apply colorLevels G rank (fun h ↦ step h)
  -- An endpoint at scale j has appeared by rank j+1.
  have atend {a b : V} {j : ℕ} (hab : s(a,b) ∈ F j) :
      0 < rank a ∧ rank a ≤ j+1 :=
    rpos (hub_near <| (mem_hubs F).mpr ⟨j, le_rfl, s(a,b), hab, Sym2.mem_mk_left ..⟩)
  intro n
  rcases n with _ | n
  · -- Walks in the residual graph avoid *each* set of deleted edges.
    rw [two_colorable_iff_forall_loop_even]
    intro v p
    let i := p.length
    let phi : (G.induce {x | rank x = 0}) →g (G.deleteEdges (F i : Set (Sym2 V))) :=
      ⟨Subtype.val, by
        intro a b hab
        exact deleteEdges_adj.mpr ⟨hab, fun hf ↦ (atend hf).1.ne' a.property⟩⟩
    have hp := heven i v.val (p.map phi) (by
      simp only [Walk.length_map]; change i ≤ 100*(i+2)^4
      nlinarith [Nat.zero_le (i^2), Nat.zero_le (i^3), Nat.zero_le (i^4)])
    simpa using hp
  rcases n with _ | i
  · -- The would-be first rank is empty, as F₀ is empty.
    have h0 : (hubs F 0).card = 0 := by simpa using hubs_card F hF 0
    have : IsEmpty {x | rank x = 0+1} := ⟨fun x ↦ by
      rcases rmem x.property with ⟨c, hc, _⟩
      simp [card_eq_zero.mp h0] at hc⟩
    exact Colorable.of_isEmpty 2
  let T : Set V := {x | rank x = (i+1)+1}
  let D : Set (Sym2 V) := (F i : Set (Sym2 V))
  let C := hubs F (i+1)
  have hD (a b : V) (h : s(a,b) ∈ F i) : a ∈ C :=
    (mem_hubs F).mpr ⟨i, by omega, s(a,b), h, Sym2.mem_mk_left ..⟩
  have hcover (x : V) (hx : x ∈ T) : ∃ c ∈ C, ∃ p : (G.deleteEdges D).Walk c x,
      p.length ≤ i+1 := by
    rcases rmem hx with ⟨z, hz, p, hp⟩
    obtain ⟨c, hc, q, hq⟩ := truncate hD p hz
    exact ⟨c, hc, q.reverse, by simpa using hq.trans hp⟩
  have hcolor := colorBalls (G.deleteEdges D) T C (i+1) hcover (fun x p h ↦
    heven i x p (h.trans (heven_bound i (hubs_card F hF (i+1)))))
  apply hcolor.of_hom
  exact ⟨id, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, fun hf ↦ by
    have ha : rank a.val ≤ i + 1 := (atend hf).2
    have := a.property
    change rank a.val = (i+1)+1 at this
    omega⟩⟩

end E74
