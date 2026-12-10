import Submission.Framework

/-! # Subdividing and powering seeds

The edges are first constructed with the natural direction along each subdivided
chain (and out of each apex), then oriented according to their new bipartition.
Both apices are kept; their assignment to old vertices uses the *old* bipartition.
-/

namespace E571

namespace SeedStep

abbrev Vertex (P : Seed) (s : ℕ) := (Bool ⊕ P.R) ⊕ (P.I ⊕ P.E × Fin s)
abbrev Edge (P : Seed) (s : ℕ) := (P.E × Fin (s + 1)) ⊕ P.I

def old (P : Seed) (s : ℕ) : P.R ⊕ P.I → Vertex P s
  | .inl r => .inl (.inr r)
  | .inr i => .inr (.inl i)

def apex (P : Seed) (s : ℕ) (b : Bool) : Vertex P s := .inl (.inl b)

def mid (P : Seed) (s : ℕ) (e : P.E) (n : Fin s) : Vertex P s := .inr (.inr (e, n))

private theorem old_injective (P : Seed) (s : ℕ) : Function.Injective (old P s) := by
  intro a b h
  cases a <;> cases b <;> simp_all [old]

/-- Position of a branch vertex on any incident chain. -/
def pos (s : ℕ) (b : Bool) : ℕ := if b then s + 1 else 0

def side (P : Seed) (s : ℕ) : Vertex P s → Bool
  | .inl (.inl b) => !(pos s b).bodd
  | .inl (.inr r) => (pos s (P.side (.inl r))).bodd
  | .inr (.inl i) => (pos s (P.side (.inr i))).bodd
  | .inr (.inr (_, n)) => (n.val + 1).bodd

@[simp] theorem side_old (P : Seed) (s : ℕ) (v : P.R ⊕ P.I) :
    side P s (old P s v) = (pos s (P.side v)).bodd := by cases v <;> rfl

/-- One plus the chain position, with zero reserved for apices. This increases
strictly along *all* raw edges, even before orienting them by color. -/
private def rank (P : Seed) (s : ℕ) : Vertex P s → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr r) => pos s (P.side (.inl r)) + 1
  | .inr (.inl i) => pos s (P.side (.inr i)) + 1
  | .inr (.inr (_, n)) => (n.val + 1) + 1

private theorem rank_old (P : Seed) (s : ℕ) (v : P.R ⊕ P.I) :
    rank P s (old P s v) = pos s (P.side v) + 1 := by cases v <;> rfl

def chain (P : Seed) (s : ℕ) (e : P.E) : ℕ → Vertex P s
  | 0 => old P s (P.l e)
  | j + 1 => if h : j < s then mid P s e ⟨j, h⟩ else old P s (P.r e)

@[simp] theorem side_chain (P : Seed) (s : ℕ) (e : P.E) (j : ℕ) (hj : j ≤ s+1) :
    side P s (chain P s e j) = j.bodd := by
  cases j with
  | zero => simp [chain, P.side_l, pos]
  | succ j =>
    by_cases h : j < s
    · simp [chain, h, mid, side]
    · have : j = s := by omega
      subst j
      simp [chain, P.side_r, pos]

private theorem rank_chain (P : Seed) (s : ℕ) (e : P.E) (j : ℕ) (hj : j ≤ s+1) :
    rank P s (chain P s e j) = j + 1 := by
  cases j with
  | zero => simp [chain, rank_old, P.side_l, pos]
  | succ j =>
    by_cases h : j < s
    · simp [chain, h, mid, rank]
    · have : j = s := by omega
      subst j
      simp [chain, rank_old, P.side_r, pos]

/-- Raw starts: on a chain travel from the original left towards the right. -/
def start (P : Seed) (s : ℕ) : Edge P s → Vertex P s
  | .inl (e, j) => chain P s e j.val
  | .inr i => apex P s (P.side (.inr i))

def stop (P : Seed) (s : ℕ) : Edge P s → Vertex P s
  | .inl (e, j) => chain P s e (j.val+1)
  | .inr i => old P s (.inr i)

private theorem different (P : Seed) (s : ℕ) (a : Edge P s) :
    side P s (start P s a) ≠ side P s (stop P s a) := by
  rcases a with ⟨e, j⟩ | i
  · rw [start, stop, side_chain _ _ _ _ j.isLt.le,
      side_chain _ _ _ _ j.isLt, Nat.bodd_succ]
    simp
  · rw [start, stop, side_old]
    simp [apex, side]

private theorem increasing (P : Seed) (s : ℕ) (a : Edge P s) :
    rank P s (start P s a) < rank P s (stop P s a) := by
  rcases a with ⟨e, j⟩ | i
  · rw [start, stop, rank_chain _ _ _ _ j.isLt.le, rank_chain _ _ _ _ j.isLt]
    omega
  · rw [start, stop, rank_old]
    simp [apex, rank]

/-- At fixed position, an edge determines its old edge label from a midpoint,
or from the pair of old endpoints if there are no midpoints. -/
private theorem chain_edge_unique (P : Seed) (s : ℕ) (e f : P.E) (j : ℕ) (hj : j ≤ s)
    (ha : chain P s e j = chain P s f j)
    (hb : chain P s e (j+1) = chain P s f (j+1)) : e = f := by
  by_cases h : j < s
  · simpa [chain, h, mid] using hb
  · have : j = s := by omega
    subst j
    cases s with
    | zero =>
      apply P.simple
      exact Prod.ext (old_injective P 0 ha) (old_injective P 0 (by simpa [chain] using hb))
    | succ s => simpa [chain, mid] using ha

private theorem raw_injective (P : Seed) (s : ℕ) :
    Function.Injective fun a : Edge P s => (start P s a, stop P s a) := by
  intro a b h
  obtain ⟨ha, hb⟩ : start P s a = start P s b ∧ stop P s a = stop P s b := Prod.mk.inj h
  have hr := congrArg (rank P s) ha
  rcases a with ⟨e, i⟩ | u <;> rcases b with ⟨f, j⟩ | v
  · have hij : i.val = j.val := by
      simpa only [start, rank_chain _ _ _ _ i.isLt.le, rank_chain _ _ _ _ j.isLt.le,
        Nat.add_right_cancel_iff] using hr
    have := Fin.ext hij
    subst j
    have hef := chain_edge_unique P s e f i.val (Nat.le_of_lt_succ i.isLt) ha hb
    subst f
    rfl
  · change rank P s (chain P s e i.val) = 0 at hr
    rw [rank_chain _ _ _ _ i.isLt.le] at hr
    omega
  · change 0 = rank P s (chain P s f j.val) at hr
    rw [rank_chain _ _ _ _ j.isLt.le] at hr
    omega
  · simpa [stop, old] using hb

private theorem raw_private (P : Seed) (s : ℕ) (a : Edge P s) :
    (∃ i, start P s a = .inr i) ∨ (∃ i, stop P s a = .inr i) := by
  rcases a with ⟨e, j⟩ | i
  · by_cases h : j.val < s
    · exact Or.inr ⟨.inr (e, ⟨j.val, h⟩), by simp [stop, chain, h, mid]⟩
    · have hj : j.val = s := by have := j.isLt; omega
      cases s with
      | zero =>
        rcases P.private_end e with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact Or.inl ⟨.inl i, by simp [start, chain, hi, old]⟩
        · exact Or.inr ⟨.inl i, by simp [stop, chain, hi, old]⟩
      | succ s => exact Or.inl ⟨.inr (e, ⟨s, Nat.lt_succ_self _⟩), by simp [start, hj, chain, mid]⟩
  · exact Or.inr ⟨.inl i, rfl⟩

/-- Sort an endpoint pair by color. -/
def left {X : Type} (c : X → Bool) (x y : X) : X := if c x then y else x

def right {X : Type} (c : X → Bool) (x y : X) : X := if c x then x else y

private theorem sorted_colors {X : Type} (c : X → Bool) (x y : X) (h : c x ≠ c y) :
    c (left c x y) = false ∧ c (right c x y) = true := by
  cases hx : c x <;> cases hy : c y <;> simp_all [left, right]

private theorem sorted_injective {X A : Type} (c : X → Bool) (a b : A → X) (n : X → ℕ)
    (hlt : ∀ e, n (a e) < n (b e)) (hinj : Function.Injective fun e => (a e, b e)) :
    Function.Injective fun e => (left c (a e) (b e), right c (a e) (b e)) := by
  intro e f h
  have hu : (a e = a f ∧ b e = b f) ∨ (a e = b f ∧ b e = a f) := by
    cases he : c (a e) <;> cases hf : c (a f) <;> simp [left, right, he, hf] at h <;> tauto
  rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hinj (Prod.ext ha hb)
  · have hlt' := hlt e
    rw [ha, hb] at hlt'
    exact (not_lt_of_ge (hlt f).le hlt').elim

private theorem sorted_private {X : Type} (c : X → Bool) (x y : X) (Q : X → Prop)
    (h : Q x ∨ Q y) : Q (left c x y) ∨ Q (right c x y) := by
  cases hx : c x <;> simp [left, right, hx] <;> tauto

end SeedStep

open SeedStep

/-- Replace each old edge by its own `(s+1)`-edge chain. The two new roots
are joined to old nonroots according to the old nonroots' original sides. -/
def stepSeed (P : Seed) (s : ℕ) : Seed where
  R := Bool ⊕ P.R
  I := P.I ⊕ P.E × Fin s
  E := SeedStep.Edge P s
  l a := left (side P s) (start P s a) (stop P s a)
  r a := right (side P s) (start P s a) (stop P s a)
  side := SeedStep.side P s
  side_l a := (sorted_colors _ _ _ (different P s a)).1
  side_r a := (sorted_colors _ _ _ (different P s a)).2
  simple := sorted_injective _ _ _ _ (increasing P s) (raw_injective P s)
  private_end a := sorted_private (side P s) _ _ (fun v : Vertex P s => ∃ i, v = .inr i) (raw_private P s a)

instance stepSeed_nonempty_E (P : Seed) (s : ℕ) [Nonempty P.E] : Nonempty (stepSeed P s).E :=
  Nonempty.map (fun e : P.E => Sum.inl (e, (0 : Fin (s+1)))) inferInstance

@[simp] theorem stepSeed_card_R (P : Seed) (s : ℕ) :
    Fintype.card (stepSeed P s).R = Fintype.card P.R + 2 := by
  change Fintype.card (Bool ⊕ P.R) = _
  simp [Nat.add_comm]

@[simp] theorem stepSeed_card_I (P : Seed) (s : ℕ) :
    Fintype.card (stepSeed P s).I = Fintype.card P.I + s * Fintype.card P.E := by
  change Fintype.card (P.I ⊕ P.E × Fin s) = _
  simp [Nat.mul_comm]

@[simp] theorem stepSeed_card_E (P : Seed) (s : ℕ) :
    Fintype.card (stepSeed P s).E = (s+1) * Fintype.card P.E + Fintype.card P.I := by
  change Fintype.card ((P.E × Fin (s+1)) ⊕ P.I) = _
  simp [Nat.mul_comm]

/-- A private endpoint remembers which copy an edge came from; forgetting the
copy first recovers the original edge by the seed's simplicity. -/
theorem power_simple (P : Seed) (t : ℕ) : (P.power t).Simple := by
  rintro ⟨j, e⟩ ⟨k, f⟩ h
  change (P.loc j (P.l e), P.loc j (P.r e)) = (P.loc k (P.l f), P.loc k (P.r f)) at h
  obtain ⟨hl, hr⟩ := Prod.mk.inj h
  have hef : e = f := P.simple (Prod.ext
    (by simpa only [Seed.forget_loc] using congrArg P.forget hl)
    (by simpa only [Seed.forget_loc] using congrArg P.forget hr))
  subst f
  have hjk : j = k := by
    rcases P.private_end e with ⟨i, hi⟩ | ⟨i, hi⟩
    · simpa [hi, Seed.loc] using hl
    · simpa [hi, Seed.loc] using hr
  subst k
  rfl

@[simp] theorem power_card_V (P : Seed) (t : ℕ) :
    Fintype.card (P.power t).V = Fintype.card P.R + t * Fintype.card P.I := by
  change Fintype.card (P.R ⊕ Fin t × P.I) = _
  simp

@[simp] theorem power_card_E (P : Seed) (t : ℕ) :
    Fintype.card (P.power t).E = t * Fintype.card P.E := by
  change Fintype.card (Fin t × P.E) = _
  simp

namespace SeedStep

/-- The lift contains exactly these vertex labels, just grouped in a different
order. Its additional apex-to-old-root *edges* will not be used for placement. -/
def labels (P : Seed) (s t : ℕ) : ((stepSeed P s).power t).V ≃ LiftV (P.power t) s where
  toFun
    | .inl (.inl b) => .inl b
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (j, .inl i) => .inr (.inl (.inr (j, i)))
    | .inr (j, .inr (e, n)) => .inr (.inr ((j, e), n))
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr (j, i))) => .inr (j, .inl i)
    | .inr (.inr ((j, e), n)) => .inr (j, .inr (e, n))
  left_inv x := by rcases x with (b | r) | ⟨j, i | ⟨e, n⟩⟩ <;> rfl
  right_inv x := by rcases x with b | ((r | ⟨j, i⟩) | ⟨⟨j, e⟩, n⟩) <;> rfl

private theorem labels_old (P : Seed) (s t : ℕ) (j : Fin t) (v : P.R ⊕ P.I) :
    labels P s t ((stepSeed P s).loc j (old P s v)) = .inr (.inl (P.loc j v)) := by
  cases v <;> rfl

private theorem labels_chain (P : Seed) (s t : ℕ) (j : Fin t) (e : P.E) (n : ℕ) :
    labels P s t ((stepSeed P s).loc j (chain P s e n)) = chainAt (P.power t) s (j, e) n := by
  cases n with
  | zero => exact labels_old P s t j (P.l e)
  | succ n =>
    by_cases hn : n < s
    · simp [chain, chainAt, hn, show n + 1 ≤ s from hn]
      rfl
    · simpa [chain, chainAt, hn, show ¬n + 1 ≤ s from hn, Seed.power] using labels_old P s t j (P.r e)

/-- Reference coloring on the labels of a lift. -/
def liftSide (H : Diagram) (s : ℕ) : LiftV H s → Bool
  | .inl b => !(pos s b).bodd
  | .inr (.inl v) => (pos s (H.side v)).bodd
  | .inr (.inr (_, n)) => (n.val+1).bodd

private theorem labels_side (P : Seed) (s t : ℕ) (v : ((stepSeed P s).power t).V) :
    liftSide (P.power t) s (labels P s t v) = ((stepSeed P s).power t).side v := by
  rcases v with (b | r) | ⟨j, i | ⟨e, n⟩⟩ <;> rfl

/-- Pin adjacency makes all old vertices of each original side the same color.
A chain on one edge relates those two colors, fixing the flip even for isolates. -/
private theorem lift_colors (H : Diagram) (s : ℕ) [Nonempty H.E] {V : Type} {G : SimpleGraph V}
    {c : V → Bool} (hc : Proper G c) (f : LiftV H s ↪ V)
    (hpin : ∀ v : H.V, G.Adj (f (.inl (H.side v))) (f (.inr (.inl v))))
    (hpath : ∀ e : H.E, ∀ j < s+1, G.Adj (f (chainAt H s e j)) (f (chainAt H s e (j+1)))) :
    ∃ flip : Bool, ∀ x, c (f x) = xor (liftSide H s x) flip := by
  have hOld (v : H.V) : c (f (.inr (.inl v))) = !c (f (.inl (H.side v))) :=
    Bool.eq_not_of_ne (hc (hpin v)).symm
  let flip := !c (f (.inl false))
  have hChain (e : H.E) (j : ℕ) (hj : j ≤ s+1) :
      c (f (chainAt H s e j)) = xor j.bodd flip := by
    induction j with
    | zero => simp [chainAt, hOld, H.side_l, flip]
    | succ j ih =>
      have h := Bool.eq_not_of_ne (hc (hpath e j hj)).symm
      rw [h, ih (by omega), Nat.bodd_succ, Bool.not_xor]
  obtain ⟨e₀⟩ := ‹Nonempty H.E›
  have hTrue : (!c (f (.inl true))) = xor (s+1).bodd flip := by
    simpa [chainAt, hOld, H.side_r] using hChain e₀ (s+1) (le_refl _)
  have hPin (b : Bool) : (!c (f (.inl b))) = xor (pos s b).bodd flip := by
    cases b with
    | false => simp [pos, flip]
    | true => exact hTrue
  refine ⟨flip, ?_⟩
  rintro (b | (v | ⟨e, n⟩))
  · change c (f (.inl b)) = xor (!(pos s b).bodd) flip
    rw [Bool.not_xor, ← hPin, Bool.not_not]
  · exact (hOld v).trans (hPin (H.side v))
  · change c (f (.inr (.inr (e, n)))) = xor (n.val+1).bodd flip
    simpa [chainAt, show n.val + 1 ≤ s from n.isLt] using hChain e (n.val+1) (Nat.succ_le_succ n.isLt.le)

end SeedStep

/-- Restrict a lift of the old power to the chains and private apex edges of
the new power. The host coloring agrees on all vertex labels up to one flip. -/
theorem step_placed (P : Seed) (s t : ℕ) [Nonempty P.E] [Nonempty (Fin t)]
    {V : Type} (G : SimpleGraph V) (c : V → Bool) (hc : Proper G c) :
    Lift (P.power t) s G → Placed ((stepSeed P s).power t) G c := by
  rintro ⟨f, hpin, hpath⟩
  refine ⟨(labels P s t).toEmbedding.trans f, ?_, ?_⟩
  · rintro ⟨j, a⟩
    let g (v : Vertex P s) := f (labels P s t ((stepSeed P s).loc j v))
    change G.Adj (g (left (side P s) (start P s a) (stop P s a)))
      (g (right (side P s) (start P s a) (stop P s a)))
    have h : G.Adj (g (start P s a)) (g (stop P s a)) := by
      rcases a with ⟨e, n⟩ | i
      · simpa only [g, start, stop, labels_chain] using hpath (j, e) n.val n.isLt
      · exact hpin (P.loc j (.inr i))
    cases hx : side P s (start P s a) with
    | false => simpa [left, right, hx] using h
    | true => simpa [left, right, hx] using h.symm
  · let _ : Nonempty (P.power t).E := inferInstanceAs (Nonempty (Fin t × P.E))
    obtain ⟨flip, hflip⟩ := lift_colors (P.power t) s hc f hpin hpath
    exact ⟨flip, fun v => (hflip (labels P s t v)).trans (congrArg (xor · flip) (labels_side P s t v))⟩

/-- The starting seed: one edge, rooted at its left endpoint. -/
def edgeSeed : Seed where
  R := PUnit
  I := PUnit
  E := PUnit
  l _ := .inl .unit
  r _ := .inr .unit
  side := Sum.elim (fun _ => false) (fun _ => true)
  side_l _ := rfl
  side_r _ := rfl
  simple := fun _ _ _ => Subsingleton.elim _ _
  private_end _ := Or.inr ⟨.unit, rfl⟩

instance edgeSeed_nonempty_E : Nonempty edgeSeed.E := ⟨PUnit.unit⟩

@[simp] theorem edgeSeed_card_R : Fintype.card edgeSeed.R = 1 := rfl
@[simp] theorem edgeSeed_card_I : Fintype.card edgeSeed.I = 1 := rfl
@[simp] theorem edgeSeed_card_E : Fintype.card edgeSeed.E = 1 := rfl

/-- Embed the rooted power as a star with `v` at the shared root. -/
private theorem star_placed (t : ℕ) {V : Type} (G : SimpleGraph V) (c : V → Bool)
    (hc : Proper G c) (v : V) (g : Fin t ↪ G.neighborSet v) : Placed (edgeSeed.power t) G c := by
  let f : (edgeSeed.power t).V → V
    | .inl _ => v
    | .inr (j, _) => (g j).val
  have hf : Function.Injective f := by
    rintro (⟨⟩ | ⟨j, ⟨⟩⟩) (⟨⟩ | ⟨k, ⟨⟩⟩) h
    · rfl
    · exact (G.ne_of_adj (g k).property h).elim
    · exact (G.ne_of_adj (g j).property h.symm).elim
    · have hjk : j = k := g.injective (Subtype.ext h)
      subst k
      rfl
  refine ⟨⟨f, hf⟩, ?_, c v, ?_⟩
  · intro e
    exact (g e.1).property
  · rintro (u | ⟨j, i⟩)
    · exact (Bool.false_xor (c v)).symm
    · exact (Bool.eq_not_of_ne (hc (g j).property).symm).trans (Bool.true_xor (c v)).symm

/-- More than `t * |V|` edges suffice to find a vertex with `t` distinct
neighbors, hence a placement of the `t`-th power of the single-edge seed. -/
theorem edgeSeed_upper (t : ℕ) (ht : 0 < t) : Upper (edgeSeed.power t) 0 := by
  refine ⟨(t : ℝ), by exact_mod_cast ht, ?_⟩
  intro V _ G _ c hc hdense
  have hd' : (t : ℝ) * (Fintype.card V : ℝ) < (G.edgeFinset.card : ℝ) := by simpa using hdense
  have hd : t * Fintype.card V < G.edgeFinset.card := by exact_mod_cast hd'
  obtain ⟨v, hv⟩ : ∃ v, t ≤ G.degree v := by
    by_contra! h
    have hs : ∑ v, G.degree v ≤ ∑ _v : V, t := Finset.sum_le_sum fun v _ => (h v).le
    rw [G.sum_degrees_eq_twice_card_edges] at hs
    have hs' : 2 * G.edgeFinset.card ≤ t * Fintype.card V := by simpa [Nat.mul_comm] using hs
    omega
  have hcard : Fintype.card (Fin t) ≤ Fintype.card (G.neighborSet v) := by
    simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hv
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact star_placed t G c hc v g

end E571
