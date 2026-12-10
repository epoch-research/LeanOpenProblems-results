import Submission.NonFano.Block

/-! Basic finite counting and the sample space for clean three-axis blocks. -/

namespace NonFano.CB
noncomputable section
open scoped Classical
open Finset SimpleGraph
set_option backward.isDefEq.respectTransparency false

section Counting
variable {α β ι : Type*} [Fintype α]

def event (P : α → Prop) := univ.filter P

@[simp] theorem mem_event {P : α → Prop} {x : α} : x ∈ event P ↔ P x := by simp [event]

/-- Number of elements passing a test. -/
def count (P : α → Prop) : ℕ := (event P).card

theorem count_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : count P ≤ count Q :=
  card_le_card (monotone_filter_right univ fun x _ hx => h x hx)

theorem count_encode [Fintype β] {P : α → Prop} (f : ∀ x, P x → β)
    (hf : ∀ x y hx hy, f x hx = f y hy → x = y) : count P ≤ Fintype.card β := by
  let F (x : ↥(univ.filter P)) := f x.1 (mem_filter.mp x.2).2
  simpa only [count, event, Fintype.card_coe] using Fintype.card_le_of_injective F
    (fun x y h => Subtype.ext (hf _ _ _ _ h))

theorem count_or (P Q : α → Prop) : count (fun x => P x ∨ Q x) ≤ count P + count Q := by
  apply le_trans (b := ((univ.filter P) ∪ (univ.filter Q)).card) _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  rcases mem_event.mp hx with hp | hq
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hq⟩)

theorem count_exists_le [Fintype ι] (P : ι → α → Prop) (k : ℕ) (h : ∀ i, count (P i) ≤ k) :
    count (fun x => ∃ i, P i x) ≤ Fintype.card ι * k := by
  apply le_trans (b := (univ.biUnion (fun i => univ.filter (P i))).card) _
    (card_biUnion_le_card_mul _ _ _ fun i _ => h i)
  apply card_le_card
  intro x hx
  obtain ⟨i,hi⟩ := mem_event.mp hx
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
end Counting

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- Codegree counts all common neighbors, also when the inputs coincide. -/
def codegree (a b : V) := Fintype.card (G.commonNeighbors a b)

@[simp] theorem codegree_self (a : V) : codegree G a a = G.degree a := by
  have he : G.commonNeighbors a a = G.neighborSet a := by
    ext x; change (G.Adj a x ∧ G.Adj a x) ↔ G.Adj a x; simp
  exact (Fintype.card_congr (Equiv.setCongr he)).trans (card_neighborSet_eq_degree G a)

def badPairs : Finset (V × V) := univ.filter fun p => codegree G p.1 p.2 ≠ 1

@[simp] theorem mem_badPairs {p : V × V} : p ∈ badPairs G ↔ codegree G p.1 p.2 ≠ 1 := by
  simp [badPairs]

def Ecount := (badPairs G).card

def W := ∑ p ∈ badPairs G, codegree G p.1 p.2

/-- Total number of ordered cones (repetitions of axes allowed). -/
def mass := ∑ u : V, G.degree u ^ 3

/-- Absolute error budget on the scale of (cone, test vertex) pairs. -/
def error (d : ℕ) := 24 * (W G * d * (Fintype.card V + d^2) + Ecount G * d^3 +
  Fintype.card V * d^4 + Fintype.card V ^ 2 * d^2)

abbrev Cone := (u : V) × (Fin 3 → G.neighborSet u)
abbrev Sample := Cone G × V

variable {G}
abbrev root (s : Sample G) := s.1.1
abbrev axis (s : Sample G) (i : Fin 3) : V := (s.1.2 i).1

omit [Fintype V] in
theorem spoke (s : Sample G) (i : Fin 3) : G.Adj (root s) (axis s i) := (s.1.2 i).2

theorem card_cone : Fintype.card (Cone G) = mass G := by
  simp only [Cone, mass, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, card_neighborSet_eq_degree]

theorem mass_le {d : ℕ} (h : ∀ u, G.degree u ≤ d) : mass G ≤ Fintype.card V * d^3 := by
  calc
    _ ≤ ∑ _u : V, d^3 := sum_le_sum fun u _ => Nat.pow_le_pow_left (h u) _
    _ = _ := by simp

abbrev Order3 := Equiv.Perm (Fin 3)

theorem order_pair : ∀ i j : Fin 3, i ≠ j → ∃ t : Order3, t 0 = i ∧ t 1 = j := by decide

omit [Fintype V] in
theorem sample_ext (t : Order3) {s r : Sample G} (hu : root s = root r) (hw : s.2 = r.2)
    (h0 : axis s (t 0) = axis r (t 0)) (h1 : axis s (t 1) = axis r (t 1))
    (h2 : axis s (t 2) = axis r (t 2)) : s = r := by
  rcases s with ⟨⟨u,a⟩,w⟩
  rcases r with ⟨⟨v,b⟩,z⟩
  change u = v at hu; subst v
  change w = z at hw; subst z
  suffices a = b by rw [this]
  funext i
  obtain ⟨j,rfl⟩ := t.surjective i
  apply Subtype.ext
  fin_cases j <;> assumption

/-- Encode a neighbor in at most `d` slots without choosing a common labeling for vertices. -/
def slot {d : ℕ} (D : ∀ u, G.degree u ≤ d) {u x : V} (h : G.Adj u x) : Fin d :=
  Fin.castLE ((card_neighborSet_eq_degree G u).le.trans (D u))
    (Fintype.equivFin (G.neighborSet u) ⟨x,h⟩)

theorem unslot {d : ℕ} {D : ∀ u, G.degree u ≤ d} {u v x y : V} {h : G.Adj u x} {k : G.Adj v y}
    (hu : u = v) (hs : slot D h = slot D k) : x = y := by
  subst v
  exact congrArg Subtype.val ((Fintype.equivFin (G.neighborSet u)).injective
    (a₁ := ⟨x,h⟩) (a₂ := ⟨y,k⟩) (Fin.ext (congrArg (fun z : Fin d => z.val) hs)))

/-- Canonically choose a common neighbor when one exists. The fallback is not used on successes. -/
def meet (a b : V) : V := if h : Nonempty (G.commonNeighbors a b) then (Classical.choice h).1 else a

theorem meet_mem {a b : V} (h : codegree G a b = 1) :
    G.Adj a (meet (G := G) a b) ∧ G.Adj b (meet (G := G) a b) := by
  have hn : Nonempty (G.commonNeighbors a b) := Fintype.card_pos_iff.mp (by change 0 < codegree G a b; omega)
  rw [meet, dif_pos hn]
  exact (Classical.choice hn).2

theorem common_eq {a b x y : V} (h : codegree G a b = 1)
    (hx : G.Adj a x ∧ G.Adj b x) (hy : G.Adj a y ∧ G.Adj b y) : x = y :=
  congrArg Subtype.val (Fintype.card_le_one_iff.mp h.le
    (⟨x,hx⟩ : G.commonNeighbors a b) ⟨y,hy⟩)

abbrev pt (s : Sample G) (i : Fin 3) := meet (G := G) s.2 (axis s i)

/-- The tests needed to turn all passing test vertices of a fixed cone into block lines. -/
structure Good (s : Sample G) : Prop where
  inj : Function.Injective (axis s)
  axes : ∀ i j, i ≠ j → codegree G (axis s i) (axis s j) = 1
  hits : ∀ i, codegree G s.2 (axis s i) = 1
  ne_root : s.2 ≠ root s
  ne_axis : ∀ i, s.2 ≠ axis s i
  nonadj_root : ¬G.Adj (root s) s.2
  nonadj_axis : ∀ i, ¬G.Adj (axis s i) s.2
  det : ∀ i j, i ≠ j → codegree G (pt s i) (pt s j) = 1

/-- A bad pair of chosen points, tested only after the three prerequisite codegrees pass. -/
def badMeet (s : Sample G) (i j : Fin 3) : Prop :=
  codegree G (axis s i) (axis s j) = 1 ∧ codegree G s.2 (axis s i) = 1 ∧
  codegree G s.2 (axis s j) = 1 ∧ codegree G (pt s i) (pt s j) ≠ 1

def fault (s : Sample G) (i j : Fin 3) : Prop :=
  axis s i = axis s j ∨ codegree G (axis s i) (axis s j) ≠ 1 ∨ codegree G s.2 (axis s i) ≠ 1 ∨
  s.2 = root s ∨ s.2 = axis s i ∨ G.Adj (root s) s.2 ∨ G.Adj (axis s i) s.2 ∨ badMeet s i j

theorem blame {s : Sample G} (h : ¬Good s) : ∃ t : Order3, fault s (t 0) (t 1) := by
  by_contra! clean
  have pair (i j : Fin 3) (hn : i ≠ j) : ¬fault s i j := by
    obtain ⟨t,rfl,rfl⟩ := order_pair i j hn
    exact clean t
  simp only [fault, not_or, not_not] at pair
  have other : ∀ i : Fin 3, ∃ j : Fin 3, i ≠ j := by decide
  have hits (i) := (pair i _ (other i).choose_spec).2.2.1
  apply h
  refine ⟨fun {i j} he => by_contra fun hn => (pair i j hn).1 he,
    fun i j hn => (pair i j hn).2.1, hits, (pair 0 1 (by decide)).2.2.2.1,
    fun i => (pair i _ (other i).choose_spec).2.2.2.2.1, (pair 0 1 (by decide)).2.2.2.2.2.1,
    fun i => (pair i _ (other i).choose_spec).2.2.2.2.2.2.1, ?_⟩
  intro i j hn
  by_contra hm
  exact (pair i j hn).2.2.2.2.2.2.2 ⟨(pair i j hn).2.1, hits i, hits j, hm⟩

end
end NonFano.CB
