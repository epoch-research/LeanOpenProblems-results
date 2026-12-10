import Submission.Upper.BatchExposure
import Submission.Upper.BatchRound

/-! # Iteration of finite, paid batch cuts

A template-specific strategy supplies *layouts and exposure costs*, not a
one-round packing lemma. The ledger tracks separate old rooted regions with
labels specified by original positions. `force_power_of_counts` is the finite
conditional conclusion. There is no asymptotic extremal bound assumed here.
-/

namespace Erdos571.Batch

open Finset SimpleGraph Erdos571.Alg

variable {R I V S : Type*} {F : SimpleGraph R} {G : SimpleGraph V} {k : ℕ}

/-- One component of the marked forest, with its indicated root tuple given
by positions in the original full drawing. -/
structure Region (R : Type*) where
  Root : Type
  Interior : Type
  graph : SimpleGraph (Root ⊕ Interior)
  label : Root → R

def Region.Holds (Z : Region R) (f : R → V) (G : SimpleGraph V) (M : ℕ) : Prop :=
  Ample Z.graph G M (f ∘ Z.label)

namespace Layout

variable {L : Type*} {D : Shape F L k} {C : Finset R} (X : Layout D C)

def joinedRegion : Region R :=
  ⟨X.Root,X.graft.Interior,X.whole, fun a ↦ X.coord (.inl a)⟩

def oldRegion (z : X.Old) : Region R :=
  ⟨X.graft.Roots z,X.graft.Inside z,X.graft.old z, fun a ↦ X.coord (X.graft.atRoot z a)⟩

end Layout

/-- Use only physical edges of the original template when testing lightness. -/
theorem Light.restrict_graph {J : SimpleGraph R} (sub : J ≤ F) {s : ℕ} {f : R → V}
    (h : Light F G k s f) : Light J G k s f := fun n h₂ hk p ↦
  h n h₂ hk (p.map id Function.injective_id (fun _ _ e ↦ sub e))

/-- A state ledger. `mass` is an exclusive lower bound for the surviving
number of original rows; `amp` the required individual component power. -/
structure Ledger (R S : Type*) where
  regions : S → Set (Region R)
  depth : S → ℕ
  mass : S → ℕ
  amp : S → ℕ

def Ledger.Holds (B : Ledger R S) (st : S) (G : SimpleGraph V) (row : R → V) : Prop :=
  ∀ Z ∈ B.regions st, Z.Holds row G (B.amp st)

/-- Cut combinatorics, independent of the host and of any embedding counts. -/
structure Cut (F : SimpleGraph R) (I : Type*) (k : ℕ) where
  Bin : Type
  Link : Type
  J : SimpleGraph R
  physical : J ≤ F
  shape : Shape J Link k
  key : I → Bin
  layout : ∀ C, shape.Eligible C → Layout shape C

/-- A way to discharge the two counting premises of a `Paid` cut by actual
role exposures. `frozen` contains the cap roles, often many more than their
retained root labels. Scripts depend only on the combinatorial cut. -/
structure Cut.Codes (X : Cut F I k) (O : Finset I) (val : I → R → V) where
  bins : List (Read F)
  legalBins : Read.Legal ∅ bins
  binCode : ∀ i ∈ O, ∀ j ∈ O,
    (∀ r ∈ Read.finalRoles ∅ bins, val i r = val j r) → X.key i = X.key j
  frozen : Set R
  pinned : ∀ b r, r ∈ frozen → Pinned (binAt O X.key b) val r
  ext : List (Read F)
  legalExt : Read.Legal (frozen ∪ X.shape.roles) ext
  extCode : ∀ i ∈ O, ∀ j ∈ O, X.key i = X.key j →
    (∀ r ∈ Read.finalRoles (frozen ∪ X.shape.roles) ext, val i r = val j r) → i = j
  short : ∀ n p, .link n p ∈ bins ∨ .link n p ∈ ext → n ≤ k

open Classical in
/-- The two bounds used in the cut budget, from legal exposure scripts. No
bound on *all* paths between known endpoints is assumed. -/
theorem Cut.Codes.bounds [Fintype V] [DecidableRel G.Adj] {X : Cut F I k} {O : Finset I}
    {val : I → R → V} (c : X.Codes O val) (D s : ℕ) (deg : ∀ v, G.degree v ≤ D)
    (typed : TypedOn O val) (draw : ∀ i ∈ O, ∀ ⦃a b⦄, F.Adj a b → G.Adj (val i a) (val i b))
    (light : ∀ i ∈ O, Light F G k s (val i)) :
    (O.image X.key).card ≤ (c.bins.map (Read.cost (Fintype.card V) D s)).prod ∧
    ∀ b img, ((binAt O X.key b).filter fun i ↦ support X.shape.roles val i = img).card ≤
      (c.ext.map (Read.cost (Fintype.card V) D s)).prod := by
  classical
  have shorter (n) (hn : n ≤ k) (i) (hi : i ∈ O) : Light F G n s (val i) :=
    fun m hm hmn ↦ light i hi m hm (hmn.trans hn)
  constructor
  · exact Read.script_bound O X.key val D s deg draw ∅ (by simp) c.bins c.legalBins
      (fun n p hp ↦ ⟨typed,shorter n (c.short n p (Or.inl hp))⟩) c.binCode
  · intro b img
    let A := (binAt O X.key b).filter fun i ↦ support X.shape.roles val i = img
    have hb : A ⊆ binAt O X.key b := filter_subset ..
    have hO : A ⊆ O := hb.trans (filter_subset ..)
    have h := Read.script_bound A id val D s deg (fun i hi ↦ draw i (hO hi))
      (c.frozen ∪ X.shape.roles) (fun r hr i hi j hj ↦ hr.elim
        (fun h ↦ c.pinned b r h i (hb hi) j (hb hj))
        (fun h ↦ eq_on_of_support_eq typed (hO hi) (hO hj) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h))
      c.ext c.legalExt (fun n p hp ↦ ⟨fun _ hi _ hj _ _ e ↦ typed (hO hi) (hO hj) e,
        fun i hi ↦ shorter n (c.short n p (Or.inr hp)) i (hO hi)⟩)
      (fun i hi j hj he ↦ c.extCode i (hO hi) j (hO hj) ((mem_filter.mp (hb hi)).2.trans (mem_filter.mp (hb hj)).2.symm) he)
    simpa only [image_id] using h

open Classical in
/-- Finite data sufficient to pay a cut from this state. The counts are of
bins and full-original extensions of one specified batch image. For example
`#bins ≤ n^(1+Y) D^eP`, `ext ≤ const·D^e₀`. Each attachment merely points to
an old component in the ledger. There is **no** next-state ampleness here. -/
structure Paid (X : Cut F I k) (O : Finset I) (val : I → R → V) (s : ℕ) (B : Ledger R S) (st : S) where
  P : ℕ
  ext : ℕ
  nextMass : ℕ
  nextPower : ℕ
  rich_le : s ≤ P
  two_le : 2 ≤ P
  power_le : nextPower ≤ P
  mult : ∀ b img, ((binAt O X.key b).filter fun i ↦ support X.shape.roles val i = img).card ≤ ext
  frozen : ∀ b r, r ∈ X.shape.roots → Pinned (binAt O X.key b) val r
  capRoots : ∀ C hc b, (X.layout C hc).RootControl (binAt O X.key b) val
  charged : (O.image X.key).card * (flowerCost P X.shape.roles.card * ext) +
    2 ^ X.shape.hubs.card * nextMass ≤ B.mass st
  old : ∀ C hc z, (X.layout C hc).oldRegion z ∈ B.regions st
  room : ∀ C hc, (X.layout C hc).graft.budget nextPower < B.amp st
  next : ∀ C, X.shape.Eligible C → S
  decrease : ∀ C hc, B.depth (next C hc) < B.depth st
  mass_le : ∀ C hc, B.mass (next C hc) ≤ nextMass
  joined_power_le : ∀ C hc, B.amp (next C hc) ≤ nextPower
  kept_power_le : ∀ C hc, B.amp (next C hc) ≤ B.amp st
  regions_next : ∀ C hc, ∀ Z ∈ B.regions (next C hc), Z = (X.layout C hc).joinedRegion ∨ Z ∈ B.regions st

/-- Propagate the full state invariant on a subfamily. Individual untouched
certificates survive automatically; only the joined region uses new copies. -/
theorem Paid.progress {X : Cut F I k} {O : Finset I} {val : I → R → V} {s : ℕ}
    {B : Ledger R S} {st : S} (p : Paid X O val s B st) {A : Finset I} (hA : A ⊆ O)
    (large : B.mass st < A.card) (typed : TypedOn A val)
    (draw : ∀ i ∈ A, ∀ ⦃a b⦄, F.Adj a b → G.Adj (val i a) (val i b))
    (light : ∀ i ∈ A, Light F G k s (val i)) (holds : ∀ i ∈ A, B.Holds st G (val i)) :
    ∃ st', B.depth st' < B.depth st ∧ ∃ A' ⊆ A, B.mass st' < A'.card ∧ ∀ i ∈ A', B.Holds st' G (val i) := by
  classical
  have sub b : binAt A X.key b ⊆ binAt O X.key b := filter_subset_filter _ hA
  obtain ⟨C,hc,A',hsub,hsize,joined⟩ := advance (D := X.shape) A X.key val s p.P p.ext p.nextMass
    p.nextPower (B.amp st) typed (fun i hi _ _ e ↦ draw i hi (X.physical e))
    (fun b r hr i hi j hj ↦ p.frozen b r hr i (sub _ hi) j (sub _ hj))
    (fun i hi ↦ (light i hi).restrict_graph X.physical) p.rich_le p.two_le p.power_le
    (fun b img ↦ (card_le_card (filter_subset_filter _ (sub b))).trans (p.mult b img))
    (lt_of_le_of_lt ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card (image_subset_image hA))) _).trans p.charged) large)
    X.layout (fun C hc b a ↦ (p.capRoots C hc b a).imp_right fun hh i hi j hj ↦ hh i (sub _ hi) j (sub _ hj))
    (fun C hc i hi z ↦ holds i hi _ (p.old C hc z)) p.room
  refine ⟨p.next C hc,p.decrease C hc,A',hsub,(p.mass_le C hc).trans_lt hsize,?_⟩
  intro i hi Z hZ
  rcases p.regions_next C hc Z hZ with rfl | h
  · exact (joined i hi).mono (p.joined_power_le C hc)
  · exact (holds i (hsub hi) Z h).mono (p.kept_power_le C hc)

/-- Finite iteration to depth zero (typically depth is the number of unmarked
hubs). All rounds still use the initial supply of typed light originals. -/
theorem iterate (B : Ledger R S) (O : Finset I) (val : I → R → V) (k s : ℕ)
    (typed : TypedOn O val) (draw : ∀ i ∈ O, ∀ ⦃a b⦄, F.Adj a b → G.Adj (val i a) (val i b))
    (light : ∀ i ∈ O, Light F G k s (val i))
    (cuts : ∀ st, 0 < B.depth st → ∃ X : Cut F I k, Nonempty (Paid X O val s B st))
    (start : S) (large : B.mass start < O.card) (initial : ∀ i ∈ O, B.Holds start G (val i)) :
    ∃ st, B.depth st = 0 ∧ ∃ A ⊆ O, B.mass st < A.card ∧ ∀ i ∈ A, B.Holds st G (val i) := by
  suffices go : ∀ n st, B.depth st = n → ∀ A ⊆ O, B.mass st < A.card → (∀ i ∈ A, B.Holds st G (val i)) →
      ∃ doneSt, B.depth doneSt = 0 ∧ ∃ A' ⊆ O, B.mass doneSt < A'.card ∧ ∀ i ∈ A', B.Holds doneSt G (val i) from
    go _ start rfl O Subset.rfl large initial
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro st hn A hsub hmass hold
    by_cases hz : B.depth st = 0
    · exact ⟨st,hz,A,hsub,hmass,hold⟩
    obtain ⟨X,⟨paid⟩⟩ := cuts st (by omega)
    obtain ⟨st',hd,A',ha',hs,hcert⟩ := paid.progress hsub hmass
      (fun _ ha _ hb _ _ he ↦ typed (hsub ha) (hsub hb) he)
      (fun i hi ↦ draw i (hsub hi)) (fun i hi ↦ light i (hsub hi)) hold
    exact ih _ (hd.trans_eq hn) st' rfl A' (ha'.trans hsub) hs hcert

open Classical in
/-- Conditional finite batch theorem, starting from exact light-path counts.
`cuts` is a template/layout and cost obligation on the typed light supplies;
`terminal` is only containment *between templates*. The conclusion is host
containment of the genuine clean power. No regularization, local rich-path
estimate, or floor-word strategy is smuggled in as a batch inference. -/
theorem force_power_of_counts {A U : Type} (target : SimpleGraph (A ⊕ U)) (t : ℕ)
    [Fintype R] [Fintype V] [Nonempty R] (B : Ledger R S) (raw : Finset I) (val : I → R → V)
    (inj : ∀ i ∈ raw, Function.Injective (val i))
    (draw : ∀ i ∈ raw, ∀ ⦃a b⦄, F.Adj a b → G.Adj (val i a) (val i b))
    (tests : Finset (Σ n, Segment F n)) (k s : ℕ) (E : (Σ n, Segment F n) → ℕ)
    (cover : ∀ n, 2 ≤ n → n ≤ k → ∀ p : Segment F n, ⟨n,p⟩ ∈ tests)
    (exts : ∀ p ∈ tests, ∀ w, (raw.filter fun i ↦ trace p.2 val i = w).card ≤ E p)
    (start : S) (empty : B.regions start = ∅)
    (enough : (∑ p ∈ tests, richTraceCount raw val G s p * E p) +
      Fintype.card R ^ Fintype.card R * B.mass start < raw.card)
    (cuts : ∀ O ⊆ raw, TypedOn O val → (∀ i ∈ O, Light F G k s (val i)) → ∀ st, 0 < B.depth st →
      ∃ X : Cut F I k, Nonempty (Paid X O val s B st))
    (terminal : ∀ st, B.depth st = 0 → ∃ Z ∈ B.regions st, cleanPower target t ⊑ cleanPower Z.graph (B.amp st)) :
    cleanPower target t ⊑ G := by
  obtain ⟨O,hO,typed,light,hl⟩ := light_typed_input (G := G) raw val inj tests k s E cover exts
  have hl' : B.mass start < O.card := by
    by_contra! h
    exact enough.not_ge (hl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _))
  obtain ⟨st,hz,A',-,hm,hcert⟩ := iterate B O val k s typed (fun i hi ↦ draw i (hO hi)) light
    (cuts O hO typed light) start hl' (fun i _ Z hZ ↦ by simp [empty] at hZ)
  obtain ⟨Z,hZ,⟨inc⟩⟩ := terminal st hz
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hm)
  obtain ⟨c,-⟩ := hcert i hi Z hZ
  exact ⟨c.comp inc⟩

end Erdos571.Batch
