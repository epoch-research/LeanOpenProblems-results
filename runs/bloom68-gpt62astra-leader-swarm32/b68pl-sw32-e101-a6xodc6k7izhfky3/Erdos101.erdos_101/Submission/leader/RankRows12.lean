import FormalConjecturesUtil

/-! Row identities in a discrete ordinal-chart limit. A finite test records
actual same-row bits, integer-clock comparisons, and the forward/backward
links whose endpoints it sees. Local realizability of these records on at most
three occupied sites suffices. Thus a chain cannot disappear between two
visible marks merely by leaving all bounded windows in the approximants. -/

namespace Erdos101.RankRows12
open Function

/-- A true source chart, before passing to a local limit. The clock in a
slot can be a signed rank in another slot. It must be injective on a fixed
row, but need not be injective on all events. -/
structure Source (I Y J : Type*) where
  events : Finset Y
  row : I → Y → J
  time : I → Y → ℤ
  time_inj : ∀ i, ∀ x ∈ events, ∀ y ∈ events, row i x = row i y → time i x = time i y → x = y
  pair_inj : ∀ i j, i ≠ j → ∀ x ∈ events, ∀ y ∈ events,
    row i x = row i y → row j x = row j y → x = y

/-- In a finite source the indicated second event is the first strictly
later event from the same row. It is a *global* immediate link in that
finite source, not just an immediate link among the queried labels. -/
def Source.Step {I Y J : Type*} (D : Source I Y J) (i : I) (x y : Y) : Prop :=
  D.row i x = D.row i y ∧ D.time i x < D.time i y ∧
    ∀ z ∈ D.events, D.row i x = D.row i z → D.time i x < D.time i z → D.time i y ≤ D.time i z

variable {I X Y J : Type*}

theorem Source.Step.unique_next {D : Source I Y J} {i : I} {x y z : Y}
    (hy : y ∈ D.events) (hz : z ∈ D.events) (a : D.Step i x y) (b : D.Step i x z) : y = z :=
  D.time_inj i y hy z hz (a.1.symm.trans b.1) (le_antisymm
    (a.2.2 z hz b.1 b.2.1) (b.2.2 y hy a.1 a.2.1))

theorem Source.Step.unique_prev {D : Source I Y J} {i : I} {x y z : Y}
    (hx : x ∈ D.events) (hy : y ∈ D.events) (a : D.Step i x z) (b : D.Step i y z) : x = y := by
  have hxy := a.1.trans b.1.symm
  apply D.time_inj i x hx y hy hxy
  exact le_antisymm (le_of_not_gt (fun h => a.2.1.not_ge (b.2.2 x hx hxy.symm h)))
    (le_of_not_gt (fun h => b.2.1.not_ge (a.2.2 y hy hxy h)))

/-- Limiting marks are indexed by occupied sites `X` only. Both links take
finite values; this can be obtained from the estimate on long links below.
`seen` is the transported same-ID bit, not defined from limit connectivity. -/
structure Diagram (I X : Type*) where
  time : I → X → ℤ
  seen : I → X → X → Prop
  next : I → X → X
  prev : I → X → X

/-- Testing a finite pattern against part of one actual source. Only order
in `time` matters; translating/rerooting a rank chart is harmless. -/
structure Match (L : Diagram I X) (A : Finset X) (D : Source I Y J) (f : X → Y) : Prop where
  inj : Set.InjOn f (A : Set X)
  valid : ∀ x ∈ A, f x ∈ D.events
  row : ∀ i, ∀ x ∈ A, ∀ y ∈ A, L.seen i x y ↔ D.row i (f x) = D.row i (f y)
  le_time : ∀ i, ∀ x ∈ A, ∀ y ∈ A, L.time i x ≤ L.time i y ↔ D.time i (f x) ≤ D.time i (f y)
  next : ∀ i, ∀ x ∈ A, L.next i x ∈ A → D.Step i (f x) (f (L.next i x))
  prev : ∀ i, ∀ x ∈ A, L.prev i x ∈ A → D.Step i (f (L.prev i x)) (f x)

/-- Only tests on at most three sites are needed for the entire conclusion. -/
def Local (L : Diagram I X) (Y J : Type*) := ∀ A : Finset X, A.card ≤ 3 →
    ∃ (D : Source I Y J) (f : X → Y), Match L A D f

private lemma trio [DecidableEq X] (x y z : X) : ({x,y,z} : Finset X).card ≤ 3 := by
  calc _ ≤ ({y,z} : Finset X).card + 1 := Finset.card_insert_le _ _
       _ ≤ _ := by have := Finset.card_insert_le y ({z} : Finset X); simpa using Nat.add_le_add_right this 1

/-- The complete deterministic coherence information carried to the limit. -/
structure Coherent (L : Diagram I X) : Prop where
  eqv : ∀ i, Equivalence (L.seen i)
  time_inj : ∀ i x y, L.seen i x y → L.time i x = L.time i y → x = y
  next_same : ∀ i x, L.seen i x (L.next i x)
  next_time : ∀ i x, L.time i x < L.time i (L.next i x)
  no_jump : ∀ i x y, L.seen i x y → L.time i x < L.time i y → L.time i (L.next i x) ≤ L.time i y
  next_prev : ∀ i, LeftInverse (L.next i) (L.prev i)
  prev_next : ∀ i, LeftInverse (L.prev i) (L.next i)
  pair_inj : ∀ i j, i ≠ j → ∀ x y, L.seen i x y → L.seen j x y → x = y

private lemma Match.lt_time {L : Diagram I X} {A : Finset X} {D : Source I Y J} {f : X → Y}
    (h : Match L A D f) {x y : X} (i : I) (hx : x ∈ A) (hy : y ∈ A) :
    L.time i x < L.time i y ↔ D.time i (f x) < D.time i (f y) := by
  simpa only [← not_le] using not_congr (h.le_time i y hy x hx)

theorem coherent_of_local {L : Diagram I X} (h : Local L Y J) : Coherent L := by
  classical
  have test (x y z : X) := h {x,y,z} (trio x y z)
  constructor
  · intro i
    constructor
    · intro x
      obtain ⟨D,f,m⟩ := test x x x
      exact (m.row i x (by simp) x (by simp)).mpr rfl
    · intro x y hr
      obtain ⟨D,f,m⟩ := test x y x
      exact (m.row i y (by simp) x (by simp)).mpr ((m.row i x (by simp) y (by simp)).mp hr).symm
    · intro x y z hxy hyz
      obtain ⟨D,f,m⟩ := test x y z
      exact (m.row i x (by simp) z (by simp)).mpr (((m.row i x (by simp) y (by simp)).mp hxy).trans
        ((m.row i y (by simp) z (by simp)).mp hyz))
  · intro i x y hr ht
    obtain ⟨D,f,m⟩ := test x y x
    apply m.inj (show x ∈ ({x,y,x} : Finset X) by simp) (show y ∈ ({x,y,x} : Finset X) by simp)
    exact D.time_inj i _ (m.valid x (by simp)) _ (m.valid y (by simp))
      ((m.row i x (by simp) y (by simp)).mp hr) (le_antisymm
        ((m.le_time i x (by simp) y (by simp)).mp ht.le) ((m.le_time i y (by simp) x (by simp)).mp ht.ge))
  · intro i x
    obtain ⟨D,f,m⟩ := test x (L.next i x) x
    exact (m.row i x (by simp) _ (by simp)).mpr (m.next i x (by simp) (by simp)).1
  · intro i x
    obtain ⟨D,f,m⟩ := test x (L.next i x) x
    exact (m.lt_time i (by simp) (by simp)).mpr (m.next i x (by simp) (by simp)).2.1
  · intro i x y hr ht
    obtain ⟨D,f,m⟩ := test x (L.next i x) y
    exact (m.le_time i _ (by simp) y (by simp)).mpr ((m.next i x (by simp) (by simp)).2.2
      _ (m.valid y (by simp)) ((m.row i x (by simp) y (by simp)).mp hr) ((m.lt_time i (by simp) (by simp)).mp ht))
  · intro i x
    obtain ⟨D,f,m⟩ := test x (L.prev i x) (L.next i (L.prev i x))
    apply m.inj (show L.next i (L.prev i x) ∈ ({x,L.prev i x,L.next i (L.prev i x)} : Finset X) by simp)
      (show x ∈ ({x,L.prev i x,L.next i (L.prev i x)} : Finset X) by simp)
    exact Source.Step.unique_next (m.valid _ (by simp)) (m.valid x (by simp))
      (m.next i _ (by simp) (by simp)) (m.prev i x (by simp) (by simp))
  · intro i x
    obtain ⟨D,f,m⟩ := test x (L.next i x) (L.prev i (L.next i x))
    apply m.inj (show L.prev i (L.next i x) ∈ ({x,L.next i x,L.prev i (L.next i x)} : Finset X) by simp)
      (show x ∈ ({x,L.next i x,L.prev i (L.next i x)} : Finset X) by simp)
    exact Source.Step.unique_prev (m.valid _ (by simp)) (m.valid x (by simp))
      (m.prev i _ (by simp) (by simp)) (m.next i x (by simp) (by simp))
  · intro i j hij x y hi hj
    obtain ⟨D,f,m⟩ := test x y x
    apply m.inj (show x ∈ ({x,y,x} : Finset X) by simp) (show y ∈ ({x,y,x} : Finset X) by simp)
    exact D.pair_inj i j hij _ (m.valid x (by simp)) _ (m.valid y (by simp))
      ((m.row i x (by simp) y (by simp)).mp hi) ((m.row j x (by simp) y (by simp)).mp hj)

namespace Coherent
variable {L : Diagram I X} (H : Coherent L)
include H

/-- A forward successor chain spans at least one integer time unit per link. -/
theorem clock_growth (i : I) (x : X) (n : ℕ) :
    L.time i x + n ≤ L.time i ((L.next i)^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := H.next_time i ((L.next i)^[n] x)
    omega

theorem iter_same (i : I) (x : X) (n : ℕ) : L.seen i x ((L.next i)^[n] x) := by
  induction n with
  | zero => exact (H.eqv i).refl x
  | succ n ih => rw [Function.iterate_succ_apply']; exact (H.eqv i).trans ih (H.next_same i _)

/-- Finite, short chain certificate between any two ordered observations of
one true row. The bound allows locating the endpoint by only finitely many
successor queries, without assuming a spatial bound on that chain. -/
theorem finite_chain {i : I} {x y : X} (hr : L.seen i x y) (ht : L.time i x ≤ L.time i y) :
    ∃ n ≤ (L.time i y - L.time i x).toNat, (L.next i)^[n] x = y := by
  have go (k : ℕ) : ∀ z, L.seen i z y → L.time i z ≤ L.time i y →
      (L.time i y - L.time i z).toNat ≤ k → ∃ n ≤ k, (L.next i)^[n] z = y := by
    induction k with
    | zero =>
      intro z hsz hcz hk
      exact ⟨0,le_rfl,H.time_inj i z y hsz (by omega)⟩
    | succ k ih =>
      intro z hsz hcz hk
      by_cases e : z = y
      · exact ⟨0,Nat.zero_le _,e⟩
      have hl : L.time i z < L.time i y := lt_of_le_of_ne hcz (fun eq => e (H.time_inj i z y hsz eq))
      have ha := H.next_time i z
      have hb := H.no_jump i z y hsz hl
      obtain ⟨n,hn,hen⟩ := ih (L.next i z) ((H.eqv i).trans ((H.eqv i).symm (H.next_same i z)) hsz)
        hb (by omega)
      exact ⟨n+1, Nat.succ_le_succ hn,(Function.iterate_succ_apply _ _ _).trans hen⟩
  exact go _ x hr ht le_rfl

/-- The compactly recorded same-row bit is exactly connectivity in the
limit row. No prelimit row splits into two disconnected visible IDs. -/
theorem seen_iff_chain (i : I) (x y : X) : L.seen i x y ↔
    (∃ n, (L.next i)^[n] x = y) ∨ ∃ n, (L.next i)^[n] y = x := by
  constructor
  · intro h
    rcases le_total (L.time i x) (L.time i y) with a|a
    · obtain ⟨n,_,e⟩ := H.finite_chain h a
      exact Or.inl ⟨n,e⟩
    · obtain ⟨n,_,e⟩ := H.finite_chain ((H.eqv i).symm h) a
      exact Or.inr ⟨n,e⟩
  · rintro (⟨n,rfl⟩ | ⟨n,rfl⟩)
    · exact H.iter_same i x n
    · exact (H.eqv i).symm (H.iter_same i y n)

/-- Label-valued two-sided links and the true row ID in each slot. -/
def perm (i : I) : Equiv.Perm X where
  toFun := L.next i
  invFun := L.prev i
  left_inv := H.prev_next i
  right_inv := H.next_prev i

def relSetoid (i : I) : Setoid X := ⟨L.seen i, H.eqv i⟩
abbrev Row (i : I) := Quotient (H.relSetoid i)

def row (i : I) (x : X) : H.Row i := Quotient.mk (H.relSetoid i) x

theorem row_eq_iff (i : I) (x y : X) : H.row i x = H.row i y ↔ L.seen i x y := Quotient.eq

/-- Pair injectivity is still true for the actual orbit labels, not merely
for the positions of endpoints where two links happen to be visible. -/
theorem pair_labels {i j : I} (hij : i ≠ j) :
    Function.Injective (fun x => (H.row i x, H.row j x)) := by
  intro x y eq
  exact H.pair_inj i j hij x y ((H.row_eq_iff i x y).mp (congrArg Prod.fst eq))
    ((H.row_eq_iff j x y).mp (congrArg Prod.snd eq))

end Coherent

/-- The integer clock alone cannot bound the spatial length of a missing
link. In a finite chart the required tail estimate instead charges long
links by their full lengths. -/
theorem long_count (A : Finset X) (length : X → ℕ) (K : ℕ) :
    K * (A.filter (fun x => K ≤ length x)).card ≤ ∑ x ∈ A, length x := by
  classical
  calc
    _ = ∑ _x ∈ A.filter (fun x => K ≤ length x), K := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ A.filter (fun x => K ≤ length x), length x := Finset.sum_le_sum (fun _ hx => (Finset.mem_filter.mp hx).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/- ## Compact test alphabet. Rows may be tested without any noncompact
`actual row ID` valued mark: just store a bit on every queried position pair.
A missing or infinite link is the all-false field of link bits; finiteness
of the links is a *separate* hypothesis, not assumed closed here. -/
namespace Codes

/-- A site carries an activity bit, and each ordered site pair carries per
slot three bits: same ID (0), next (1), previous (2). -/
abbrev Query (I X : Type*) := X ⊕ (Fin 3 × I × X × X)
abbrev Code (I X : Type*) := Query I X → Bool

def hot (c : Code I X) (x : X) := c (.inl x) = true
def hit (c : Code I X) (k : Fin 3) (i : I) (x y : X) := c (.inr (k,i,x,y)) = true

def queryMap {W : Type*} (f : W → X) : Query I W → Query I X
  | .inl x => .inl (f x)
  | .inr (k,i,x,y) => .inr (k,i,f x,f y)

def pull {W : Type*} (f : W → X) (c : Code I X) : Code I W := c ∘ queryMap f

theorem continuous_pull {W : Type*} (f : W → X) : Continuous (pull (I:=I) f) :=
  continuous_pi fun q => continuous_apply (queryMap f q)

/-- Atomic witness for realizability on the queried domain `W` (will be a
finite subset of the lattice). No constraint at all on negative link bits. -/
structure Model {W : Type*} (t : I → W → ℤ) (c : Code I W) (D : Source I Y J) (f : W → Y) : Prop where
  inj : Set.InjOn f {x | hot c x}
  valid : ∀ x, hot c x → f x ∈ D.events
  row : ∀ i x y, hot c x → hot c y → (hit c 0 i x y ↔ D.row i (f x) = D.row i (f y))
  le_time : ∀ i x y, hot c x → hot c y → (t i x ≤ t i y ↔ D.time i (f x) ≤ D.time i (f y))
  next : ∀ i x y, hot c x → hit c 1 i x y → hot c y ∧ D.Step i (f x) (f y)
  prev : ∀ i x y, hot c x → hit c 2 i x y → hot c y ∧ D.Step i (f y) (f x)

/-- A finite cylinder predicate: this pattern has some true source chart. -/
def Feasible (t : I → X → ℤ) (c : Code I X) (Y J : Type*) (A : Finset X) : Prop :=
  ∃ (D : Source I Y J) (f : A → Y), Model (fun i (a : A) => t i a.val) (pull Subtype.val c) D f

theorem isClopen_feasible [Finite I] (t : I → X → ℤ) (Y J : Type*) (A : Finset X) :
    IsClopen {c : Code I X | Feasible t c Y J A} := by
  let E : Set (Code I A) := {v | ∃ (D : Source I Y J) (f : A → Y), Model (fun i (a : A) => t i a.val) v D f}
  exact (isClopen_discrete E).preimage (continuous_pull Subtype.val)

/-- No spatial cutoff is placed on these targets. Finiteness of all row
link targets can be obtained from tightness estimates separately. -/
def Covered (c : Code I X) : Prop := ∀ i x, hot c x →
  (∃ y, hit c 1 i x y) ∧ ∃ y, hit c 2 i x y

def Legal (t : I → X → ℤ) (c : Code I X) (Y J : Type*) : Prop :=
  ∀ A : Finset X, A.card ≤ 3 → Feasible t c Y J A

private lemma target {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (i : I) (x y : X)
    (hx : hot c x) : (hit c 1 i x y → hot c y) ∧ (hit c 2 i x y → hot c y) := by
  classical
  let A : Finset X := {x,y,x}
  obtain ⟨D,f,m⟩ := H A (trio x y x)
  let a : A := ⟨x, by simp [A]⟩
  let b : A := ⟨y, by simp [A]⟩
  exact ⟨fun h => (m.next i a b hx h).1, fun h => (m.prev i a b hx h).1⟩

private theorem linked {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (B : Covered c)
    (i : I) (x : {a // hot c a}) : (∃ y : {a // hot c a}, hit c 1 i x y) ∧ ∃ y : {a // hot c a}, hit c 2 i x y := by
  obtain ⟨⟨s,hs⟩,⟨p,hp⟩⟩ := B i x x.2
  exact ⟨⟨⟨s,(target H i x s x.2).1 hs⟩,hs⟩,⟨⟨p,(target H i x p x.2).2 hp⟩,hp⟩⟩

/-- Decode a supplied compact relational code on its occupied subtype. -/
noncomputable def decode {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (B : Covered c) :
    Diagram I {a // hot c a} where
  time i x := t i x.val
  seen i x y := hit c 0 i x y
  next i x := (linked H B i x).1.choose
  prev i x := (linked H B i x).2.choose

/-- Atomic finite tests yield the local diagrams used in the integer-chain
induction. In particular they only need a three-site domain for any one test.
The full finite-ID type, if needed for field reconstruction, can of course
store tests on arbitrarily many sites in the same compact code. -/
theorem local_decode [Nonempty Y] {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (B : Covered c) :
    Local (decode H B) Y J := by
  classical
  intro V hV
  let A := V.map (Function.Embedding.subtype (hot c))
  have lift (x : {a // hot c a}) (hx : x ∈ V) : x.val ∈ A := Finset.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨D,f,m⟩ := H A (by simpa [A] using hV)
  let g (x : {a // hot c a}) : Y := if h : x.val ∈ A then f ⟨x.val,h⟩ else Classical.choice ‹Nonempty Y›
  have ga (x : {a // hot c a}) (hx : x ∈ V) : g x = f ⟨x.val,lift x hx⟩ := by simp [g,lift x hx]
  refine ⟨D,g,?_⟩
  constructor
  · intro x hx y hy e
    rw [ga x hx, ga y hy] at e
    exact Subtype.ext (congrArg (fun a : A => a.val) (m.inj (x₁:=⟨x.val,lift x hx⟩) (x₂:=⟨y.val,lift y hy⟩) x.2 y.2 e))
  · intro x hx; rw [ga x hx]; exact m.valid _ x.2
  · intro i x hx y hy; rw [ga x hx, ga y hy]; exact m.row i ⟨x.val,lift x hx⟩ ⟨y.val,lift y hy⟩ x.2 y.2
  · intro i x hx y hy; rw [ga x hx, ga y hy]; exact m.le_time i ⟨x.val,lift x hx⟩ ⟨y.val,lift y hy⟩ x.2 y.2
  · intro i x hx hy; rw [ga x hx, ga _ hy]
    exact (m.next i ⟨x.val,lift x hx⟩ ⟨_,lift _ hy⟩ x.2 (linked H B i x).1.choose_spec).2
  · intro i x hx hy; rw [ga x hx, ga _ hy]
    exact (m.prev i ⟨x.val,lift x hx⟩ ⟨_,lift _ hy⟩ x.2 (linked H B i x).2.choose_spec).2

theorem coherent_decode [Nonempty Y] {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (B : Covered c) :
    Coherent (decode H B) := coherent_of_local (local_decode H B)

/-- Countably many finite tests assemble almost surely. The discrete compact
code above makes each `Feasible` a clopen event in a rank rerooting law. -/
theorem ae_coherent {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [Countable X]
    [Nonempty Y] (t : I → X → ℤ) (c : Ω → Code I X)
    (H : ∀ A : Finset X, A.card ≤ 3 → ∀ᵐ ω ∂μ, Feasible t (c ω) Y J A)
    (B : ∀ᵐ ω ∂μ, Covered (c ω)) :
    ∀ᵐ ω ∂μ, ∃ (h : Legal t (c ω) Y J) (b : Covered (c ω)), Coherent (decode h b) := by
  have h : ∀ᵐ ω ∂μ, Legal t (c ω) Y J := by
    apply MeasureTheory.ae_all_iff.mpr
    intro A
    by_cases a : A.card ≤ 3
    · exact (H A a).mono fun _ hh _ => hh
    · exact Filter.Eventually.of_forall fun _ hh => (a hh).elim
  filter_upwards [h,B] with ω hh bb using ⟨hh,bb,coherent_decode hh bb⟩

private theorem unique_targets {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (i : I) (x y z : X)
    (hx : hot c x) : (hit c 1 i x y → hit c 1 i x z → y = z) ∧
        (hit c 2 i x y → hit c 2 i x z → y = z) := by
  classical
  let A : Finset X := {x,y,z}
  obtain ⟨D,f,m⟩ := H A (trio x y z)
  let a : A := ⟨x, by simp [A]⟩
  let b : A := ⟨y, by simp [A]⟩
  let e : A := ⟨z, by simp [A]⟩
  constructor
  · intro hb he
    obtain ⟨h₁,b₁⟩ := m.next i a b hx hb
    obtain ⟨h₂,b₂⟩ := m.next i a e hx he
    exact congrArg (fun v : A => v.val) (m.inj (x₁:=b) (x₂:=e) h₁ h₂ (b₁.unique_next (m.valid b h₁) (m.valid e h₂) b₂))
  · intro hb he
    obtain ⟨h₁,b₁⟩ := m.prev i a b hx hb
    obtain ⟨h₂,b₂⟩ := m.prev i a e hx he
    exact congrArg (fun v : A => v.val) (m.inj (x₁:=b) (x₂:=e) h₁ h₂ (b₁.unique_prev (m.valid b h₁) (m.valid e h₂) b₂))

/-- The graph of each decoded successor (resp. predecessor) is just one
observed bit on the legal covered configurations. Thus measurable statistics
do not depend on how the `choose` inside `decode` was performed. -/
theorem link_iff {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (B : Covered c) (i : I)
    (x : {a // hot c a}) (z : X) :
    (hit c 1 i x z ↔ z = ((decode H B).next i x).val) ∧
        (hit c 2 i x z ↔ z = ((decode H B).prev i x).val) := by
  have n := (linked H B i x).1.choose_spec
  have p := (linked H B i x).2.choose_spec
  exact ⟨⟨fun h => (unique_targets H i x z _ x.2).1 h n,fun h => h ▸ n⟩,
         ⟨fun h => (unique_targets H i x z _ x.2).2 h p,fun h => h ▸ p⟩⟩

/-- A shift-independent lookup on the ambient space. Enumerating sites
arbitrarily is harmless: on legal covered charts this always returns the
unique link target, hence commutes with any actual reroot relabeling. -/
private def targetPred (en : ℕ → X) (k : Fin 3) (i : I) (x : X) (c : Code I X) (n : ℕ) : Prop :=
  hit c k i x (en n) ∨ ¬∃ y, hit c k i x y

private theorem someIndex (en : ℕ → X) (onto : Function.Surjective en) (k : Fin 3) (i : I) (x : X) (c : Code I X) :
    ∃ n, targetPred en k i x c n := by
  by_cases h : ∃ y, hit c k i x y
  · obtain ⟨y,hy⟩ := h
    obtain ⟨n,rfl⟩ := onto y
    exact ⟨n,Or.inl hy⟩
  · exact ⟨0,Or.inr h⟩

noncomputable def lookup (en : ℕ → X) (onto : Function.Surjective en) (k : Fin 3) (i : I) (x : X) (c : Code I X) : X := by
  classical
  exact en (Nat.find (someIndex en onto k i x c))

/-- Measurable ambient row-link function, including impossible codes; its
value on empty sites is irrelevant. -/
theorem lookup_measurable [Countable X] [MeasurableSpace X] (en : ℕ → X) (onto : Function.Surjective en)
    (k : Fin 3) (i : I) (x : X) : Measurable (lookup en onto k i x) := by
  classical
  unfold lookup
  apply (measurable_of_countable en).comp
  apply measurable_find
  intro n
  have hm (y : X) : MeasurableSet {c : Code I X | hit c k i x y} := by
    change MeasurableSet ((fun c : Code I X => c (Sum.inr (k,i,x,y))) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply (Sum.inr (k,i,x,y) : Query I X) : Measurable (fun c : Code I X => c (.inr (k,i,x,y)))) (measurableSet_singleton true)
  have he : MeasurableSet {c : Code I X | ∃ y, hit c k i x y} := by
    simpa only [Set.ofPred_exists] using MeasurableSet.iUnion hm
  exact (hm (en n)).union he.compl

/-- The ambient measurable lookup recovers both decoded permutations on
each active site. -/
theorem lookup_decoded {t : I → X → ℤ} {c : Code I X} (H : Legal t c Y J) (B : Covered c)
    (en : ℕ → X) (onto : Function.Surjective en) (i : I) (x : {a // hot c a}) :
    lookup en onto 1 i x c = ((decode H B).next i x).val ∧
        lookup en onto 2 i x c = ((decode H B).prev i x).val := by
  classical
  have f (k : Fin 3) (h : ∃ y, hit c k i x y) : hit c k i x (lookup en onto k i x c) :=
    (Nat.find_spec (someIndex en onto k i x c)).resolve_right (not_not.mpr h)
  exact ⟨(link_iff H B i x _).1.mp (f 1 (B i x x.2).1), (link_iff H B i x _).2.mp (f 2 (B i x x.2).2)⟩

/- Pass both the finite tests and finiteness of link targets through an actual
weak limit. This separates the clopen step from the non-closed assertion
that a link is present SOMEWHERE in the unbounded plane. -/
section Weak
open Filter MeasureTheory Topology
open scoped ENNReal

private theorem bit_clopen (q : Query I X) : IsClopen {c : Code I X | c q = true} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply q)

def miss (i : I) (k : Fin 3) (x : X) (A : Finset X) : Set (Code I X) :=
  {c | hot c x ∧ ∀ y ∈ A, ¬ hit c k i x y}

theorem isClopen_miss (i : I) (k : Fin 3) (x : X) (A : Finset X) : IsClopen (miss i k x A) := by
  classical
  apply (bit_clopen (I:=I) (X:=X) (.inl x)).inter
  induction A using Finset.induction with
  | empty =>
    change IsClopen {c : Code I X | ∀ y ∈ (∅ : Finset X), ¬hit c k i x y}
    simp only [Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true]
    exact isClopen_univ
  | insert a s ha ih =>
    have e : {c : Code I X | ∀ y ∈ insert a s, ¬hit c k i x y} =
        {c : Code I X | c (.inr (k,i,x,a)) = true}ᶜ ∩ {c | ∀ y ∈ s, ¬hit c k i x y} := by
      ext c; simp [hit]
    rw [show (fun c : Code I X => ∀ y ∈ insert a s, ¬hit c k i x y) = _ from e]
    exact (bit_clopen (I:=I) (X:=X) (.inr (k,i,x,a))).compl.inter ih

/-- Weakly convergent ambient arrays with vanishing three-position test
failure and uniformly tight forward/backward target locations produce
coherent *full* row orbits almost surely. Boundary errors may tend to 0;
the finite arrays themselves need not satisfy the tests after periodizing. -/
theorem weak_decode {N : Type*} {l : Filter N} [l.NeBot] [Finite I] [Countable X] [Nonempty Y]
    (t : I → X → ℤ) (μn : N → ProbabilityMeasure (Code I X)) (μ : ProbabilityMeasure (Code I X))
    (lim : Tendsto μn l (𝓝 μ))
    (tests : ∀ A : Finset X, A.card ≤ 3 →
      Tendsto (fun n => (μn n : Measure (Code I X)) {c | ¬ Feasible t c Y J A}) l (𝓝 0))
    (tight : ∀ (i : I) (x : X) (k : Fin 3), k = 1 ∨ k = 2 → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ A : Finset X, ∀ᶠ n in l, (μn n : Measure (Code I X)) (miss i k x A) ≤ ε) :
    ∀ᵐ c ∂(μ : Measure (Code I X)), ∃ (h : Legal t c Y J) (b : Covered c), Coherent (decode h b) := by
  have prob {E : Set (Code I X)} (h : IsClopen E) :
      Tendsto (fun n => (μn n : Measure (Code I X)) E) l (𝓝 ((μ : Measure (Code I X)) E)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim (by simp [h.frontier_eq])
  apply ae_coherent t id
  · intro A hs
    rw [ae_iff]
    exact tendsto_nhds_unique (prob (isClopen_feasible t Y J A).compl) (tests A hs)
  · apply ae_all_iff.mpr; intro i
    apply ae_all_iff.mpr; intro x
    have link_ae (k : Fin 3) (hk : k = 1 ∨ k = 2) : ∀ᵐ c ∂(μ : Measure (Code I X)), hot c x → ∃ y, hit c k i x y := by
      rw [ae_iff]
      apply bot_unique
      apply le_of_forall_gt_imp_ge_of_dense
      intro ε he
      obtain ⟨A,hA⟩ := tight i x k hk ε he
      calc
        _ ≤ (μ : Measure (Code I X)) (miss i k x A) := by
          apply measure_mono
          intro c hb
          change ¬(hot c x → ∃ y, hit c k i x y) at hb
          push Not at hb
          exact ⟨hb.1,fun y _ => hb.2 y⟩
        _ ≤ ε := le_of_tendsto (prob (isClopen_miss i k x A)) hA
    filter_upwards [link_ae 1 (Or.inl rfl),link_ae 2 (Or.inr rfl)] with c hn hp
    exact fun hc => ⟨hn hc,hp hc⟩

end Weak
end Codes
end Erdos101.RankRows12
