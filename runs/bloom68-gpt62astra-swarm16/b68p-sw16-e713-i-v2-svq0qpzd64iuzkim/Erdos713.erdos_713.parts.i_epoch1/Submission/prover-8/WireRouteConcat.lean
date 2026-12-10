import Mathlib

/-!
# Clean sequential routes through finite stars

A layer is labelled by a function `S → W`. Cleanliness means injectivity on the
*whole* product of layer indices and slots. `Protected` is a local supplier: its
blockers need only be tested away from the two local endpoints and a private
footprint. The proof of `concat` reserves all footprints except the one being
used and charges only for boundedly many roles, never for the ambient label type.
-/

namespace Erdos713.WireRouteConcat

open scoped Classical

variable {S : Type*} {W : Type*}

/-- A directed, globally label-injective `n`-step route with prescribed endpoints. -/
structure Route (T : (S → W) → (S → W) → Prop) (n : ℕ) (a b : S → W) where
  state : Fin (n + 1) → S → W
  first : state 0 = a
  last : state (Fin.last n) = b
  step : ∀ i : Fin n, T (state i.castSucc) (state i.succ)
  inj : Function.Injective (fun p : Fin (n + 1) × S => state p.1 p.2)

variable {T P : (S → W) → (S → W) → Prop} {a b c : S → W} {m n r : ℕ}

/-- Only strict internal layers must avoid `B`; either endpoint may meet `B`. -/
def Route.Avoids (R : Route T n a b) (B : Finset W) : Prop :=
  ∀ i : Fin (n + 1), 0 < i.val → i.val < n → ∀ s, R.state i s ∉ B

namespace Route

theorem Avoids.mono {R : Route T n a b} {B D : Finset W} (h : R.Avoids D) (sub : B ⊆ D) :
    R.Avoids B := fun i hi hj s hs => h i hi hj s (sub hs)

theorem eq_coords (R : Route T n a b) {i j : Fin (n + 1)} {s t : S}
    (e : R.state i s = R.state j t) : i = j ∧ s = t :=
  Prod.mk.inj (R.inj (a₁ := (i, s)) (a₂ := (j, t)) e)

theorem state_injective (R : Route T n a b) (i : Fin (n + 1)) : Function.Injective (R.state i) :=
  fun _ _ e => (R.eq_coords e).2

theorem first_injective (R : Route T n a b) : Function.Injective a :=
  R.first ▸ R.state_injective 0

theorem last_injective (R : Route T n a b) : Function.Injective b :=
  R.last ▸ R.state_injective (Fin.last n)

/-- The zero-step route uses its one layer exactly once. -/
def zero (T : (S → W) → (S → W) → Prop) (a : S → W) (h : Function.Injective a) :
    Route T 0 a a where
  state _ := a
  first := rfl
  last := rfl
  step := Fin.elim0
  inj := fun ⟨i, _⟩ ⟨j, _⟩ e => Prod.ext (Fin.ext (by omega)) (h e)

/-- A single edge whose two layers are injective and mutually disjoint. -/
def one (hab : T a b) (ha : Function.Injective a) (hb : Function.Injective b)
    (apart : ∀ s t, a s ≠ b t) : Route T 1 a b where
  state := Fin.cases a (fun _ => b)
  first := rfl
  last := rfl
  step := fun i => by fin_cases i; exact hab
  inj := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    fin_cases i <;> fin_cases j
    · exact Prod.ext rfl (ha h)
    · exact (apart s t h).elim
    · exact (apart t s h.symm).elim
    · exact Prod.ext rfl (hb h)

/-- Forget the last edge (and its final layer). -/
def init (R : Route T (n + 1) a b) : Route T n a (R.state (Fin.last n).castSucc) where
  state i := R.state i.castSucc
  first := R.first
  last := rfl
  step i := R.step i.castSucc
  inj := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    obtain ⟨h, rfl⟩ := R.eq_coords (i := i.castSucc) (j := j.castSucc) e
    exact Prod.ext (Fin.castSucc_inj.mp h) rfl

/-- Change the transition predicate, leaving the labelled route unchanged. -/
def mapStep (R : Route T n a b) (f : ∀ ⦃x y⦄, T x y → P x y) : Route P n a b where
  state := R.state
  first := R.first
  last := R.last
  step i := f (R.step i)
  inj := R.inj

/-- Reverse a route, possibly converting its oriented step predicate at the same time. -/
def reverseTo (R : Route T n a b) (f : ∀ ⦃x y⦄, T x y → P y x) : Route P n b a where
  state i := R.state i.rev
  first := by simpa using R.last
  last := by simpa using R.first
  step i := by simpa only [Fin.rev_succ, Fin.rev_castSucc] using f (R.step i.rev)
  inj := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    obtain ⟨h, rfl⟩ := R.eq_coords (i := i.rev) (j := j.rev) e
    exact Prod.ext (Fin.rev_injective h) rfl

theorem Avoids.reverseTo {R : Route T n a b} {B : Finset W} (h : R.Avoids B)
    (f : ∀ ⦃x y⦄, T x y → P y x) : (R.reverseTo f).Avoids B := by
  intro i hi hj s
  have := Fin.rev_add_cast i
  exact h i.rev (by omega) (by omega) s

/-- Reverse for an ordinary symmetric transition relation. -/
def reverse (R : Route T n a b) (sym : Std.Symm T) : Route T n b a :=
  R.reverseTo (fun _ _ h => sym.symm _ _ h)

theorem Avoids.reverse {R : Route T n a b} {B : Finset W} (h : R.Avoids B) (sym : Std.Symm T) :
    (R.reverse sym).Avoids B := h.reverseTo _

end Route

/-- The labels of a single state. There is no finiteness assumption on `W`. -/
noncomputable def labels [Fintype S] (a : S → W) : Finset W := Finset.univ.image a

@[simp] theorem mem_labels [Fintype S] {x : W} : x ∈ labels a ↔ ∃ s, a s = x := by
  simp [labels]

theorem label_mem [Fintype S] (a : S → W) (s : S) : a s ∈ labels a := mem_labels.mpr ⟨s, rfl⟩

theorem card_labels_le [Fintype S] (a : S → W) : (labels a).card ≤ Fintype.card S := by
  simpa [labels] using (Finset.card_image_le (s := Finset.univ) (f := a))

/-- All endpoint labels; equality or disjointness of the two sets is not presumed. -/
noncomputable def ends [Fintype S] (a b : S → W) : Finset W := labels a ∪ labels b

@[simp] theorem mem_ends [Fintype S] {x : W} : x ∈ ends a b ↔ x ∈ labels a ∨ x ∈ labels b :=
  Finset.mem_union

@[simp] theorem disjoint_ends_left [Fintype S] {D : Finset W} :
    Disjoint (ends a b) D ↔ Disjoint (labels a) D ∧ Disjoint (labels b) D :=
  Finset.disjoint_union_left

@[simp] theorem disjoint_ends_right [Fintype S] {D : Finset W} :
    Disjoint D (ends a b) ↔ Disjoint D (labels a) ∧ Disjoint D (labels b) :=
  Finset.disjoint_union_right

theorem card_ends_le [Fintype S] (a b : S → W) : (ends a b).card ≤ Fintype.card S + Fintype.card S :=
  (Finset.card_union_le ..).trans (Nat.add_le_add (card_labels_le _) (card_labels_le _))

namespace Route

variable [Fintype S]

theorem disjoint_states (R : Route T n a b) {i j : Fin (n + 1)} (h : i ≠ j) :
    Disjoint (labels (R.state i)) (labels (R.state j)) := by
  refine Finset.disjoint_left.mpr fun x h₁ h₂ => ?_
  obtain ⟨s, rfl⟩ := mem_labels.mp h₁
  obtain ⟨t, ht⟩ := mem_labels.mp h₂
  exact h (R.eq_coords ht.symm).1

/-- Build a clean skeleton from individual slot injections and disjoint layer label sets. -/
def ofLayers (T : (S → W) → (S → W) → Prop) (u : Fin (n + 1) → S → W)
    (step : ∀ i : Fin n, T (u i.castSucc) (u i.succ)) (hinj : ∀ i, Function.Injective (u i))
    (sep : Pairwise (fun i j => Disjoint (labels (u i)) (labels (u j)))) :
    Route T n (u 0) (u (Fin.last n)) where
  state := u
  first := rfl
  last := rfl
  step := step
  inj := by
    rintro ⟨i, s⟩ ⟨j, t⟩ e
    change u i s = u j t at e
    by_cases hij : i = j
    · subst j
      exact Prod.ext rfl (hinj i e)
    · exact (Finset.disjoint_left.mp (sep hij) (label_mem (u i) s) (e ▸ label_mem (u j) t)).elim

theorem internal_not_mem_ends (R : Route T n a b) (i : Fin (n + 1))
    (hi : 0 < i.val) (hj : i.val < n) (s : S) : R.state i s ∉ ends a b := by
  intro hx
  rcases Finset.mem_union.mp hx with h | h
  · have hd := R.disjoint_states (i := i) (j := 0) (fun e => hi.ne' (congrArg Fin.val e))
    rw [R.first] at hd
    exact Finset.disjoint_left.mp hd (label_mem _ s) h
  · have hd := R.disjoint_states (i := i) (j := Fin.last n) (by
      intro e; have := congrArg Fin.val e; simp at this; omega)
    rw [R.last] at hd
    exact Finset.disjoint_left.mp hd (label_mem _ s) h

/-- The bounded set of *all* labels used by a route, including endpoints. -/
noncomputable def used (R : Route T n a b) : Finset W :=
  Finset.univ.image (fun p : Fin (n + 1) × S => R.state p.1 p.2)

@[simp] theorem mem_used {R : Route T n a b} {x : W} :
    x ∈ R.used ↔ ∃ i s, R.state i s = x := by simp [used]

theorem state_mem_used (R : Route T n a b) (i : Fin (n + 1)) (s : S) : R.state i s ∈ R.used :=
  mem_used.mpr ⟨i, s, rfl⟩

theorem card_used_le (R : Route T n a b) : R.used.card ≤ (n + 1) * Fintype.card S := by
  simpa [used] using (Finset.card_image_le (s := Finset.univ)
    (f := fun p : Fin (n + 1) × S => R.state p.1 p.2))

/-- Check endpoint layers separately to promote internal avoidance to disjointness of all labels. -/
theorem disjoint_used {R : Route T n a b} {D : Finset W} (hi : R.Avoids D)
    (ha : Disjoint (labels a) D) (hb : Disjoint (labels b) D) : Disjoint R.used D := by
  refine Finset.disjoint_left.mpr fun x hx hD => ?_
  obtain ⟨i, s, rfl⟩ := mem_used.mp hx
  by_cases h₀ : i.val = 0
  · rw [show i = 0 from Fin.ext h₀, R.first] at hD
    exact Finset.disjoint_left.mp ha (label_mem _ s) hD
  by_cases hₙ : i.val = n
  · rw [show i = Fin.last n from Fin.ext hₙ, R.last] at hD
    exact Finset.disjoint_left.mp hb (label_mem _ s) hD
  exact hi i (by omega) (by omega) s hD

end Route

/-- Robustness against all blockers of size at most `K` *outside* the local endpoints and `F`.
`F` can be used by the route, for instance as a prescribed penultimate layer. -/
def Protected [Fintype S] (T : (S → W) → (S → W) → Prop) (m K : ℕ) (a b : S → W)
    (F : Finset W) : Prop :=
  ∀ B : Finset W, B.card ≤ K → Disjoint B (ends a b ∪ F) → ∃ R : Route T m a b, R.Avoids B

/-- An unpinned private route supplier. -/
abbrev Private [Fintype S] (T : (S → W) → (S → W) → Prop) (m K : ℕ) (a b : S → W) :=
  Protected T m K a b ∅

namespace Protected

variable [Fintype S] {F B : Finset W} {K K' : ℕ}

theorem mono (h : Protected T m K a b F) (hK : K' ≤ K) : Protected T m K' a b F :=
  fun B' hc => h B' (hc.trans hK)

/-- Endpoint intersections in the requested blockers are harmless by the route's own injectivity. -/
theorem pick (h : Protected T m K a b F) (hB : B.card ≤ K) (hF : Disjoint B F) :
    ∃ R : Route T m a b, R.Avoids B := by
  have sub : B \ ends a b ⊆ B := Finset.sdiff_subset
  obtain ⟨R, hR⟩ := h (B \ ends a b) ((Finset.card_le_card sub).trans hB) (by
    refine Finset.disjoint_left.mpr fun x hx hs => ?_
    rcases Finset.mem_sdiff.mp hx with ⟨hxB, hn⟩
    exact (Finset.mem_union.mp hs).elim hn (Finset.disjoint_left.mp hF hxB))
  exact ⟨R, fun i hi hj s hs => hR i hi hj s
    (Finset.mem_sdiff.mpr ⟨hs, R.internal_not_mem_ends i hi hj s⟩)⟩

/-- Endpoint-free formulation, convenient when producing or consuming a supplier in a
concrete label type. Its interface involves no union or decidable equality instance. -/
theorem iff_pick : Protected T m K a b F ↔
    ∀ D : Finset W, D.card ≤ K → Disjoint D F → ∃ R : Route T m a b, R.Avoids D :=
  ⟨fun h _ hD hF => h.pick hD hF, fun h D hD hd => h D hD (Finset.disjoint_union_right.mp hd).2⟩

/-- Reverse an individual supplier, including when forward and backward predicates have
separate types. No symmetry instance is needed in this version. -/
theorem reverseTo (h : Protected T m K a b F) (f : ∀ ⦃x y⦄, T x y → P y x) :
    Protected P m K b a F := by
  intro B' hc hd
  obtain ⟨R, hR⟩ := h.pick hc ((Finset.disjoint_union_right.mp hd).2)
  exact ⟨R.reverseTo f, hR.reverseTo f⟩

/-- Reverse an individual atom without changing its protected footprint or capacity. -/
theorem reverse (h : Protected T m K a b F) (sym : Std.Symm T) : Protected T m K b a F :=
  h.reverseTo (fun _ _ e => sym.symm _ _ e)

/-- Each edge can be presented independently in either orientation. -/
theorem orient (sym : Std.Symm T) (h : Protected T m K a b F ∨ Protected T m K b a F) :
    Protected T m K a b F := h.elim id (fun e => e.reverse sym)

/-- A single actual route is robust if its fixed footprint already contains all internal labels. -/
theorem of_route (R : Route T m a b)
    (inside : ∀ i : Fin (m + 1), 0 < i.val → i.val < m → ∀ s, R.state i s ∈ F) :
    Protected T m K a b F := by
  intro D _ hd
  exact ⟨R, fun i hi hj s hD => Finset.disjoint_left.mp hd hD
    (Finset.mem_union_right _ (inside i hi hj s))⟩

end Protected

namespace Route

section Splice

variable (L : Route T m a b) (R : Route T n b c)

private def spliceState (i : Fin (m + n + 1)) : S → W :=
  if h : i.val ≤ m then L.state ⟨i.val, by omega⟩ else R.state ⟨i.val - m, by omega⟩

private theorem splice_left (k : Fin (m + n + 1)) (i : Fin (m + 1)) (hi : k.val = i.val) :
    spliceState L R k = L.state i := by
  simp only [spliceState, dif_pos (show k.val ≤ m by omega)]
  exact congrArg L.state (Fin.ext hi)

private theorem splice_right (k : Fin (m + n + 1)) (j : Fin (n + 1)) (hj : k.val = m + j.val) :
    spliceState L R k = R.state j := by
  by_cases h : j.val = 0
  · rw [splice_left L R k (Fin.last m) (by simp [hj, h]), L.last,
      show j = 0 from Fin.ext h, R.first]
  · simp only [spliceState, dif_neg (show ¬k.val ≤ m by omega)]
    exact congrArg R.state (Fin.ext (by simp [hj]))

private theorem splice_step (i : Fin (m + n)) :
    T (spliceState L R i.castSucc) (spliceState L R i.succ) := by
  by_cases hi : i.val < m
  · let j : Fin m := ⟨_, hi⟩
    rw [splice_left L R _ j.castSucc rfl, splice_left L R _ j.succ rfl]
    exact L.step j
  · let j : Fin n := ⟨i.val - m, by omega⟩
    rw [splice_right L R _ j.castSucc (by dsimp [j]; omega),
      splice_right L R _ j.succ (by dsimp [j]; omega)]
    exact R.step j

/-- Seam condition: each layer *after* the first layer on the right is new
relative to every layer on the left. No other overlap is allowed. -/
def FreshAfter : Prop :=
  ∀ (i : Fin (m + 1)) (j : Fin (n + 1)), 0 < j.val → ∀ s t, L.state i s ≠ R.state j t

private theorem splice_inj (h : L.FreshAfter R) :
    Function.Injective (fun p : Fin (m + n + 1) × S => spliceState L R p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ e
  change spliceState L R i s = spliceState L R j t at e
  by_cases hi : i.val ≤ m <;> by_cases hj : j.val ≤ m
  · rw [splice_left L R i ⟨i.val, by omega⟩ rfl, splice_left L R j ⟨j.val, by omega⟩ rfl] at e
    obtain ⟨hij, hst⟩ := L.eq_coords e
    exact Prod.ext (Fin.ext (congrArg (Fin.val (n := m + 1)) hij)) hst
  · let j' : Fin (n + 1) := ⟨j.val - m, by omega⟩
    rw [splice_left L R i ⟨i.val, by omega⟩ rfl, splice_right L R j j' (by dsimp [j']; omega)] at e
    exact (h _ j' (by dsimp [j']; omega) _ _ e).elim
  · let i' : Fin (n + 1) := ⟨i.val - m, by omega⟩
    rw [splice_right L R i i' (by dsimp [i']; omega), splice_left L R j ⟨j.val, by omega⟩ rfl] at e
    exact (h _ i' (by dsimp [i']; omega) _ _ e.symm).elim
  · let i' : Fin (n + 1) := ⟨i.val - m, by omega⟩
    let j' : Fin (n + 1) := ⟨j.val - m, by omega⟩
    rw [splice_right L R i i' (by dsimp [i']; omega), splice_right L R j j' (by dsimp [j']; omega)] at e
    obtain ⟨hij, hst⟩ := R.eq_coords e
    have hv : i.val - m = j.val - m := congrArg Fin.val hij
    exact Prod.ext (Fin.ext (show i.val = j.val by omega)) hst

/-- Glue two routes, consuming the common layer only once. -/
def append (h : L.FreshAfter R) : Route T (m + n) a c where
  state := spliceState L R
  first := (splice_left L R 0 0 rfl).trans L.first
  last := (splice_right L R _ (Fin.last n) rfl).trans R.last
  step := splice_step L R
  inj := splice_inj L R h

theorem append_left (h : L.FreshAfter R) (k : Fin (m + n + 1)) (i : Fin (m + 1))
    (hi : k.val = i.val) : (L.append R h).state k = L.state i := splice_left L R k i hi

theorem append_right (h : L.FreshAfter R) (k : Fin (m + n + 1)) (j : Fin (n + 1))
    (hj : k.val = m + j.val) : (L.append R h).state k = R.state j := splice_right L R k j hj

/-- The common layer needs to avoid `B` only when it really becomes internal. -/
theorem append_avoids (h : L.FreshAfter R) {B : Finset W} (hL : L.Avoids B) (hR : R.Avoids B)
    (seam : 0 < m → 0 < n → ∀ s, b s ∉ B) : (L.append R h).Avoids B := by
  intro i hi hj s
  rcases lt_trichotomy i.val m with hl | hm | hr
  · rw [L.append_left R h i ⟨i.val, by omega⟩ rfl]
    exact hL _ hi hl s
  · rw [L.append_left R h i (Fin.last m) hm, L.last]
    exact seam (by omega) (by omega) s
  · let j : Fin (n + 1) := ⟨i.val - m, by omega⟩
    rw [L.append_right R h i j (by dsimp [j]; omega)]
    exact hR j (by dsimp [j]; omega) (by dsimp [j]; omega) s

end Splice

private theorem freshAfter_one (L : Route T m a c) (E : Route T 1 c b)
    (fresh : ∀ i s t, L.state i s ≠ b t) : L.FreshAfter E := by
  intro i j hj s t
  rw [show j = Fin.last 1 from Fin.ext (show j.val = 1 by omega), E.last]
  exact fresh i s t

/-- Append just one transition with a fresh final layer. -/
def snoc (L : Route T m a c) (step : T c b) (hb : Function.Injective b)
    (fresh : ∀ i s t, L.state i s ≠ b t) : Route T (m + 1) a b := by
  have sep : ∀ s t, c s ≠ b t := by simpa only [L.last] using fresh (Fin.last m)
  let E := Route.one step L.last_injective hb sep
  exact L.append E (freshAfter_one L E fresh)

@[simp] theorem snoc_castSucc (L : Route T m a c) (step : T c b) (hb : Function.Injective b)
    (fresh : ∀ i s t, L.state i s ≠ b t) (i : Fin (m + 1)) :
    (L.snoc step hb fresh).state i.castSucc = L.state i := L.append_left _ (freshAfter_one L _ fresh) _ i rfl

theorem snoc_avoids (L : Route T m a c) (step : T c b) (hb : Function.Injective b)
    (fresh : ∀ i s t, L.state i s ≠ b t) {B : Finset W} (hL : L.Avoids B)
    (seam : 0 < m → ∀ s, c s ∉ B) : (L.snoc step hb fresh).Avoids B := by
  apply L.append_avoids _ (freshAfter_one L _ fresh)
  · exact hL
  · intro i hi hj; omega
  · exact fun h _ => seam h

end Route

namespace Protected

variable [Fintype S] {K : ℕ} {F B : Finset W}

/-- Explicit last transition, with two refinements useful for a partial last interface:
(1) the penultimate state really is `c`; (2) all preceding steps still satisfy the
original `T`, even when the output relation `P` admits additional terminal transitions. -/
theorem snoc_lastWith (h : Protected T m (K + Fintype.card S) a c F)
    (incl : ∀ ⦃x y⦄, T x y → P x y) (step : P c b) (hb : Function.Injective b)
    (apart : Disjoint (labels b) (ends a c)) (hbF : Disjoint (labels b) F)
    (hB : B.card ≤ K) (hBF : Disjoint B F) (hBc : Disjoint B (labels c)) :
    ∃ R : Route P (m + 1) a b, R.Avoids B ∧ R.state (Fin.last m).castSucc = c ∧
      ∀ i : Fin m, T (R.state i.castSucc.castSucc) (R.state i.succ.castSucc) := by
  obtain ⟨L, hL⟩ := h.pick
    ((Finset.card_union_le B (labels b)).trans (Nat.add_le_add hB (card_labels_le b)))
    (Finset.disjoint_union_left.mpr ⟨hBF, hbF⟩)
  obtain ⟨hba, hbc⟩ := Finset.disjoint_union_right.mp apart
  have noB := L.disjoint_used (hL.mono Finset.subset_union_right) hba.symm hbc.symm
  let L' := L.mapStep incl
  have fresh (i : Fin (m + 1)) (s t : S) : L'.state i s ≠ b t := fun e =>
    Finset.disjoint_left.mp noB (L.state_mem_used i s) (e ▸ label_mem b t)
  refine ⟨L'.snoc step hb fresh, L'.snoc_avoids step hb fresh (hL.mono Finset.subset_union_left)
    (fun _ s => Finset.disjoint_left.mp hBc.symm (label_mem c s)), ?_, ?_⟩
  · exact (L'.snoc_castSucc step hb fresh _).trans L.last
  · intro i
    simpa only [Route.snoc_castSucc] using (show T (L'.state i.castSucc) (L'.state i.succ) from L.step i)

/-- The common unpinned case of `snoc_lastWith`. Only one extra layer of blocker capacity
is needed to reserve `b`. `B` may contain original endpoint labels. -/
theorem snoc_last (h : Private T m (K + Fintype.card S) a c) (step : T c b)
    (hb : Function.Injective b) (apart : Disjoint (labels b) (ends a c))
    (hB : B.card ≤ K) (hfree : Disjoint B (labels c)) :
    ∃ R : Route T (m + 1) a b, R.Avoids B ∧ R.state (Fin.last m).castSucc = c := by
  obtain ⟨R, hR, he, _⟩ := h.snoc_lastWith (fun _ _ e => e) step hb apart (by simp) hB (by simp) hfree
  exact ⟨R, hR, he⟩

/-- Convert a private leg and an actual last edge into a macro with a protected
penultimate star. This is suitable for use as a `leg` in `concat`. -/
theorem snoc (h : Private T m (K + Fintype.card S) a c) (step : T c b)
    (hb : Function.Injective b) (apart : Disjoint (labels b) (ends a c)) :
    Protected T (m + 1) K a b (labels c) := by
  intro D hD hdis
  obtain ⟨R, hR, _⟩ := h.snoc_last step hb apart hD (Finset.disjoint_union_right.mp hdis).2
  exact ⟨R, hR⟩

/-- A direct transition with clean endpoints is already private at every capacity. -/
theorem one (step : T a b) (ha : Function.Injective a) (hb : Function.Injective b)
    (apart : Disjoint (labels a) (labels b)) : Private T 1 K a b := by
  let R := Route.one step ha hb (fun s t e =>
    Finset.disjoint_left.mp apart (label_mem _ s) (e ▸ label_mem b t))
  exact of_route R (by intro i hi hj; omega)

/-- A fixed clean double step is available against any blockers outside its middle star
and endpoints; it does not need any robust rerouting hypothesis. -/
theorem two (ac : T a c) (cb : T c b) (ha : Function.Injective a) (hc : Function.Injective c)
    (hb : Function.Injective b) (sep : Disjoint (labels a) (labels c))
    (apart : Disjoint (labels b) (ends a c)) : Protected T 2 K a b (labels c) :=
  (one ac ha hc sep).snoc cb hb apart

end Protected

/-- A uniform sufficient capacity for each local supplier. The four charges are for outside
blockers, skeleton layers, footprints, and a previously chosen fine route, respectively. -/
def budget (S : Type*) [Fintype S] (m r outside footCap : ℕ) : ℕ :=
  outside + (r + 1) * Fintype.card S + r * footCap + (m * r + 1) * Fintype.card S

private theorem budget_prefix (S : Type*) [Fintype S] (m r K f : ℕ) :
    budget S m r (K + Fintype.card S + f) f ≤ budget S m (r + 1) K f := by
  simp only [budget, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem budget_last (S : Type*) [Fintype S] (m r K f : ℕ) :
    K + (m * r + 1) * Fintype.card S + r * f ≤ budget S m (r + 1) K f := by
  simp only [budget, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The fine-layer index corresponding to a macro layer. -/
def scaleIndex (m : ℕ) {r : ℕ} (i : Fin (r + 1)) : Fin (m * r + 1) :=
  ⟨m * i.val, Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt))⟩

section Concat

variable [Fintype S] {outside footCap : ℕ}

/-- A protected footprint can occur only strictly inside its own leg, even if its owner
ends up using just a subset of that footprint. -/
def Route.FootOwned (R : Route T (m * r) a b) (foot : Fin r → Finset W) : Prop :=
  ∀ (i : Fin r) (k : Fin (m * r + 1)) s, R.state k s ∈ foot i →
    m * i.val < k.val ∧ k.val < m * (i.val + 1)

/-- Replace each macro edge of a clean skeleton by a private `m`-step leg. Only the
interiors need avoid `B`. Every macro layer is retained at its exact multiple of `m`.
The footprint of a macro edge is reserved from *all other* legs but not from that leg.
There is no regularity, symmetry, positivity, or finiteness-of-`W` hypothesis. -/
theorem concat_reserved (sk : Route P r a b) (foot : Fin r → Finset W) (B : Finset W)
    (hB : B.card ≤ outside) (hsk : sk.Avoids B) (hcap : ∀ i, (foot i).card ≤ footCap)
    (hpair : Pairwise (fun i j => Disjoint (foot i) (foot j)))
    (hstate : ∀ i j, Disjoint (foot i) (labels (sk.state j)))
    (hblock : ∀ i, Disjoint (foot i) B)
    (leg : ∀ i : Fin r, Protected T m (budget S m r outside footCap)
      (sk.state i.castSucc) (sk.state i.succ) (foot i)) :
    ∃ R : Route T (m * r) a b, R.Avoids B ∧ (∀ i, R.state (scaleIndex m i) = sk.state i) ∧
      R.FootOwned foot := by
  induction r generalizing b outside B with
  | zero =>
    have hab : a = b := sk.first.symm.trans sk.last
    subst b
    refine ⟨Route.zero T a sk.first_injective, ?_, ?_, fun i => i.elim0⟩
    · intro i hi hj; omega
    · intro i
      have h₀ : i = 0 := Fin.ext (show i.val = 0 by omega)
      subst i
      exact sk.first.symm
  | succ r ih =>
    -- Reserve the final endpoint and final footprint when recursively realizing the prefix.
    let F := foot (Fin.last r)
    let reserved := labels b ∪ F
    let D := B ∪ reserved
    have hD : D.card ≤ outside + Fintype.card S + footCap := by
      have h₁ := Finset.card_union_le B reserved
      have h₂ := Finset.card_union_le (labels b) F
      have h₃ := card_labels_le b
      have h₄ := hcap (Fin.last r)
      dsimp only [D, reserved, F] at *
      omega
    have earlier (i : Fin (r + 1)) : Disjoint (labels (sk.state i.castSucc)) reserved := by
      have hh := sk.disjoint_states (Fin.castSucc_ne_last i)
      rw [sk.last] at hh
      exact Finset.disjoint_union_right.mpr ⟨hh, (hstate (Fin.last r) i.castSucc).symm⟩
    have preAvoid : sk.init.Avoids D := by
      intro i hi hj s hs
      rcases Finset.mem_union.mp hs with h | h
      · exact hsk i.castSucc hi (by change i.val < r + 1; omega) s h
      · exact Finset.disjoint_left.mp (earlier i) (label_mem _ s) h
    have preBlock (i : Fin r) : Disjoint (foot i.castSucc) D := by
      have hb := hstate i.castSucc (Fin.last (r + 1))
      rw [sk.last] at hb
      exact Finset.disjoint_union_right.mpr ⟨hblock _,
        Finset.disjoint_union_right.mpr ⟨hb, hpair (Fin.castSucc_ne_last i)⟩⟩
    obtain ⟨L, hL, traceL, ownedL⟩ := ih sk.init (fun i => foot i.castSucc) D hD preAvoid
      (fun i => hcap i.castSucc) (fun _ _ hh => hpair (fun e => hh (Fin.castSucc_inj.mp e)))
      (fun i j => hstate i.castSucc j.castSucc) preBlock
      (fun i => (leg i.castSucc).mono (budget_prefix S m r outside footCap))
    have allL : Disjoint L.used reserved := L.disjoint_used (hL.mono Finset.subset_union_right)
      (by simpa only [Fin.castSucc_zero, sk.first] using earlier 0) (earlier (Fin.last r))
    obtain ⟨lastFresh, footFresh⟩ := Finset.disjoint_union_right.mp allL
    -- Reserve even the unused parts of earlier footprints when choosing the final leg.
    let past := Finset.univ.biUnion (fun i : Fin r => foot i.castSucc)
    have pastCap : past.card ≤ r * footCap := by
      simpa [past] using Finset.card_biUnion_le_card_mul Finset.univ
        (fun i : Fin r => foot i.castSucc) footCap (fun i _ => hcap i.castSucc)
    have pastFresh : Disjoint past F :=
      (Finset.disjoint_biUnion_left ..).mpr fun i _ => hpair (Fin.castSucc_ne_last i)
    let D' := (B ∪ L.used) ∪ past
    have saveB : B ⊆ D' := Finset.subset_union_left.trans Finset.subset_union_left
    have saveL : L.used ⊆ D' := Finset.subset_union_right.trans Finset.subset_union_left
    have hsize : D'.card ≤ budget S m (r + 1) outside footCap :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hB L.card_used_le)) pastCap).trans (budget_last S m r outside footCap))
    have thisLeg := leg (Fin.last r)
    rw [Fin.succ_last, sk.last] at thisLeg
    obtain ⟨R, hR⟩ := thisLeg.pick hsize (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨(hblock (Fin.last r)).symm, footFresh⟩, pastFresh⟩)
    have ownedR (z : Fin r) : Disjoint R.used (foot z.castSucc) := by
      have hz : foot z.castSucc ⊆ past := Finset.subset_biUnion_of_mem (fun i : Fin r => foot i.castSucc) (Finset.mem_univ z)
      exact R.disjoint_used (hR.mono (hz.trans Finset.subset_union_right))
        (hstate _ _).symm (by simpa only [sk.last] using (hstate z.castSucc (Fin.last (r + 1))).symm)
    have fresh : L.FreshAfter R := by
      intro i j hj s t e
      by_cases hlast : j.val = m
      · rw [show j = Fin.last m from Fin.ext hlast, R.last] at e
        exact Finset.disjoint_left.mp lastFresh (L.state_mem_used i s) (e ▸ label_mem b t)
      · exact hR j hj (by omega) t (saveL (e ▸ L.state_mem_used i s))
    refine ⟨L.append R fresh, L.append_avoids R fresh (hL.mono Finset.subset_union_left)
      (hR.mono saveB) (fun hm _ s => ?_), ?_, ?_⟩
    · exact hsk (Fin.last r).castSucc (Nat.pos_of_mul_pos_left hm) (Nat.lt_succ_self r) s
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (L.append_right R fresh (scaleIndex m (Fin.last (r + 1))) (Fin.last m) rfl).trans
          (R.last.trans sk.last.symm)
      · exact (L.append_left R fresh (scaleIndex m j.castSucc) (scaleIndex m j) rfl).trans (traceL j)

    · intro i
      refine Fin.lastCases ?_ (fun z => ?_) i
      · intro k s hk
        have hstart : m * r < k.val := by
          by_contra! hle
          let j : Fin (m * r + 1) := ⟨k.val, by omega⟩
          rw [L.append_left R fresh k j rfl] at hk
          exact Finset.disjoint_left.mp footFresh (L.state_mem_used j s) hk
        have hend : k.val < m * (r + 1) := by
          by_contra! hle
          have he : k = Fin.last (m * (r + 1)) := Fin.ext (show k.val = m * (r + 1) by omega)
          rw [he] at hk
          change (L.append R fresh).state (Fin.last (m * r + m)) s ∈ _ at hk
          rw [(L.append R fresh).last] at hk
          have hbf := (hstate (Fin.last r) (Fin.last (r + 1))).symm
          rw [sk.last] at hbf
          exact Finset.disjoint_left.mp hbf (label_mem _ s) hk
        exact ⟨hstart, hend⟩
      · intro k s hk
        by_cases hle : k.val ≤ m * r
        · let j : Fin (m * r + 1) := ⟨k.val, by omega⟩
          rw [L.append_left R fresh k j rfl] at hk
          exact ownedL z j s hk
        · let j : Fin (m + 1) := ⟨k.val - m * r, by have : k.val < m * r + m + 1 := k.isLt; omega⟩
          rw [L.append_right R fresh k j (by dsimp [j]; omega)] at hk
          exact (Finset.disjoint_left.mp (ownedR z) (R.state_mem_used j s) hk).elim

/-- Exact seam positions, without requesting the footprint certificate in the result. -/
theorem concat_traced (sk : Route P r a b) (foot : Fin r → Finset W) (B : Finset W)
    (hB : B.card ≤ outside) (hsk : sk.Avoids B) (hcap : ∀ i, (foot i).card ≤ footCap)
    (hpair : Pairwise (fun i j => Disjoint (foot i) (foot j)))
    (hstate : ∀ i j, Disjoint (foot i) (labels (sk.state j)))
    (hblock : ∀ i, Disjoint (foot i) B)
    (leg : ∀ i : Fin r, Protected T m (budget S m r outside footCap)
      (sk.state i.castSucc) (sk.state i.succ) (foot i)) :
    ∃ R : Route T (m * r) a b, R.Avoids B ∧ ∀ i, R.state (scaleIndex m i) = sk.state i :=
  (concat_reserved sk foot B hB hsk hcap hpair hstate hblock leg).imp (fun _ h => ⟨h.1, h.2.1⟩)

/-- Endpoint-and-blocker form of `concat_traced`. -/
theorem concat (sk : Route P r a b) (foot : Fin r → Finset W) (B : Finset W)
    (hB : B.card ≤ outside) (hsk : sk.Avoids B) (hcap : ∀ i, (foot i).card ≤ footCap)
    (hpair : Pairwise (fun i j => Disjoint (foot i) (foot j)))
    (hstate : ∀ i j, Disjoint (foot i) (labels (sk.state j)))
    (hblock : ∀ i, Disjoint (foot i) B)
    (leg : ∀ i : Fin r, Protected T m (budget S m r outside footCap)
      (sk.state i.castSucc) (sk.state i.succ) (foot i)) :
    ∃ R : Route T (m * r) a b, R.Avoids B :=
  (concat_traced sk foot B hB hsk hcap hpair hstate hblock leg).imp (fun _ h => h.1)

/-- Concatenation with no protected footprints. Only cleanliness of the skeleton,
its internal avoidance of the requested `B`, and the private edge suppliers are required. -/
theorem concat_private (sk : Route P r a b) (B : Finset W) (hB : B.card ≤ outside)
    (hsk : sk.Avoids B) (leg : ∀ i : Fin r, Private T m (budget S m r outside 0)
      (sk.state i.castSucc) (sk.state i.succ)) : ∃ R : Route T (m * r) a b, R.Avoids B := by
  exact concat sk (fun _ => ∅) B hB hsk (by simp) (by intro i j _; simp) (by simp) (by simp) leg

/-- Robustness composes at the supplier level if the macro edges have no fixed footprints.
The outer supplier chooses the skeleton afresh for each outside blocker request. -/
theorem Protected.refine {F : Finset W} (outer : Protected P r outside a b F)
    (atom : ∀ ⦃x y⦄, P x y → Private T m (budget S m r outside 0) x y) :
    Protected T (m * r) outside a b F := by
  intro B hB hF
  obtain ⟨sk, hsk⟩ := outer B hB hF
  exact concat_private sk B hB hsk (fun i => atom (sk.step i))

end Concat

end Erdos713.WireRouteConcat
