import Submission.PathCounting

/-!
# Ordinary ample paths, cleaning, and finite rectangular reservoirs

This module depends only on `PathCounting`. Ampleness refers to **ordinary**
simple paths; no clean-witness hypothesis or graph-containment hypothesis is
used. Cleanliness is imposed only on the paths being counted.

Main interfaces:
* `Ample`, `AmplePath`, `ampleCount`: ordinary endpoint witnesses and counts.
* `card_cleanFiber_le`: the recursive capacity `B_s` for fully clean fibers.
* `card_dirtyPaths_le`: the shorter-segment dirty-extension union bound.
* `exists_dense_endpoint_relation`: localization at the first internal vertex.
* `Rectangular.rectangular_drc`: finite injective-tuple averaging with the
  explicit rectangular constant, over any linearly ordered field.
* `exists_ample_reservoir_of_clean_mass`: the composed counting output for a
  separately proved reservoir embedding theorem.

`ProperClean` tests lengths strictly below the original path length; `Clean`
also tests the whole path. The shorter-fiber capacity therefore applies to the
suffixes of properly clean original contexts. The composed interface writes
`j = l+1`, so its multiplicity loss is `cleanCapacity L l`.
-/

open scoped BigOperators
open PathCounting

namespace PathCleaning

section Tuples

variable {V : Type*}

/-- A consecutive interval of a vertex tuple. -/
def segment {s : ℕ} (p : Fin (s + 1) → V) (a m : ℕ) (h : a + m ≤ s) :
    Fin (m + 1) → V := fun i => p ⟨a + i.val, by omega⟩

@[simp] theorem segment_start {s : ℕ} (p : Fin (s + 1) → V)
    (a m : ℕ) (h : a + m ≤ s) : segment p a m h 0 = p ⟨a, by omega⟩ := rfl

@[simp] theorem segment_end {s : ℕ} (p : Fin (s + 1) → V)
    (a m : ℕ) (h : a + m ≤ s) :
    segment p a m h (Fin.last m) = p ⟨a + m, by omega⟩ := rfl

theorem segment_simple (G : SimpleGraph V) {s : ℕ} {p : Fin (s + 1) → V}
    (hp : IsSimplePath G p) (a m : ℕ) (h : a + m ≤ s) :
    IsSimplePath G (segment p a m h) := by
  refine ⟨?_, hp.2.comp ?_⟩
  · intro i
    convert hp.1 ⟨a + i.val, by omega⟩ using 1 <;>
      simp [segment, Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc]
  · intro i k hik
    apply Fin.ext
    have := congrArg Fin.val hik
    dsimp at this
    omega

/-- Cutting at a fixed position loses no information. -/
theorem split_injective {s t : ℕ} (ht : t ≤ s) :
    Function.Injective (fun p : Fin (s + 1) → V =>
      (segment p 0 t (by omega), segment p t (s - t) (by omega))) := by
  intro p q heq
  have h₁ := congrArg Prod.fst heq
  have h₂ := congrArg Prod.snd heq
  funext i
  by_cases hi : i.val ≤ t
  · simpa [segment] using congrFun h₁ ⟨i.val, by omega⟩
  · have h := congrFun h₂ ⟨i.val - t, by omega⟩
    simpa only [segment, Nat.add_sub_of_le (by omega : t ≤ i.val)] using h

variable [DecidableEq V]

/-- Strict interiors, excluding both endpoints. -/
def interior {s : ℕ} (p : Fin (s + 1) → V) : Finset V :=
  Finset.univ.image (fun i : Fin (s - 1) => p ⟨i.val + 1, by omega⟩)

@[simp] theorem mem_interior {s : ℕ} (p : Fin (s + 1) → V) (v : V) :
    v ∈ interior p ↔ ∃ i : Fin (s - 1), p ⟨i.val + 1, by omega⟩ = v := by
  simp [interior]

theorem card_interior_le {s : ℕ} (p : Fin (s + 1) → V) :
    (interior p).card ≤ s - 1 := by
  exact Finset.card_image_le.trans (by simp)

theorem interior_nonempty {s : ℕ} (hs : 2 ≤ s) (p : Fin (s + 1) → V) :
    (interior p).Nonempty := by
  exact ⟨p ⟨1, by omega⟩, (mem_interior p _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩

end Tuples

section Paths

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All oriented simple paths, with neither endpoint fixed. -/
noncomputable def paths (s : ℕ) : Finset (Fin (s + 1) → V) := by
  classical
  exact Finset.univ.filter (IsSimplePath G)

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem mem_paths {s : ℕ} {p : Fin (s + 1) → V} :
    p ∈ paths G s ↔ IsSimplePath G p := by classical simp [paths]

/-- The ordinary endpoint fiber. -/
def endpointFiber (s : ℕ) (x y : V) : Finset (Fin (s + 1) → V) :=
  (simplePathsFrom G s x).filter (fun p => p (Fin.last s) = y)

@[simp] theorem mem_endpointFiber {s : ℕ} {x y : V} {p : Fin (s + 1) → V} :
    p ∈ endpointFiber G s x y ↔
      p 0 = x ∧ IsSimplePath G p ∧ p (Fin.last s) = y := by
  simp [endpointFiber, and_assoc]

/-- Ordinary ampleness: at least `M` distinct internally disjoint simple paths.
The witnessing paths need not be clean. -/
def Ample (s M : ℕ) (x y : V) : Prop :=
  ∃ W ⊆ endpointFiber G s x y, M ≤ W.card ∧
    (W : Set (Fin (s + 1) → V)).PairwiseDisjoint interior

/-- A simple path whose ordinary endpoint fiber is ample. -/
def AmplePath {s : ℕ} (M : ℕ) (p : Fin (s + 1) → V) : Prop :=
  IsSimplePath G p ∧ Ample G s M (p 0) (p (Fin.last s))

noncomputable def amplePaths (s M : ℕ) : Finset (Fin (s + 1) → V) := by
  classical
  exact (paths G s).filter (AmplePath G M)

/-- Finite oriented ample-path count (all paths in each ample fiber). -/
noncomputable def ampleCount (s M : ℕ) : ℕ := (amplePaths G s M).card

@[simp] theorem mem_amplePaths {s M : ℕ} {p : Fin (s + 1) → V} :
    p ∈ amplePaths G s M ↔ AmplePath G M p := by
  classical
  simp [amplePaths, AmplePath, and_self_left]

theorem Ample.mono {s M N : ℕ} {x y : V} (h : Ample G s M x y)
    (hNM : N ≤ M) : Ample G s N x y := by
  obtain ⟨W, hW, hM, hd⟩ := h
  exact ⟨W, hW, hNM.trans hM, hd⟩

theorem Ample.le_card {s M : ℕ} {x y : V} (h : Ample G s M x y) :
    M ≤ (endpointFiber G s x y).card := by
  obtain ⟨W, hW, hM, _⟩ := h
  exact hM.trans (Finset.card_le_card hW)

/-- One may request exactly `M` ordinary witnesses, without imposing cleanliness. -/
theorem ample_iff_exact_witnesses (s M : ℕ) (x y : V) :
    Ample G s M x y ↔ ∃ W ⊆ endpointFiber G s x y, W.card = M ∧
      (W : Set (Fin (s + 1) → V)).PairwiseDisjoint interior := by
  classical
  constructor
  · rintro ⟨W, hW, hM, hd⟩
    obtain ⟨W', hW', hcard⟩ := Finset.exists_subset_card_eq hM
    exact ⟨W', hW'.trans hW, hcard, fun p hp q hq hne => hd (hW' hp) (hW' hq) hne⟩
  · rintro ⟨W, hW, hM, hd⟩
    exact ⟨W, hW, hM.ge, hd⟩

/-- No ample segment of a tested length. `r=s-1` cleans only proper segments;
`r=s` also tests the whole path, as needed for the recursive fiber bound. -/
def CleanUpTo (L : ℕ → ℕ) (r : ℕ) {s : ℕ} (p : Fin (s + 1) → V) : Prop :=
  ∀ (a m : ℕ) (h : a + m ≤ s), 2 ≤ m → m ≤ r →
    ¬ Ample G m (L m) (p ⟨a, by omega⟩) (p ⟨a + m, by omega⟩)

def Clean (L : ℕ → ℕ) {s : ℕ} (p : Fin (s + 1) → V) : Prop :=
  CleanUpTo G L s p

def ProperClean (L : ℕ → ℕ) {s : ℕ} (p : Fin (s + 1) → V) : Prop :=
  CleanUpTo G L (s - 1) p

noncomputable def cleanFiber (L : ℕ → ℕ) (s : ℕ) (x y : V) :
    Finset (Fin (s + 1) → V) := by
  classical
  exact (endpointFiber G s x y).filter (Clean G L)

@[simp] theorem mem_cleanFiber {L : ℕ → ℕ} {s : ℕ} {x y : V}
    {p : Fin (s + 1) → V} : p ∈ cleanFiber G L s x y ↔
      p ∈ endpointFiber G s x y ∧ Clean G L p := by
  classical simp [cleanFiber]

theorem CleanUpTo.segment {L : ℕ → ℕ} {r s : ℕ} {p : Fin (s + 1) → V}
    (hp : CleanUpTo G L r p) (a m : ℕ) (h : a + m ≤ s) (hm : m ≤ r) :
    Clean G L (segment p a m h) := by
  intro b n hbn hn hnm
  have hh := hp (a + b) n (by omega) hn (by omega)
  simpa only [PathCleaning.segment, Nat.add_assoc] using hh

theorem Clean.not_ample {L : ℕ → ℕ} {s : ℕ} {p : Fin (s + 1) → V}
    (hp : Clean G L p) (hs : 2 ≤ s) :
    ¬ Ample G s (L s) (p 0) (p (Fin.last s)) := by
  simpa [Fin.last] using hp 0 s (by omega) hs le_rfl

end Paths

/-- Recursive clean endpoint capacity. The values at 0 and 1 are 1; only
positive lengths occur in the recurrence. -/
def cleanCapacity (L : ℕ → ℕ) (s : ℕ) : ℕ :=
  if hs : s ≤ 1 then 1 else
    (s - 1) * (L s - 1) * ∑ i : Fin (s - 1),
      cleanCapacity L (i.val + 1) * cleanCapacity L (s - (i.val + 1))
termination_by s

theorem cleanCapacity_one (L : ℕ → ℕ) : cleanCapacity L 1 = 1 := by
  rw [cleanCapacity]; simp

theorem cleanCapacity_rec (L : ℕ → ℕ) (s : ℕ) (hs : 2 ≤ s) :
    cleanCapacity L s = (s - 1) * (L s - 1) * ∑ i : Fin (s - 1),
      cleanCapacity L (i.val + 1) * cleanCapacity L (s - (i.val + 1)) := by
  rw [cleanCapacity, dif_neg (by omega)]

/-- The same recurrence, with the conventional sum over `1 ≤ t < s`. -/
theorem cleanCapacity_rec_Ico (L : ℕ → ℕ) (s : ℕ) (hs : 2 ≤ s) :
    cleanCapacity L s = (s - 1) * (L s - 1) *
      ∑ t ∈ Finset.Ico 1 s, cleanCapacity L t * cleanCapacity L (s - t) := by
  have hsum : (∑ i : Fin (s - 1), cleanCapacity L (i.val + 1) *
      cleanCapacity L (s - (i.val + 1))) =
      ∑ t ∈ Finset.Ico 1 s, cleanCapacity L t * cleanCapacity L (s - t) := by
    apply Finset.sum_bij (fun (i : Fin (s - 1)) _ => i.val + 1)
    · intro i hi
      apply Finset.mem_Ico.mpr
      have := i.isLt
      omega
    · intro i hi k hk h
      apply Fin.ext
      omega
    · intro t ht
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
      exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intros; rfl
  rw [cleanCapacity_rec L s hs, hsum]

/-- Thresholds at least two make every relevant clean capacity positive. -/
theorem cleanCapacity_pos (L : ℕ → ℕ) (s : ℕ)
    (hL : ∀ t, 2 ≤ t → t ≤ s → 2 ≤ L t) : 0 < cleanCapacity L s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s ≤ 1
    · rw [cleanCapacity, dif_pos hs]; decide
    have hs2 : 2 ≤ s := by omega
    rw [cleanCapacity_rec L s hs2]
    apply Nat.mul_pos (Nat.mul_pos (by omega) (by have := hL s hs2 le_rfl; omega))
    apply Finset.sum_pos'
    · intros; exact Nat.zero_le _
    · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Nat.mul_pos
      · exact ih 1 (by omega) (fun t ht hts => hL t ht (by omega))
      · exact ih (s - 1) (by omega) (fun t ht hts => hL t ht (by omega))

section Capacities

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The one-edge endpoint fiber has at most one member (also true at length 0). -/
theorem card_endpointFiber_le_one {s : ℕ} (hs : s ≤ 1) (x y : V) :
    (endpointFiber G s x y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp0, _, hp1⟩ := (mem_endpointFiber G).mp hp
  obtain ⟨hq0, _, hq1⟩ := (mem_endpointFiber G).mp hq
  funext i
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    rw [this, hp0, hq0]
  · have : i = Fin.last s := Fin.ext (by have := i.isLt; simp; omega)
    rw [this, hp1, hq1]

/-- A fixed internal position splits a properly clean fiber into two shorter
clean endpoint fibers. This is an injection, not a choice of witnesses. -/
theorem card_at_le_mul (L C : ℕ → ℕ) (s : ℕ) (x y v : V)
    (P : Finset (Fin (s + 1) → V))
    (hP : ∀ p ∈ P, p ∈ endpointFiber G s x y ∧ ProperClean G L p)
    (hsmall : ∀ t, 0 < t → t < s → ∀ u w,
      (cleanFiber G L t u w).card ≤ C t) (i : Fin (s - 1)) :
    (P.filter (fun p => p ⟨i.val + 1, by omega⟩ = v)).card ≤
      C (i.val + 1) * C (s - (i.val + 1)) := by
  classical
  let t := i.val + 1
  have ht : 0 < t ∧ t < s := by dsimp [t]; have := i.isLt; omega
  let cut := fun p : Fin (s + 1) → V =>
    (segment p 0 t (by omega), segment p t (s - t) (by omega))
  have hb : (P.filter (fun p => p ⟨i.val + 1, by omega⟩ = v)).card ≤
      ((cleanFiber G L t x v) ×ˢ (cleanFiber G L (s - t) v y)).card := by
    apply Finset.card_le_card_of_injOn cut
    · intro p hp
      obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
      obtain ⟨hep, hc⟩ := hP p hp
      obtain ⟨h0, hsimp, hend⟩ := (mem_endpointFiber G).mp hep
      apply Finset.mem_product.mpr
      constructor
      · apply (mem_cleanFiber G).mpr
        refine ⟨(mem_endpointFiber G).mpr ⟨?_, segment_simple G hsimp _ _ (by omega), ?_⟩,
          CleanUpTo.segment G hc 0 t (by omega) (by omega)⟩
        · simpa [cut, segment] using h0
        · simpa [cut, segment, t] using hv
      · apply (mem_cleanFiber G).mpr
        refine ⟨(mem_endpointFiber G).mpr ⟨?_, segment_simple G hsimp _ _ (by omega), ?_⟩,
          CleanUpTo.segment G hc t (s - t) (by omega) (by omega)⟩
        · simpa [cut, segment, t] using hv
        · simpa [cut, segment, Nat.add_sub_of_le ht.2.le, Fin.last] using hend
    · exact (split_injective (by omega : t ≤ s)).injOn
  rw [Finset.card_product] at hb
  exact hb.trans (Nat.mul_le_mul (hsmall t ht.1 ht.2 x v)
    (hsmall (s - t) (by omega) (by omega) v y))

/-- Summing over all internal positions bounds incidence at a fixed vertex. -/
theorem card_interior_incidence_le (L C : ℕ → ℕ) (s : ℕ) (x y v : V)
    (P : Finset (Fin (s + 1) → V))
    (hP : ∀ p ∈ P, p ∈ endpointFiber G s x y ∧ ProperClean G L p)
    (hsmall : ∀ t, 0 < t → t < s → ∀ u w,
      (cleanFiber G L t u w).card ≤ C t) :
    (P.filter (fun p => v ∈ interior p)).card ≤
      ∑ i : Fin (s - 1), C (i.val + 1) * C (s - (i.val + 1)) := by
  classical
  have hsub : P.filter (fun p => v ∈ interior p) ⊆ Finset.univ.biUnion
      (fun i : Fin (s - 1) => P.filter (fun p => p ⟨i.val + 1, by omega⟩ = v)) := by
    intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, hi⟩ := (mem_interior p v).mp hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, hi⟩⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans
    (Finset.sum_le_sum (fun i _ => card_at_le_mul G L C s x y v P hP hsmall i)))

/-- The recursive clean-fiber bound. No freeness or embedding assertion is
assumed. In particular the forbidden ample fibers are ordinary fibers. -/
theorem card_cleanFiber_le (L : ℕ → ℕ) (s : ℕ) (x y : V) :
    (cleanFiber G L s x y).card ≤ cleanCapacity L s := by
  classical
  induction s using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    by_cases hs : s ≤ 1
    · rw [cleanCapacity, dif_pos hs]
      exact (Finset.card_filter_le _ _).trans (card_endpointFiber_le_one G hs x y)
    have hs2 : 2 ≤ s := by omega
    by_cases hne : (cleanFiber G L s x y).Nonempty
    · obtain ⟨p, hp⟩ := hne
      obtain ⟨hep, hc⟩ := (mem_cleanFiber G).mp hp
      obtain ⟨hp0, _, hp1⟩ := (mem_endpointFiber G).mp hep
      have hnot : ¬ Ample G s (L s) x y := by
        simpa [hp0, hp1] using Clean.not_ample G hc hs2
      let A := ∑ i : Fin (s - 1), cleanCapacity L (i.val + 1) *
        cleanCapacity L (s - (i.val + 1))
      obtain ⟨W, hW, hd, _, hb⟩ := exists_disjoint_subfamily_card
        (cleanFiber G L s x y) interior (s - 1) A
        (fun q _ => interior_nonempty hs2 q) (fun q _ => card_interior_le q)
        (fun v => card_interior_incidence_le G L (cleanCapacity L) s x y v _
          (fun q hq => by
            obtain ⟨heq, hcq⟩ := (mem_cleanFiber G).mp hq
            exact ⟨heq, fun a m h hm hms => hcq a m h hm (by omega)⟩)
          (fun t _ ht u w => ih t ht u w))
      have hWcard : W.card ≤ L s - 1 := by
        by_contra h
        exact hnot ⟨W, hW.trans (Finset.filter_subset _ _), by omega, hd⟩
      rw [cleanCapacity_rec L s hs2]
      calc
        _ ≤ W.card * (s - 1) * A := hb
        _ ≤ (L s - 1) * (s - 1) * A :=
          Nat.mul_le_mul_right A (Nat.mul_le_mul_right _ hWcard)
        _ = _ := by dsimp [A]; ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end Capacities

section Localization

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Localize at the first internal vertex, not at a middle edge. -/
def atAnchor {l : ℕ} (P : Finset (Fin (l + 2) → V)) (a : V) :=
  P.filter (fun p => p 1 = a)

/-- The simple endpoint relation of a context family. -/
def endpointRelation {s : ℕ} (P : Finset (Fin (s + 1) → V)) : Finset (V × V) :=
  P.image (fun p => (p 0, p (Fin.last s)))

/-- Vertices reachable by a simple path of the indicated length. -/
def reachables (l : ℕ) (a : V) : Finset V :=
  (simplePathsFrom G l a).image (fun p => p (Fin.last l))

theorem card_reachables_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (l : ℕ) (a : V) :
    (reachables G l a).card ≤ Δ ^ l :=
  Finset.card_image_le.trans (card_simplePathsFrom_le G Δ hdeg l a)

/-- A positive-length simple path cannot return to its start. -/
theorem not_mem_reachables (l : ℕ) (hl : 0 < l) (a : V) : a ∉ reachables G l a := by
  intro ha
  obtain ⟨p, hp, hend⟩ := Finset.mem_image.mp ha
  obtain ⟨h0, _, hinj⟩ := (mem_simplePathsFrom G).mp hp
  have heq := congrArg Fin.val (hinj (hend.trans h0.symm))
  simp at heq
  omega

omit [Fintype V] [DecidableEq V] in
theorem tail_eq_segment {l : ℕ} (p : Fin (l + 2) → V) :
    Fin.tail p = segment p 1 l (by omega) := by
  funext i
  dsimp [Fin.tail, segment]
  congr 1
  apply Fin.ext
  simp [Nat.add_comm]

/-- Each endpoint pair has at most `B_l` clean contexts through `a` for
paths of length `l+1`. The suffix is clean; no claim is made about witnesses. -/
theorem card_context_fiber_le (L : ℕ → ℕ) (l : ℕ) (a x y : V)
    (P : Finset (Fin (l + 2) → V))
    (hP : ∀ p ∈ P, IsSimplePath G p ∧ ProperClean G L p ∧ p 1 = a) :
    (P.filter (fun p => (p 0, p (Fin.last (l + 1))) = (x, y))).card ≤
      cleanCapacity L l := by
  classical
  apply le_trans ?_ (card_cleanFiber_le G L l a y)
  apply Finset.card_le_card_of_injOn Fin.tail
  · intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨h0, hlast⟩ := Prod.mk.inj he
    obtain ⟨hs, hc, ha⟩ := hP p hp
    apply (mem_cleanFiber G).mpr
    constructor
    · apply (mem_endpointFiber G).mpr
      refine ⟨ha, ?_, ?_⟩
      · exact ((mem_simplePathsFrom G).mp (tail_mem_simplePathsFrom G
          ((mem_simplePathsFrom G).mpr ⟨rfl, hs⟩))).2
      · simpa [Fin.tail, Fin.last, Fin.succ] using hlast
    · rw [tail_eq_segment]
      exact CleanUpTo.segment G hc 1 l (by omega) (by omega)
  · intro p hp q hq heq
    have h0p := congrArg Prod.fst (Finset.mem_filter.mp hp).2
    have h0q := congrArg Prod.fst (Finset.mem_filter.mp hq).2
    have h0 : p 0 = q 0 := h0p.trans h0q.symm
    rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail q, h0, heq]

/-- Passing from contexts to a simple relation loses at most `B_l`. -/
theorem card_contexts_le (L : ℕ → ℕ) (l : ℕ) (a : V)
    (P : Finset (Fin (l + 2) → V))
    (hP : ∀ p ∈ P, IsSimplePath G p ∧ ProperClean G L p ∧ p 1 = a) :
    P.card ≤ cleanCapacity L l * (endpointRelation P).card := by
  classical
  exact Finset.card_le_mul_card_image P _ (fun e _ =>
    card_context_fiber_le G L l a e.1 e.2 P hP)

/-- Geometric information retained by the localized relation. The classes
may overlap, but its edges never lie on the diagonal. -/
theorem endpointRelation_properties (L : ℕ → ℕ) (l M : ℕ) (hl : 0 < l) (a : V)
    (P : Finset (Fin (l + 2) → V))
    (hP : ∀ p ∈ P, AmplePath G M p ∧ ProperClean G L p ∧ p 1 = a) :
    ∀ e ∈ endpointRelation P,
      e.1 ∈ G.neighborFinset a ∧ e.2 ∈ reachables G l a ∧
      e.2 ≠ a ∧ e.1 ≠ e.2 ∧ Ample G (l + 1) M e.1 e.2 := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨⟨hs, hamp⟩, _, ha⟩ := hP p hp
  refine ⟨?_, ?_, ?_, ?_, hamp⟩
  · apply (G.mem_neighborFinset _ _).mpr
    simpa [ha] using (hs.1 0).symm
  · apply Finset.mem_image.mpr
    refine ⟨Fin.tail p, ?_, by simp [Fin.tail, Fin.last, Fin.succ]⟩
    rw [← ha]
    exact tail_mem_simplePathsFrom G ((mem_simplePathsFrom G).mpr ⟨rfl, hs⟩)
  · intro h
    have := congrArg Fin.val (hs.2 (h.trans ha.symm))
    simp at this
    omega
  · intro h
    have := congrArg Fin.val (hs.2 h)
    simp at this

/-- Finite averaging of any positive clean mass over first internal vertices.
The threshold may lie in any ordered field, so no rounding loss is necessary. -/
theorem exists_dense_anchor {l : ℕ} (P : Finset (Fin (l + 2) → V)) (b : 𝕜)
    (hP : (Fintype.card V : 𝕜) * b < P.card) :
    ∃ a : V, b < (atAnchor P a).card := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (s := P) (t := Finset.univ) (f := fun p => p 1) (b := b)
    (fun _ _ => Finset.mem_univ _) (by simpa [nsmul_eq_mul] using hP)
  exact ⟨a, ha⟩

end Localization

section Extensions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reverse a tuple. -/
def reverse {s : ℕ} (p : Fin (s + 1) → V) : Fin (s + 1) → V := fun i => p i.rev

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem reverse_simple {s : ℕ} {p : Fin (s + 1) → V} (hp : IsSimplePath G p) :
    IsSimplePath G (reverse p) := by
  refine ⟨?_, hp.2.comp Fin.rev_injective⟩
  intro i
  simpa only [reverse, Fin.rev_castSucc, Fin.rev_succ] using (hp.1 i.rev).symm

/-- Fixing an entire segment leaves at most `Δ^(j-s)` extensions. Both free
ends are counted; reversing the prefix makes the degree estimate applicable. -/
theorem card_segment_fiber_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (j a s : ℕ) (h : a + s ≤ j) (q : Fin (s + 1) → V) :
    ((paths G j).filter (fun p => segment p a s h = q)).card ≤ Δ ^ (j - s) := by
  classical
  let f := fun p : Fin (j + 1) → V =>
    (reverse (segment p 0 a (by omega)), segment p (a + s) (j - (a + s)) (by omega))
  have hb : ((paths G j).filter (fun p => segment p a s h = q)).card ≤
      ((simplePathsFrom G a (q 0)) ×ˢ
        (simplePathsFrom G (j - (a + s)) (q (Fin.last s)))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
      have hsimp := (mem_paths G).mp hp
      apply Finset.mem_product.mpr
      constructor
      · apply (mem_simplePathsFrom G).mpr
        refine ⟨?_, reverse_simple G (segment_simple G hsimp 0 a (by omega))⟩
        simpa [f, reverse, segment, Fin.rev_zero, Fin.last] using congrFun hq 0
      · apply (mem_simplePathsFrom G).mpr
        refine ⟨?_, segment_simple G hsimp (a + s) (j - (a + s)) (by omega)⟩
        simpa [f, segment, Fin.last] using congrFun hq (Fin.last s)
    · intro p hp p' hp' heq
      have h₁ := congrArg Prod.fst heq
      have h₂ := congrArg Prod.snd heq
      have hmid := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm
      funext i
      by_cases hi : i.val ≤ a
      · have hh := congrFun h₁ (Fin.rev ⟨i.val, by omega⟩)
        simpa [f, reverse, segment] using hh
      by_cases hi' : i.val ≤ a + s
      · have hh := congrFun hmid ⟨i.val - a, by omega⟩
        simpa [segment, Nat.add_sub_of_le (by omega : a ≤ i.val)] using hh
      · have hh := congrFun h₂ ⟨i.val - (a + s), by omega⟩
        simpa [f, segment, Nat.add_sub_of_le (by omega : a + s ≤ i.val)] using hh
  rw [Finset.card_product] at hb
  calc
    _ ≤ (simplePathsFrom G a (q 0)).card *
        (simplePathsFrom G (j - (a + s)) (q (Fin.last s))).card := hb
    _ ≤ Δ ^ a * Δ ^ (j - (a + s)) := Nat.mul_le_mul
      (card_simplePathsFrom_le G Δ hdeg _ _) (card_simplePathsFrom_le G Δ hdeg _ _)
    _ = Δ ^ (j - s) := by rw [← pow_add]; congr 1; omega

noncomputable def extensions (j a s : ℕ) (h : a + s ≤ j)
    (Q : Finset (Fin (s + 1) → V)) : Finset (Fin (j + 1) → V) := by
  classical
  exact (paths G j).filter (fun p => segment p a s h ∈ Q)

/-- A finite union bound over all possible specified segments. -/
theorem card_extensions_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (j a s : ℕ) (h : a + s ≤ j) (Q : Finset (Fin (s + 1) → V)) :
    (extensions G j a s h Q).card ≤ Δ ^ (j - s) * Q.card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to
    (f := fun p => segment p a s h)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  intro q hq
  apply le_trans (Finset.card_le_card ?_) (card_segment_fiber_le G Δ hdeg j a s h q)
  intro p hp
  obtain ⟨hp, heq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, heq⟩

/-- Paths with an ample segment of a specified length, at any position. -/
noncomputable def dirtyAtLength (j s M : ℕ) : Finset (Fin (j + 1) → V) :=
  Finset.univ.biUnion (fun a : Fin (j + 1 - s) =>
    extensions G j a.val s (by have := a.isLt; omega) (amplePaths G s M))

theorem card_dirtyAtLength_le (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (j s M : ℕ) :
    (dirtyAtLength G j s M).card ≤ (j + 1 - s) * Δ ^ (j - s) * ampleCount G s M := by
  classical
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ _
    (fun a _ => card_extensions_le G Δ hdeg j a.val s _ (amplePaths G s M)))
  simp [ampleCount, Nat.mul_assoc]

noncomputable def dirtyPaths (L : ℕ → ℕ) (j : ℕ) : Finset (Fin (j + 1) → V) := by
  classical
  exact (paths G j).filter (fun p => ¬ ProperClean G L p)

/-- Dirty-extension union bound, with the number of placements `j+1-s`
and exactly `j-s` free edges. -/
theorem card_dirtyPaths_le (L : ℕ → ℕ) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (j : ℕ) :
    (dirtyPaths G L j).card ≤ ∑ s ∈ Finset.Ico 2 j,
      (j + 1 - s) * Δ ^ (j - s) * ampleCount G s (L s) := by
  classical
  have hsub : dirtyPaths G L j ⊆ (Finset.Ico 2 j).biUnion
      (fun s => dirtyAtLength G j s (L s)) := by
    intro p hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    simp only [ProperClean, CleanUpTo, not_forall] at hc
    obtain ⟨a, s, h, hc⟩ := hc
    push Not at hc
    obtain ⟨hs, hsj, hamp⟩ := hc
    apply Finset.mem_biUnion.mpr
    refine ⟨s, Finset.mem_Ico.mpr ⟨hs, by omega⟩, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨a, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨hp, (mem_amplePaths G).mpr ⟨segment_simple G ((mem_paths G).mp hp) a s h, ?_⟩⟩
    simpa [segment] using hamp
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun s _ => card_dirtyAtLength_le G Δ hdeg j s (L s))))

/-- The clean original contexts in ordinary ample fibers. -/
noncomputable def cleanAmplePaths (L : ℕ → ℕ) (j M : ℕ) : Finset (Fin (j + 1) → V) := by
  classical
  exact (amplePaths G j M).filter (ProperClean G L)

/-- Cleaning costs at most the dirty mass, even though the witnesses of each
retained endpoint pair remain entirely ordinary. -/
theorem ampleCount_le_clean_add_dirty (L : ℕ → ℕ) (j M : ℕ) :
    ampleCount G j M ≤ (cleanAmplePaths G L j M).card + (dirtyPaths G L j).card := by
  classical
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  by_cases hc : ProperClean G L p
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hc⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1, hc⟩)

/-- A directly usable clean-mass lower bound after the dirty union estimate. -/
theorem cleanAmplePaths_card_lower (L : ℕ → ℕ) (Δ : ℕ)
    (hdeg : ∀ v, G.degree v ≤ Δ) (j M : ℕ) :
    ampleCount G j M - (∑ s ∈ Finset.Ico 2 j,
      (j + 1 - s) * Δ ^ (j - s) * ampleCount G s (L s)) ≤
      (cleanAmplePaths G L j M).card := by
  have hmass := ampleCount_le_clean_add_dirty G L j M
  have hdirty := card_dirtyPaths_le G L Δ hdeg j
  omega

/-- In the initial length-two case there is nothing to clean. -/
theorem cleanAmplePaths_two (L : ℕ → ℕ) (M : ℕ) :
    cleanAmplePaths G L 2 M = amplePaths G 2 M := by
  classical
  apply Finset.filter_eq_self.mpr
  intro p hp a s h hs hsj
  omega

end Extensions

section DenseRelation

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Complete counting interface from positive clean ample-path mass to a dense
loopless endpoint relation on `N(a)` versus the `l`-reachables. -/
theorem exists_dense_endpoint_relation (L : ℕ → ℕ) (l M : ℕ) (hl : 0 < l)
    (b : 𝕜)
    (hmass : (Fintype.card V : 𝕜) * ((cleanCapacity L l : 𝕜) * b) <
      (cleanAmplePaths G L (l + 1) M).card) :
    ∃ (a : V) (E : Finset (V × V)),
      b < E.card ∧ E ⊆ (G.neighborFinset a) ×ˢ (reachables G l a) ∧
      (∀ e ∈ E, e.1 ≠ e.2 ∧ e.2 ≠ a ∧ Ample G (l + 1) M e.1 e.2) := by
  classical
  obtain ⟨a, ha⟩ := exists_dense_anchor (cleanAmplePaths G L (l + 1) M)
    ((cleanCapacity L l : 𝕜) * b) hmass
  let P := atAnchor (cleanAmplePaths G L (l + 1) M) a
  have hP : ∀ p ∈ P, AmplePath G M p ∧ ProperClean G L p ∧ p 1 = a := by
    intro p hp
    obtain ⟨hp, ha⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hc⟩ := Finset.mem_filter.mp hp
    exact ⟨(mem_amplePaths G).mp hp, hc, ha⟩
  have hb : (P.card : 𝕜) ≤ (cleanCapacity L l : 𝕜) * (endpointRelation P).card := by
    exact_mod_cast card_contexts_le G L l a P (fun p hp =>
      ⟨(hP p hp).1.1, (hP p hp).2⟩)
  have hgeom := endpointRelation_properties G L l M hl a P hP
  refine ⟨a, endpointRelation P,
    lt_of_mul_lt_mul_left (ha.trans_le hb) (Nat.cast_nonneg _), ?_, ?_⟩
  · intro e he
    exact Finset.mem_product.mpr ⟨(hgeom e he).1, (hgeom e he).2.1⟩
  · intro e he
    exact ⟨(hgeom e he).2.2.2.1, (hgeom e he).2.2.1, (hgeom e he).2.2.2.2⟩

end DenseRelation

namespace Rectangular

section FiniteCounting

variable {α β : Type*} [Fintype α] [DecidableEq α]

/-- Ordered tuples of distinct elements of a finite set. -/
noncomputable def tuples (X : Finset α) (S : ℕ) : Finset (Fin S → α) := by
  classical
  exact Finset.univ.filter (fun f => Function.Injective f ∧ ∀ i, f i ∈ X)

@[simp] theorem mem_tuples {X : Finset α} {S : ℕ} {f : Fin S → α} :
    f ∈ tuples X S ↔ Function.Injective f ∧ ∀ i, f i ∈ X := by
  classical simp [tuples]

/-- Exact finite count: the number of injective tuples is a falling factorial. -/
theorem card_tuples (X : Finset α) (S : ℕ) :
    (tuples X S).card = X.card.descFactorial S := by
  classical
  let e : (tuples X S) ≃ (Fin S ↪ X) := {
    toFun := fun f => ⟨fun i => ⟨f.val i, (mem_tuples.mp f.property).2 i⟩,
      fun i k h => (mem_tuples.mp f.property).1 (congrArg Subtype.val h)⟩
    invFun := fun f => ⟨fun i => (f i).val, mem_tuples.mpr ⟨
      fun i k h => f.injective (Subtype.ext h), fun i => (f i).property⟩⟩
    left_inv := fun f => by apply Subtype.ext; rfl
    right_inv := fun f => by ext i; rfl
  }
  calc
    (tuples X S).card = Fintype.card (tuples X S) := (Fintype.card_coe _).symm
    _ = Fintype.card (Fin S ↪ X) := Fintype.card_congr e
    _ = _ := by rw [Fintype.card_embedding_eq]; simp only [Fintype.card_coe, Fintype.card_fin]

theorem card_tuples_le (X : Finset α) (S : ℕ) : (tuples X S).card ≤ X.card ^ S := by
  rw [card_tuples]
  exact Nat.descFactorial_le_pow _ _

theorem tuples_nonempty {X : Finset α} {S : ℕ} (h : S ≤ X.card) :
    (tuples X S).Nonempty := by
  rw [← Finset.card_pos, card_tuples]
  exact Nat.descFactorial_pos.mpr h

variable (X : Finset α) (Y : Finset β) (R : α → β → Prop)

/-- Neighbors in the first formal class; the two classes need not be disjoint. -/
noncomputable def leftNeighbors (y : β) : Finset α := by
  classical exact X.filter (fun x => R x y)

/-- Number of edges, counting each ordered pair exactly once. -/
noncomputable def edgeCount : ℕ := ∑ y ∈ Y, (leftNeighbors X R y).card

/-- Common neighbors of a selected finite set. -/
noncomputable def common (A : Finset α) : Finset β := by
  classical exact Y.filter (fun y => ∀ x ∈ A, R x y)

@[simp] theorem mem_common {A : Finset α} {y : β} :
    y ∈ common Y R A ↔ y ∈ Y ∧ ∀ x ∈ A, R x y := by
  classical simp [common]

theorem common_subset (A : Finset α) : common Y R A ⊆ Y := by
  intro y hy
  exact (mem_common Y R).mp hy |>.1

/-- Common neighbors of an ordered tuple. -/
noncomputable def tupleCommon {S : ℕ} (f : Fin S → α) : Finset β := by
  classical exact Y.filter (fun y => ∀ i, R (f i) y)

theorem tuples_neighbors [DecidableRel R] (S : ℕ) (y : β) :
    tuples (leftNeighbors X R y) S = (tuples X S).filter (fun f => ∀ i, R (f i) y) := by
  classical
  ext f
  simp only [mem_tuples, Finset.mem_filter, leftNeighbors]
  constructor
  · rintro ⟨hinj, h⟩
    exact ⟨⟨hinj, fun i => (h i).1⟩, fun i => (h i).2⟩
  · rintro ⟨⟨hinj, hX⟩, hR⟩
    exact ⟨hinj, fun i => ⟨hX i, hR i⟩⟩

/-- Count pairs `(injective tuple, common neighbor)` in either order. -/
theorem sum_tupleCommon (S : ℕ) :
    ∑ f ∈ tuples X S, (tupleCommon Y R f).card =
      ∑ y ∈ Y, (leftNeighbors X R y).card.descFactorial S := by
  classical
  simp_rw [← card_tuples, tuples_neighbors, tupleCommon, Finset.card_eq_sum_ones,
    Finset.sum_filter]
  exact Finset.sum_comm

omit [Fintype α] in
/-- Edge-count convention agrees with the cardinality of a finite relation. -/
theorem edgeCount_eq_card [DecidableEq β] (E : Finset (α × β))
    (hE : E ⊆ X ×ˢ Y) : edgeCount X Y (fun x y => (x, y) ∈ E) = E.card := by
  classical
  have heq : (X ×ˢ Y).filter (fun e => e ∈ E) = E := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨hE h, h⟩⟩
  rw [← heq]
  conv_lhs => rw [heq]
  simp only [edgeCount, leftNeighbors, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]
  exact Finset.sum_comm

/-- A diagonal-free relation makes the selected tuple and its common palette
physically disjoint, even when the two formal classes overlap. -/
theorem common_disjoint (Y A : Finset α) (R : α → α → Prop)
    (hR : ∀ x, ¬ R x x) : Disjoint A (common Y R A) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hxc
  exact hR x ((Finset.mem_filter.mp hxc).2 x hx)

end FiniteCounting

section OrderedField

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A purely algebraic lower bound for a falling factorial; no convexity or
analysis is required. -/
theorem pow_le_descFactorial (n S : ℕ) (r : 𝕜) (hr : 0 ≤ r)
    (hS : (S : 𝕜) ≤ r) (hn : 2 * r ≤ n) : r ^ S ≤ (n.descFactorial S : 𝕜) := by
  have hSn : S ≤ n := by exact_mod_cast (hS.trans (by linarith : r ≤ (n : 𝕜)))
  have hb : r ≤ ((n + 1 - S : ℕ) : 𝕜) := by
    rw [Nat.cast_sub (by omega : S ≤ n + 1), Nat.cast_add, Nat.cast_one]
    linarith
  calc
    r ^ S ≤ (((n + 1 - S : ℕ) : 𝕜)) ^ S := pow_le_pow_left₀ hr hb _
    _ ≤ (n.descFactorial S : 𝕜) := by exact_mod_cast Nat.pow_sub_le_descFactorial n S

variable {α β : Type*} [Fintype α] [DecidableEq α]
variable (X : Finset α) (Y : Finset β) (R : α → β → Prop)

/-- Abstract finite density-reservoir interface. A nonempty set `T` of vertices
of degree at least `2r`, with `r ≥ S`, supplies an injective `S`-tuple. The
product inequality retains all rounding information. -/
theorem exists_tuple_of_degree (S : ℕ) (r : 𝕜) (hr : 0 ≤ r) (hS : (S : 𝕜) ≤ r)
    (T : Finset β) (hTY : T ⊆ Y) (hT : T.Nonempty)
    (hdeg : ∀ y ∈ T, 2 * r ≤ ((leftNeighbors X R y).card : 𝕜)) :
    ∃ f ∈ tuples X S,
      (T.card : 𝕜) * r ^ S ≤ (X.card : 𝕜) ^ S * (tupleCommon Y R f).card := by
  classical
  have hlocal (y : β) (hy : y ∈ T) :
      r ^ S ≤ (((leftNeighbors X R y).card.descFactorial S : ℕ) : 𝕜) :=
    pow_le_descFactorial _ S r hr hS (hdeg y hy)
  obtain ⟨y, hy⟩ := hT
  have hSX : S ≤ X.card := by
    have hSn : S ≤ (leftNeighbors X R y).card := by
      exact_mod_cast (show (S : 𝕜) ≤ ((leftNeighbors X R y).card : 𝕜) from
        hS.trans (by have := hdeg y hy; linarith))
    exact hSn.trans (Finset.card_filter_le _ _)
  have hsum : (T.card : 𝕜) * r ^ S ≤
      ∑ f ∈ tuples X S, ((tupleCommon Y R f).card : 𝕜) := by
    calc
      _ = ∑ _y ∈ T, r ^ S := by simp
      _ ≤ ∑ y ∈ T, (((leftNeighbors X R y).card.descFactorial S : ℕ) : 𝕜) :=
        Finset.sum_le_sum hlocal
      _ ≤ ∑ y ∈ Y, (((leftNeighbors X R y).card.descFactorial S : ℕ) : 𝕜) :=
        Finset.sum_le_sum_of_subset_of_nonneg hTY (by intros; positivity)
      _ = _ := by exact_mod_cast (sum_tupleCommon X Y R S).symm
  obtain ⟨f, hf, hbound⟩ := Finset.exists_le_of_sum_le (tuples_nonempty hSX)
    (show ∑ _f ∈ tuples X S, (T.card : 𝕜) * r ^ S ≤
      ∑ f ∈ tuples X S, ((tuples X S).card : 𝕜) * (tupleCommon Y R f).card by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  refine ⟨f, hf, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_tuples_le X S) (Nat.cast_nonneg _)

/-- The high-degree part of the terminal class. -/
noncomputable def high (r : 𝕜) : Finset β := by
  classical exact Y.filter (fun y => 2 * r ≤ ((leftNeighbors X R y).card : 𝕜))

omit [Fintype α] [DecidableEq α] in
/-- High-degree vertices account for all but the low-degree budget. -/
theorem edgeCount_le_low_add_high (r : 𝕜) (hr : 0 ≤ r) :
    (edgeCount X Y R : 𝕜) ≤ (Y.card : 𝕜) * (2 * r) +
      ((high X Y R r).card : 𝕜) * X.card := by
  classical
  calc
    (edgeCount X Y R : 𝕜) = ∑ y ∈ Y, ((leftNeighbors X R y).card : 𝕜) := by
      simp [edgeCount]
    _ ≤ ∑ y ∈ Y, (2 * r + if 2 * r ≤ ((leftNeighbors X R y).card : 𝕜)
        then (X.card : 𝕜) else 0) := by
      apply Finset.sum_le_sum
      intro y hy
      split_ifs with h
      · have hb : ((leftNeighbors X R y).card : 𝕜) ≤ X.card := by
          exact_mod_cast Finset.card_filter_le X (fun x => R x y)
        linarith
      · linarith
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [high]

/-- The explicit constant from the rectangular averaging estimate. -/
def reservoirConstant (K η : 𝕜) (j S : ℕ) : 𝕜 :=
  (η / (2 * K)) * (η / (4 * K ^ j)) ^ S

theorem reservoirConstant_pos (K η : 𝕜) (j S : ℕ) (hK : 0 < K) (hη : 0 < η) :
    0 < reservoirConstant K η j S := by unfold reservoirConstant; positivity

/-- Rectangular dependent-random-choice bound, proved by finite injective-tuple
counting. Here the path length is `l+1`. `K`, `d`, and `η` may lie in any
linearly ordered field, in particular `ℚ` or `ℝ`. Only natural powers occur. -/
theorem rectangular_drc_succ (l S : ℕ) (K d η : 𝕜)
    (hK : 0 < K) (hd : 0 < d) (hη : 0 < η)
    (hX : (X.card : 𝕜) ≤ K * d)
    (hY : (Y.card : 𝕜) ≤ K ^ l * d ^ l)
    (hE : η * d ^ (l + 1) ≤ (edgeCount X Y R : 𝕜))
    (hlarge : 4 * (S : 𝕜) * K ^ l ≤ η * d) :
    ∃ A ⊆ X, A.card = S ∧
      reservoirConstant K η (l + 1) S * d ^ l ≤ ((common Y R A).card : 𝕜) := by
  classical
  let r : 𝕜 := η * d / (4 * K ^ l)
  let B : 𝕜 := η / (2 * K) * d ^ l
  let T := high X Y R r
  have hr : 0 < r := by dsimp [r]; positivity
  have hSr : (S : 𝕜) ≤ r := by
    apply (le_div_iff₀ (by positivity : (0 : 𝕜) < 4 * K ^ l)).mpr
    nlinarith only [hlarge]
  have hTlower : B ≤ (T.card : 𝕜) := by
    have hb := edgeCount_le_low_add_high X Y R r hr.le
    have he : η * d ^ (l + 1) ≤ K ^ l * d ^ l * (2 * r) + (T.card : 𝕜) * (K * d) :=
      hE.trans (hb.trans (add_le_add
        (mul_le_mul_of_nonneg_right hY (by positivity))
        (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _))))
    have hh : K ^ l * d ^ l * (2 * r) = η / 2 * d ^ (l + 1) := by
      dsimp [r]
      rw [pow_succ]
      field_simp
      ring
    have hB : B * (K * d) = η / 2 * d ^ (l + 1) := by
      dsimp [B]
      rw [pow_succ]
      field_simp
    apply le_of_mul_le_mul_right (a := K * d) ?_ (by positivity)
    rw [hB]
    rw [hh] at he
    linarith only [he]
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    have hb : 0 < B := by dsimp [B]; positivity
    exact_mod_cast hb.trans_le hTlower
  obtain ⟨f, hf, htuple⟩ := exists_tuple_of_degree X Y R S r hr.le hSr T
    (Finset.filter_subset _ _) hT (fun y hy => (Finset.mem_filter.mp hy).2)
  have hscaled : B * r ^ S ≤ (K * d) ^ S * ((tupleCommon Y R f).card : 𝕜) :=
    (mul_le_mul_of_nonneg_right hTlower (pow_nonneg hr.le _)).trans
      (htuple.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hX _) (Nat.cast_nonneg _)))
  have hrFactor : r = (K * d) * (η / (4 * K ^ (l + 1))) := by
    dsimp [r]
    rw [pow_succ]
    field_simp
  rw [hrFactor, mul_pow] at hscaled
  have hbound : reservoirConstant K η (l + 1) S * d ^ l ≤
      ((tupleCommon Y R f).card : 𝕜) := by
    apply le_of_mul_le_mul_left (a := (K * d) ^ S) ?_ (by positivity)
    calc
      _ = B * ((K * d) ^ S * (η / (4 * K ^ (l + 1))) ^ S) := by
        dsimp [B, reservoirConstant]; ring
      _ ≤ _ := hscaled
  let A := Finset.univ.image f
  have hc : common Y R A = tupleCommon Y R f := by
    ext y
    simp [common, tupleCommon, A]
  refine ⟨A, ?_, ?_, by rw [hc]; exact hbound⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_tuples.mp hf).2 i
  · rw [Finset.card_image_of_injective _ (mem_tuples.mp hf).1]
    simp

/-- The `j`-indexed statement of rectangular DRC. Its degree cutoff is written
without division: `4 S K^(j-1) ≤ η d`. For positive `η` this is exactly the
cutoff `d ≥ 4 S K^(j-1)/η`. -/
theorem rectangular_drc (j S : ℕ) (hj : 1 ≤ j) (K d η : 𝕜)
    (hK : 0 < K) (hd : 0 < d) (hη : 0 < η)
    (hX : (X.card : 𝕜) ≤ K * d)
    (hY : (Y.card : 𝕜) ≤ K ^ (j - 1) * d ^ (j - 1))
    (hE : η * d ^ j ≤ (edgeCount X Y R : 𝕜))
    (hlarge : 4 * (S : 𝕜) * K ^ (j - 1) ≤ η * d) :
    ∃ A ⊆ X, A.card = S ∧
      reservoirConstant K η j S * d ^ (j - 1) ≤ ((common Y R A).card : 𝕜) := by
  have hj' : j - 1 + 1 = j := by omega
  simpa only [hj'] using rectangular_drc_succ X Y R (j - 1) S K d η hK hd hη hX hY
    (by simpa only [hj'] using hE) hlarge

end OrderedField

end Rectangular

section ReservoirCountingInterface

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The complete finite counting output, ready for a separately proved
reservoir embedding lemma. This theorem does **not** assume such an embedding
lemma or any graph-freeness statement. All endpoint links remain ordinary.

Here `j=l+1`, and the clean-mass threshold is `n B_l η d^j`.
-/
theorem exists_ample_reservoir_of_clean_mass (L : ℕ → ℕ)
    (l M S Δ d : ℕ) (hl : 0 < l) (hd : 0 < d) (K η : 𝕜)
    (hK : 0 < K) (hη : 0 < η) (hdeg : ∀ v, G.degree v ≤ Δ)
    (hΔ : (Δ : 𝕜) ≤ K * d)
    (hlarge : 4 * (S : 𝕜) * K ^ l ≤ η * d)
    (hmass : (Fintype.card V : 𝕜) *
      ((cleanCapacity L l : 𝕜) * (η * (d : 𝕜) ^ (l + 1))) <
      (cleanAmplePaths G L (l + 1) M).card) :
    ∃ (a : V) (A Y : Finset V), A ⊆ G.neighborFinset a ∧ A.card = S ∧
      Y ⊆ reachables G l a ∧ a ∉ Y ∧ Disjoint A Y ∧
      Rectangular.reservoirConstant K η (l + 1) S * (d : 𝕜) ^ l ≤ (Y.card : 𝕜) ∧
      ∀ x ∈ A, ∀ y ∈ Y, Ample G (l + 1) M x y := by
  classical
  obtain ⟨a, E, hEcard, hEsub, hE⟩ := exists_dense_endpoint_relation G L l M hl
    (η * (d : 𝕜) ^ (l + 1)) hmass
  let X := G.neighborFinset a
  let Z := reachables G l a
  let R := fun x y => (x, y) ∈ E
  have hX : (X.card : 𝕜) ≤ K * d := by
    exact (show (X.card : 𝕜) ≤ (Δ : 𝕜) by exact_mod_cast hdeg a).trans hΔ
  have hZ : (Z.card : 𝕜) ≤ K ^ l * (d : 𝕜) ^ l := by
    calc
      _ ≤ (Δ : 𝕜) ^ l := by exact_mod_cast card_reachables_le G Δ hdeg l a
      _ ≤ (K * (d : 𝕜)) ^ l := pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ _
      _ = _ := mul_pow _ _ _
  have hEdges : η * (d : 𝕜) ^ (l + 1) ≤ (Rectangular.edgeCount X Z R : 𝕜) := by
    rw [Rectangular.edgeCount_eq_card X Z E hEsub]
    exact hEcard.le
  obtain ⟨A, hAX, hAS, hAY⟩ := Rectangular.rectangular_drc_succ X Z R l S K (d : 𝕜) η
    hK (by exact_mod_cast hd) hη hX hZ hEdges hlarge
  let Y := Rectangular.common Z R A
  have hYZ : Y ⊆ Z := Rectangular.common_subset Z R A
  refine ⟨a, A, Y, hAX, hAS, hYZ, ?_, ?_, hAY, ?_⟩
  · exact fun ha => not_mem_reachables G l hl a (hYZ ha)
  · apply Rectangular.common_disjoint Z A R
    intro x hx
    exact (hE (x, x) hx).1 rfl
  · intro x hx y hy
    exact (hE (x, y) (((Rectangular.mem_common Z R).mp hy).2 x hx)).2.2

end ReservoirCountingInterface

end PathCleaning
