import Submission.AnchoredGraph

/-!
# Finite ordinary reservoirs: deletion, prefix selectors, fans, and links

All thresholds are in `ℕ`. Witnesses for ampleness are ordinary simple paths;
there is no cleanliness assumption. In particular terminal collisions are not
silently discarded before applying the degree-only fan lemma.

The selectors retain their original full-path witnesses, including when the
prefix has length zero. This is essential for the fresh-anchor construction.

Main interfaces:
* `exists_reservoir_fan`, `exists_protected_star`: ordinary-fiber selectors.
* `exists_fresh_star_and_fan`, `exists_two_fresh_stars`: parity-switch structures.
* `exists_copy_at_link_length`, `exists_copy_with_short_remainder`: actual
  reservoir copies for the complete first quotient block `j ≤ k < 2j`.
* `complete_chain_from_reservoir`: actual copies for `k = r*j+i`, given the
  explicitly allocated finite `ChainGeometry` and endpoint class memberships.

The allocation of all alternating chain joints from just the audited scalar
thresholds for `r ≥ 2` is not asserted here. The last interface makes that
remaining finite-geometry boundary explicit; it does not postulate an axiom.
-/

open scoped BigOperators
open PathCounting

namespace Reservoir

section Interior

variable {A : Type*} [DecidableEq A]

/-- Strict interiors: neither endpoint is included. -/
def interiorVertices {j : ℕ} (p : Fin (j + 1) → A) : Finset A :=
  Finset.univ.image (fun t : Fin (j - 1) => p (AnchoredGraph.interiorIndex t))

@[simp] theorem mem_interiorVertices {j : ℕ} (p : Fin (j + 1) → A) (v : A) :
    v ∈ interiorVertices p ↔ ∃ t : Fin (j - 1), p (AnchoredGraph.interiorIndex t) = v := by
  simp [interiorVertices]

theorem card_interiorVertices_le {j : ℕ} (p : Fin (j + 1) → A) :
    (interiorVertices p).card ≤ j - 1 := by
  simpa [interiorVertices] using Finset.card_image_le
    (s := (Finset.univ : Finset (Fin (j - 1))))
    (f := fun t => p (AnchoredGraph.interiorIndex t))

theorem mem_vertices_cases {j : ℕ} {p : Fin (j + 1) → A} {v : A}
    (hv : v ∈ vertices p) : v = p 0 ∨ v = p (Fin.last j) ∨ v ∈ interiorVertices p := by
  obtain ⟨t, rfl⟩ := (mem_vertices p v).mp hv
  by_cases h0 : t.val = 0
  · exact Or.inl (congrArg p (Fin.ext h0))
  by_cases hj : t.val = j
  · exact Or.inr (Or.inl (congrArg p (Fin.ext hj)))
  · right; right
    apply (mem_interiorVertices p _).mpr
    refine ⟨⟨t.val - 1, by have := t.isLt; omega⟩, ?_⟩
    congr 1
    apply Fin.ext
    simp only [AnchoredGraph.interiorIndex_val]
    omega

theorem disjoint_vertices_of_interior {j : ℕ} {p : Fin (j + 1) → A} {F : Finset A}
    (h0 : p 0 ∉ F) (hj : p (Fin.last j) ∉ F)
    (h : Disjoint (interiorVertices p) F) : Disjoint (vertices p) F := by
  apply Finset.disjoint_left.mpr
  intro v hv hvF
  rcases mem_vertices_cases hv with rfl | rfl | hv
  · exact h0 hvF
  · exact hj hvF
  · exact Finset.disjoint_left.mp h hv hvF

/-- A pairwise interior-disjoint family has incidence capacity one, including
when the family is larger than the requested ampleness threshold. -/
theorem interior_capacity_one {j : ℕ} (P : Finset (Fin (j + 1) → A))
    (hP : (P : Set (Fin (j + 1) → A)).PairwiseDisjoint interiorVertices) (v : A) :
    (P.filter (fun p => v ∈ interiorVertices p)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp p' hp'
  by_contra hne
  exact Finset.disjoint_left.mp (hP (Finset.mem_filter.mp hp).1
    (Finset.mem_filter.mp hp').1 hne) (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2

theorem card_avoiding_interiors {j M : ℕ} (P : Finset (Fin (j + 1) → A))
    (hM : M ≤ P.card)
    (hP : (P : Set (Fin (j + 1) → A)).PairwiseDisjoint interiorVertices) (F : Finset A) :
    M - F.card ≤ (P.filter (fun p => Disjoint (interiorVertices p) F)).card := by
  classical
  have hb := card_meeting_le P interiorVertices F 1
    (fun v _ => interior_capacity_one P hP v)
  have hc := Finset.card_filter_add_card_filter_not
    (s := P) (p := fun p => Disjoint (interiorVertices p) F)
  simp only [Nat.mul_one] at hb
  omega

end Interior

section Ample

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- A finite witnessing family for ordinary endpoint ampleness. -/
structure WitnessFamily (j M : ℕ) (x y : A) where
  paths : Finset (Fin (j + 1) → A)
  card_paths : M ≤ paths.card
  valid : ∀ p ∈ paths, p ∈ simplePathsFrom G j x ∧ p (Fin.last j) = y
  disjoint_interiors : (paths : Set (Fin (j + 1) → A)).PairwiseDisjoint interiorVertices

/-- Ordinary ampleness. The paths need not be clean. -/
def Ample (j M : ℕ) (x y : A) : Prop := Nonempty (WitnessFamily G j M x y)

/-- The finite-by-large complete relation used by the reservoir argument.
Numerical size hypotheses are deliberately stated on the theorems, not hidden
inside this geometric input. -/
structure Input (j M : ℕ) (a : A) (X Y : Finset A) : Prop where
  roots_adj : ∀ x ∈ X, G.Adj a x
  disjoint_classes : Disjoint X Y
  anchor_not_palette : a ∉ Y
  ample : ∀ x ∈ X, ∀ y ∈ Y, Ample G j M x y

/-- All surviving paths, after deleting a finite set of forbidden vertices. -/
def survivingPaths (j : ℕ) (x : A) (Y F : Finset A) : Finset (Fin (j + 1) → A) :=
  (simplePathsFrom G j x).filter (fun p => p (Fin.last j) ∈ Y ∧ Disjoint (vertices p) F)

@[simp] theorem mem_survivingPaths {j : ℕ} {x : A} {Y F : Finset A} {p : Fin (j + 1) → A} :
    p ∈ survivingPaths G j x Y F ↔
      p ∈ simplePathsFrom G j x ∧ p (Fin.last j) ∈ Y ∧ Disjoint (vertices p) F := by
  classical
  simp [survivingPaths, and_assoc]

/-- Deleting `F` costs at most `|F|` witnesses in each fiber. Terminal vertices
in `F` are omitted before the estimate. -/
theorem surviving_fiber_card {j M : ℕ} {x y : A} (W : WitnessFamily G j M x y)
    (Y F : Finset A) (hy : y ∈ Y) (hxF : x ∉ F) (hyF : y ∉ F) :
    M - F.card ≤ ((survivingPaths G j x Y F).filter
      (fun p => p (Fin.last j) = y)).card := by
  classical
  apply (card_avoiding_interiors W.paths W.card_paths W.disjoint_interiors F).trans
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp, hdis⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpath, hend⟩ := W.valid p hp
  apply Finset.mem_filter.mpr
  refine ⟨(mem_survivingPaths G).mpr ⟨hpath, hend ▸ hy, ?_⟩, hend⟩
  apply disjoint_vertices_of_interior _ _ hdis
  · simpa [(mem_simplePathsFrom G).mp hpath |>.1] using hxF
  · simpa [hend] using hyF

/-- The natural-number version of the reusable suffix extractor's mass bound.
It counts paths, not just terminals: repeated endpoints are allowed. -/
theorem surviving_card {j M H : ℕ} {x : A} (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G j M x y) (hxF : x ∉ F) (hF : F.card ≤ H) :
    (M - H) * (Y.card - H) ≤ (survivingPaths G j x Y F).card := by
  classical
  let P := survivingPaths G j x Y F
  have hmap : Set.MapsTo (fun p : Fin (j + 1) → A => p (Fin.last j))
      (P : Set (Fin (j + 1) → A)) (↑(Y \ F) : Set A) := by
    intro p hp
    obtain ⟨_, hy, hdis⟩ := (mem_survivingPaths G).mp hp
    refine Finset.mem_sdiff.mpr ⟨hy, ?_⟩
    exact fun h => Finset.disjoint_left.mp hdis ((mem_vertices p _).mpr ⟨_, rfl⟩) h
  have hbound (y : A) (hy : y ∈ Y \ F) :
      M - H ≤ (P.filter (fun p => p (Fin.last j) = y)).card := by
    obtain ⟨hyY, hyF⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨W⟩ := hample y hyY
    exact (Nat.sub_le_sub_left hF M).trans (surviving_fiber_card G W Y F hyY hxF hyF)
  calc
    (M - H) * (Y.card - H) ≤ (M - H) * (Y \ F).card := by
      apply Nat.mul_le_mul_left
      exact (Nat.sub_le_sub_left hF Y.card).trans (Finset.le_card_sdiff F Y)
    _ = ∑ _y ∈ Y \ F, (M - H) := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ Y \ F, (P.filter (fun p => p (Fin.last j) = y)).card :=
      Finset.sum_le_sum hbound
    _ = P.card := (Finset.card_eq_sum_card_fiberwise hmap).symm


/-- Reversal preserves ordinary ampleness; this allows alternating reservoir
links to be oriented in either direction. -/
theorem Ample.symm {j M : ℕ} {x y : A} (h : Ample G j M x y) : Ample G j M y x := by
  classical
  obtain ⟨W⟩ := h
  let rev : (Fin (j + 1) → A) → Fin (j + 1) → A := fun p t => p t.rev
  have hrev : Function.Injective rev := by
    intro p p' he
    funext t
    simpa [rev] using congrFun he t.rev
  have hind (t : Fin (j - 1)) :
      AnchoredGraph.interiorIndex t.rev = (AnchoredGraph.interiorIndex t).rev := by
    apply Fin.ext
    simp only [AnchoredGraph.interiorIndex_val, Fin.val_rev]
    have := t.isLt
    omega
  have hint (p : Fin (j + 1) → A) : interiorVertices (rev p) = interiorVertices p := by
    ext v
    simp only [mem_interiorVertices]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.rev, by simpa only [hind] using ht⟩
    · rintro ⟨t, ht⟩
      refine ⟨t.rev, ?_⟩
      change p (AnchoredGraph.interiorIndex t.rev).rev = v
      simpa only [hind, Fin.rev_rev] using ht
  refine ⟨{
    paths := W.paths.image rev
    card_paths := by simpa only [Finset.card_image_of_injective _ hrev] using W.card_paths
    valid := ?_
    disjoint_interiors := ?_
  }⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpath, hend⟩ := W.valid q hq
    obtain ⟨h0, hadj, hinj⟩ := (mem_simplePathsFrom G).mp hpath
    refine ⟨(mem_simplePathsFrom G).mpr ⟨?_, ?_, hinj.comp Fin.rev_injective⟩, ?_⟩
    · simpa [rev] using hend
    · intro t
      simpa [rev, Fin.rev_castSucc, Fin.rev_succ] using (hadj t.rev).symm
    · simpa [rev] using h0
  · intro p hp p' hp' hne
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hp'
    change Disjoint (interiorVertices (rev q)) (interiorVertices (rev q'))
    rw [hint, hint]
    exact W.disjoint_interiors hq hq' (fun he => hne (congrArg rev he))

end Ample

section Prefix

variable {A : Type*}

/-- Prefix and suffix share their joining vertex. -/
def pathPrefix {s h : ℕ} (p : Fin (s + h + 1) → A) : Fin (s + 1) → A :=
  fun t => p ⟨t.val, by have := t.isLt; omega⟩

def pathSuffix {s h : ℕ} (p : Fin (s + h + 1) → A) : Fin (h + 1) → A :=
  fun t => p ⟨s + t.val, by have := t.isLt; omega⟩

@[simp] theorem prefix_zero {s h : ℕ} (p : Fin (s + h + 1) → A) :
    pathPrefix p 0 = p 0 := rfl

@[simp] theorem suffix_zero {s h : ℕ} (p : Fin (s + h + 1) → A) :
    pathSuffix p 0 = pathPrefix p (Fin.last s) := by
  simp [pathSuffix, pathPrefix]

@[simp] theorem suffix_last {s h : ℕ} (p : Fin (s + h + 1) → A) :
    pathSuffix p (Fin.last h) = p (Fin.last (s + h)) := rfl

/-- A prefix and suffix determine the original tuple; no paths are identified
when fixing a prefix and deleting it. -/
theorem prefix_suffix_ext {s h : ℕ} {p p' : Fin (s + h + 1) → A}
    (hp : pathPrefix p = pathPrefix p') (hs : pathSuffix p = pathSuffix p') : p = p' := by
  funext t
  by_cases ht : t.val ≤ s
  · exact congrFun hp ⟨t.val, by omega⟩
  · have hval : s + (t.val - s) = t.val := by omega
    have he := congrFun hs ⟨t.val - s, by have := t.isLt; omega⟩
    simpa only [pathSuffix, hval] using he

variable [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]

theorem prefix_mem {s h : ℕ} {x : A} {p : Fin (s + h + 1) → A}
    (hp : p ∈ simplePathsFrom G (s + h) x) : pathPrefix p ∈ simplePathsFrom G s x := by
  obtain ⟨h0, hadj, hinj⟩ := (mem_simplePathsFrom G).mp hp
  apply (mem_simplePathsFrom G).mpr
  refine ⟨h0, ?_, ?_⟩
  · intro i
    exact hadj ⟨i.val, by have := i.isLt; omega⟩
  · intro i t he
    have := congrArg Fin.val (hinj he)
    exact Fin.ext this

theorem suffix_mem {s h : ℕ} {x : A} {p : Fin (s + h + 1) → A}
    (hp : p ∈ simplePathsFrom G (s + h) x) :
    pathSuffix p ∈ simplePathsFrom G h (pathPrefix p (Fin.last s)) := by
  obtain ⟨_, hadj, hinj⟩ := (mem_simplePathsFrom G).mp hp
  apply (mem_simplePathsFrom G).mpr
  refine ⟨suffix_zero p, ?_, ?_⟩
  · intro i
    simpa [pathSuffix, Nat.add_assoc] using hadj ⟨s + i.val, by have := i.isLt; omega⟩
  · intro i t he
    have := congrArg Fin.val (hinj he)
    apply Fin.ext
    dsimp at this
    omega

/-- A positive prefix removes the original root from the *whole* suffix. -/
theorem start_not_mem_suffix {s h : ℕ} (hs : 0 < s) {x : A}
    {p : Fin (s + h + 1) → A} (hp : p ∈ simplePathsFrom G (s + h) x) :
    x ∉ vertices (pathSuffix p) := by
  obtain ⟨h0, _, hinj⟩ := (mem_simplePathsFrom G).mp hp
  rintro hx
  obtain ⟨t, ht⟩ := (mem_vertices (pathSuffix p) x).mp hx
  have he := congrArg Fin.val (hinj (ht.trans h0.symm))
  dsimp [pathSuffix] at he
  omega

/-- An honest prefix selection, retaining original full-path witnesses. -/
structure SuffixSelection (s h : ℕ) (x : A) (P : Finset (Fin (s + h + 1) → A)) where
  pre : Fin (s + 1) → A
  pre_mem : pre ∈ simplePathsFrom G s x
  family : Finset (Fin (h + 1) → A)
  family_mem : family ⊆ simplePathsFrom G h (pre (Fin.last s))
  witness : ∀ t ∈ family, ∃ p ∈ P, pathPrefix p = pre ∧ pathSuffix p = t

/-- Fixing a prefix loses at most `Δ^s` paths per suffix-fiber threshold.
This includes `s = 0` without a separate distinct-terminal assumption. -/
theorem exists_suffix_selection (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s h T : ℕ) (x : A) (P : Finset (Fin (s + h + 1) → A))
    (hP : P ⊆ simplePathsFrom G (s + h) x) (hsize : Δ ^ s * T < P.card) :
    ∃ c : SuffixSelection G s h x P, T < c.family.card := by
  classical
  have hex : ∃ pre ∈ simplePathsFrom G s x,
      T < (P.filter (fun p => pathPrefix p = pre)).card := by
    by_contra hnone
    push Not at hnone
    have hsum := Finset.card_eq_sum_card_fiberwise
      (fun p hp => prefix_mem G (hP hp))
    have hbound : P.card ≤ (simplePathsFrom G s x).card * T := by
      rw [hsum]
      exact Finset.sum_le_card_nsmul _ _ _ hnone
    have hcard := Nat.mul_le_mul_right T (card_simplePathsFrom_le G Δ hdeg s x)
    omega
  obtain ⟨pre, hpre, hlarge⟩ := hex
  let Q := P.filter (fun p => pathPrefix p = pre)
  let R := Q.image pathSuffix
  have hinj : Set.InjOn (pathSuffix : (Fin (s + h + 1) → A) → Fin (h + 1) → A) Q := by
    intro p hp p' hp' he
    exact prefix_suffix_ext ((Finset.mem_filter.mp hp).2.trans
      (Finset.mem_filter.mp hp').2.symm) he
  have hR : R ⊆ simplePathsFrom G h (pre (Fin.last s)) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    simpa [he] using suffix_mem G (hP hp)
  refine ⟨⟨pre, hpre, R, hR, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, rfl⟩
  · simpa only [R, Finset.card_image_of_injOn hinj] using hlarge

end Prefix


section SelectionProperties

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

namespace SuffixSelection

variable {s h : ℕ} {x : A} {P : Finset (Fin (s + h + 1) → A)}
    (c : SuffixSelection G s h x P)

theorem terminal_mem (Y : Finset A) (hY : ∀ p ∈ P, p (Fin.last (s + h)) ∈ Y)
    {t : Fin (h + 1) → A} (ht : t ∈ c.family) : t (Fin.last h) ∈ Y := by
  obtain ⟨p, hp, _, rfl⟩ := c.witness t ht
  exact hY p hp

theorem avoids (F : Finset A) (hF : ∀ p ∈ P, Disjoint (vertices p) F)
    {t : Fin (h + 1) → A} (ht : t ∈ c.family) : Disjoint (vertices t) F := by
  obtain ⟨p, hp, _, rfl⟩ := c.witness t ht
  apply Finset.disjoint_left.mpr
  intro v hv hvF
  obtain ⟨i, hi⟩ := (mem_vertices (pathSuffix p) v).mp hv
  exact Finset.disjoint_left.mp (hF p hp) ((mem_vertices p v).mpr ⟨_, hi⟩) hvF

theorem avoids_start (hs : 0 < s) (hP : P ⊆ simplePathsFrom G (s + h) x)
    {t : Fin (h + 1) → A} (ht : t ∈ c.family) : x ∉ vertices t := by
  obtain ⟨p, hp, _, rfl⟩ := c.witness t ht
  exact start_not_mem_suffix G hs (hP hp)

theorem root_avoids (hne : c.family.Nonempty) (F : Finset A)
    (hF : ∀ p ∈ P, Disjoint (vertices p) F) : c.pre (Fin.last s) ∉ F := by
  obtain ⟨t, ht⟩ := hne
  have h0 := ((mem_simplePathsFrom G).mp (c.family_mem ht)).1
  intro hroot
  exact Finset.disjoint_left.mp (c.avoids G F hF ht)
    ((mem_vertices t _).mpr ⟨0, h0⟩) hroot

theorem root_ne_start (hne : c.family.Nonempty) (hs : 0 < s)
    (hP : P ⊆ simplePathsFrom G (s + h) x) : c.pre (Fin.last s) ≠ x := by
  obtain ⟨t, ht⟩ := hne
  intro he
  have h0 := ((mem_simplePathsFrom G).mp (c.family_mem ht)).1
  exact c.avoids_start G hs hP ht ((mem_vertices t _).mpr ⟨0, h0.trans he⟩)

/-- In the zero-prefix case the second anchor is the original reservoir root,
not a fictitious fresh vertex. -/
theorem root_eq_start (hs : s = 0) : c.pre (Fin.last s) = x := by
  subst s
  exact ((mem_simplePathsFrom G).mp c.pre_mem).1

end SuffixSelection

/-- The separate depth-one object. It has `q` leaves, not `q²` zero-length legs. -/
structure DegreeStar (q : ℕ) (b : A) (P : Finset (Fin 2 → A)) where
  leaves : Finset A
  card_leaves : leaves.card = q
  adjacent : ∀ y ∈ leaves, G.Adj b y
  witness : ∀ y ∈ leaves, ∃ p ∈ P, p (Fin.last 1) = y

/-- A family of `q` one-edge paths has `q` different endpoints. -/
theorem exists_degree_star (q : ℕ) (b : A) (P : Finset (Fin 2 → A))
    (hP : P ⊆ simplePathsFrom G 1 b) (hsize : q ≤ P.card) :
    Nonempty (DegreeStar G q b P) := by
  classical
  have hinj : Set.InjOn (fun p : Fin 2 → A => p (Fin.last 1)) P := by
    intro p hp p' hp' he
    funext t
    fin_cases t
    · exact ((mem_simplePathsFrom G).mp (hP hp)).1.trans
        ((mem_simplePathsFrom G).mp (hP hp')).1.symm
    · exact he
  have hcard : q ≤ (P.image (fun p => p (Fin.last 1))).card := by
    simpa only [Finset.card_image_of_injOn hinj] using hsize
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨⟨S, hSc, ?_, ?_⟩⟩
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hS hy)
    obtain ⟨h0, hadj, _⟩ := (mem_simplePathsFrom G).mp (hP hp)
    simpa [h0] using hadj 0
  · intro y hy
    exact Finset.mem_image.mp (hS hy)

namespace DegreeStar

variable {q : ℕ} {b : A} {P : Finset (Fin 2 → A)} (star : DegreeStar G q b P)

def support : Finset A := insert b star.leaves

omit [Fintype A] [DecidableEq A] [DecidableRel G.Adj] in
@[simp] theorem root_not_mem : b ∉ star.leaves := by
  intro hb
  exact (star.adjacent b hb).ne rfl

omit [Fintype A] [DecidableRel G.Adj] in
theorem card_support : (star.support G).card = q + 1 := by
  classical
  simp [support, star.root_not_mem G, star.card_leaves]

omit [Fintype A] [DecidableEq A] [DecidableRel G.Adj] in
theorem leaves_palette (Y : Finset A) (hY : ∀ p ∈ P, p (Fin.last 1) ∈ Y) :
    star.leaves ⊆ Y := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := star.witness y hy
  exact hY p hp

end DegreeStar

/-- Natural-number mass condition sufficient for *every* suffix length.
It is the cross-multiplied form used instead of real powers or divisions. -/
theorem mass_after_deletion {M H Y C D : ℕ} (hY : 2 * H ≤ Y)
    (hmass : 2 * C * D < (M - H) * Y) : C * D < (M - H) * (Y - H) := by
  have hHY : H ≤ Y := by omega
  have hsub := Nat.sub_add_cancel hHY
  nlinarith

/-- Reusable reservoir prefix extraction. Hypotheses concern actual finite
sizes; neither `d` nor a real palette-density constant is needed. -/
theorem exists_reservoir_suffix (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s h M H C : ℕ) (hh : 0 < h) (x : A) (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G (s + h) M x y) (hxF : x ∉ F) (hF : F.card ≤ H)
    (hsize : C * Δ ^ (s + h - 1) < (M - H) * (Y.card - H)) :
    ∃ c : SuffixSelection G s h x (survivingPaths G (s + h) x Y F),
      C * Δ ^ (h - 1) < c.family.card := by
  apply exists_suffix_selection G Δ hdeg s h _ x _
    (fun _ hp => ((mem_survivingPaths G).mp hp).1)
  have he : Δ ^ s * (C * Δ ^ (h - 1)) = C * Δ ^ (s + h - 1) := by
    rw [Nat.mul_left_comm, ← pow_add]
    congr 2
    omega
  rw [he]
  exact hsize.trans_le (surviving_card G Y F hample hxF hF)

/-- The fan selector from ordinary ample fibers. The selected full paths still
remember their prefix and membership in the original forbidden-set-deleted
family. Thus both terminal palette membership and role protection follow from
`SuffixSelection` without extra geometry assumptions. -/
theorem exists_reservoir_fan (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s l q M H : ℕ) (hl : 0 < l) (x : A) (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G (s + (l + 1)) M x y)
    (hxF : x ∉ F) (hF : F.card ≤ H)
    (hsize : (q - 1 + l * (q + l * q ^ 2)) * Δ ^ (s + l) <
      (M - H) * (Y.card - H)) :
    ∃ c : SuffixSelection G s (l + 1) x (survivingPaths G (s + (l + 1)) x Y F),
      c.family.Nonempty ∧ Nonempty (DegreeFan G l q (c.pre (Fin.last s)) c.family) := by
  obtain ⟨c, hc⟩ := exists_reservoir_suffix G Δ hdeg s (l + 1) M H
    (q - 1 + l * (q + l * q ^ 2)) (by omega) x Y F hample hxF hF (by
      simpa [Nat.add_assoc] using hsize)
  refine ⟨c, Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc), ?_⟩
  apply exists_degree_fan G Δ hdeg l q hl _ c.family c.family_mem
  simpa using hc

/-- The star selector, including the strict protection of the original root
when `s > 0` (via `SuffixSelection.avoids_start`). -/
theorem exists_reservoir_star (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s q M H : ℕ) (x : A) (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G (s + 1) M x y)
    (hxF : x ∉ F) (hF : F.card ≤ H)
    (hsize : q * Δ ^ s < (M - H) * (Y.card - H)) :
    ∃ c : SuffixSelection G s 1 x (survivingPaths G (s + 1) x Y F),
      c.family.Nonempty ∧ Nonempty (DegreeStar G q (c.pre (Fin.last s)) c.family) := by
  obtain ⟨c, hc⟩ := exists_reservoir_suffix G Δ hdeg s 1 M H q (by omega)
    x Y F hample hxF hF (by simpa using hsize)
  refine ⟨c, Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc), ?_⟩
  apply exists_degree_star G q _ c.family c.family_mem
  simpa using Nat.le_of_lt hc

end SelectionProperties


section Links

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Simultaneous completion of an arbitrary finite list of reservoir links.
All reserved vertices (including *every* link endpoint) may be put in `F`.
Only interiors are selected disjointly, so intended common endpoints are allowed.
The finite budget is exactly reserved vertices plus all possible link interiors. -/
theorem exists_disjoint_links {ι : Type*} [Fintype ι] (j M : ℕ)
    (x y : ι → A) (a : A) (F : Finset A)
    (hample : ∀ i, Ample G j M (x i) (y i))
    (hsize : F.card + Fintype.card ι * (j - 1) < M) :
    ∃ p : ι → Fin (j + 1) → A,
      (∀ i, p i ∈ simplePathsFrom G j (x i) ∧ p i (Fin.last j) = y i ∧
        Disjoint (interiorVertices (p i)) F) ∧
      Pairwise (fun i i' => Disjoint (interiorVertices (p i)) (interiorVertices (p i'))) := by
  classical
  let W : (i : ι) → WitnessFamily G j M (x i) (y i) := fun i => Classical.choice (hample i)
  let : Nonempty (Fin (j + 1) → A) := ⟨fun _ => a⟩
  obtain ⟨p, hp, hdis⟩ := exists_disjoint_representatives
    (Finset.univ : Finset ι) (fun i => (W i).paths) interiorVertices F
    (Fintype.card ι) (j - 1) 1 (by simp)
    (fun _ _ p _ => card_interiorVertices_le p)
    (fun i _ v => interior_capacity_one (W i).paths (W i).disjoint_interiors v)
    (fun i _ => by simpa using hsize.trans_le (W i).card_paths)
  refine ⟨p, ?_, ?_⟩
  · intro i
    have hi := hp i (Finset.mem_univ _)
    exact ⟨((W i).valid _ hi.1).1, ((W i).valid _ hi.1).2, hi.2⟩
  · intro i i' hne
    exact hdis (Finset.mem_univ _) (Finset.mem_univ _) hne

/-- If the old vertices and anchors have already been placed injectively, an
ordinary ample fiber for each old edge completes the entire anchored copy.
This is a useful general graph-copy interface, not restricted to `K_(q,q)`. -/
theorem exists_certificate_of_ample {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) [DecidableRel B] (j M : ℕ)
    (b : ((U ⊕ W) ⊕ Fin 2) ↪ A)
    (hleft : ∀ u, G.Adj (b (.inr 0)) (b (.inl (.inl u))))
    (hright : ∀ w, G.Adj (b (.inr 1)) (b (.inl (.inr w))))
    (hample : ∀ e : AnchoredGraph.Edge B,
      Ample G j M (b (.inl (.inl e.val.1))) (b (.inl (.inr e.val.2))))
    (hsize : Fintype.card (AnchoredGraph.Vertex B j) < M) :
    Nonempty (AnchoredGraph.PathCertificate B j G) := by
  classical
  let F : Finset A := Finset.univ.image b
  have hF : F.card = Fintype.card U + Fintype.card W + 2 := by
    simp [F, Finset.card_image_of_injective _ b.injective, Fintype.card_sum]
  obtain ⟨p, hp, hdis⟩ := exists_disjoint_links G j M
    (fun e : AnchoredGraph.Edge B => b (.inl (.inl e.val.1)))
    (fun e : AnchoredGraph.Edge B => b (.inl (.inr e.val.2)))
    (b (.inr 0)) F hample (by
      rw [hF]
      rw [AnchoredGraph.card_vertex] at hsize
      simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsize)
  refine ⟨{
    branch := b
    branch_injective := b.injective
    path := p
    path_start := fun e => ((mem_simplePathsFrom G).mp (hp e).1).1
    path_end := fun e => (hp e).2.1
    path_adj := fun e => ((mem_simplePathsFrom G).mp (hp e).1).2.1
    interiors_injective := ?_
    interiors_avoid := ?_
    anchor_left := hleft
    anchor_right := hright
  }⟩
  · rintro ⟨e, t⟩ ⟨e', t'⟩ he
    by_cases hee : e = e'
    · subst e'
      have hi := ((mem_simplePathsFrom G).mp (hp e).1).2.2 he
      have hv := congrArg Fin.val hi
      have htt : t = t' := by apply Fin.ext; simpa using hv
      exact Prod.ext rfl htt
    · exact (Finset.disjoint_left.mp (hdis hee)
        ((mem_interiorVertices (p e) _).mpr ⟨t, rfl⟩)
        ((mem_interiorVertices (p e') _).mpr ⟨t', he.symm⟩)).elim
  · intro e t v he
    apply Finset.disjoint_left.mp (hp e).2.2
      ((mem_interiorVertices (p e) _).mpr ⟨t, rfl⟩)
    rw [he]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

theorem exists_copy_of_ample {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) [DecidableRel B] (j M : ℕ)
    (b : ((U ⊕ W) ⊕ Fin 2) ↪ A)
    (hleft : ∀ u, G.Adj (b (.inr 0)) (b (.inl (.inl u))))
    (hright : ∀ w, G.Adj (b (.inr 1)) (b (.inl (.inr w))))
    (hample : ∀ e : AnchoredGraph.Edge B,
      Ample G j M (b (.inl (.inl e.val.1))) (b (.inl (.inr e.val.2))))
    (hsize : Fintype.card (AnchoredGraph.Vertex B j) < M) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk B j) G) := by
  obtain ⟨c⟩ := exists_certificate_of_ample G B j M b hleft hright hample hsize
  exact ⟨c.toCopy⟩


/-- Complete a finite geometry with arbitrary fixed edges and arbitrary links.
The endpoints may be reused, but all link interiors are globally protected. -/
theorem exists_expansion_certificate {R I : Type*} [Fintype R] [Fintype I]
    (base : SimpleGraph R) (src dst : I → R) (j M : ℕ) (a : A)
    (reserved : R ↪ A)
    (hfixed : ∀ {u v}, base.Adj u v → G.Adj (reserved u) (reserved v))
    (hample : ∀ e, Ample G j M (reserved (src e)) (reserved (dst e)))
    (hsize : Fintype.card R + Fintype.card I * (j - 1) < M) :
    Nonempty (AnchoredGraph.LinkExpansion.Certificate base src dst j G) := by
  classical
  let F : Finset A := Finset.univ.image reserved
  obtain ⟨p, hp, hdis⟩ := exists_disjoint_links G j M
    (fun e => reserved (src e)) (fun e => reserved (dst e)) a F hample (by
      simpa [F, Finset.card_image_of_injective _ reserved.injective] using hsize)
  refine ⟨{
    reserved := reserved
    path := p
    path_start := fun e => ((mem_simplePathsFrom G).mp (hp e).1).1
    path_end := fun e => (hp e).2.1
    path_adj := fun e => ((mem_simplePathsFrom G).mp (hp e).1).2.1
    interiors_injective := ?_
    interiors_avoid := ?_
    fixed_adj := hfixed
  }⟩
  · rintro ⟨e, t⟩ ⟨e', t'⟩ he
    by_cases hee : e = e'
    · subst e'
      have hi := ((mem_simplePathsFrom G).mp (hp e).1).2.2 he
      have hv := congrArg Fin.val hi
      have htt : t = t' := by apply Fin.ext; simpa using hv
      exact Prod.ext rfl htt
    · exact (Finset.disjoint_left.mp (hdis hee)
        ((mem_interiorVertices (p e) _).mpr ⟨t, rfl⟩)
        ((mem_interiorVertices (p e') _).mpr ⟨t', he.symm⟩)).elim
  · intro e t v he
    apply Finset.disjoint_left.mp (hp e).2.2
      ((mem_interiorVertices (p e) _).mpr ⟨t, rfl⟩)
    rw [he]
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

/-- Finite geometry for an `r j + i` copy: reserve an injective placement of
all branch vertices, chain joints, and the `i`-edge fan legs. Only anchors and
fan-leg edges are required to be host edges at this stage. The first `r`
steps are deliberately *not* assumed to be graph edges or paths. -/
structure ChainGeometry {U W : Type*} (B : U → W → Prop) (r i : ℕ) where
  reserved : AnchoredGraph.Vertex B (r + i) ↪ A
  fixed_adj : ∀ {u v}, (AnchoredGraph.Chain.fixedGraph B r i).Adj u v →
    G.Adj (reserved u) (reserved v)

/-- Once the finite alternating-chain/fan geometry has been allocated, ordinary
ampleness completes it to an actual `T_(r j+i)(B)` copy. The numerical budget
is the exact number of target vertices, not an unverified asymptotic estimate.
This theorem handles both parities of `r` and also `i = 0`. -/
theorem complete_chain_geometry {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) [DecidableRel B] (r i j M : ℕ) (hr : 0 < r) (hj : 0 < j)
    (c : ChainGeometry G B r i)
    (hample : ∀ e : AnchoredGraph.Chain.Link B r,
      Ample G j M (c.reserved (AnchoredGraph.Chain.src B r i e))
        (c.reserved (AnchoredGraph.Chain.dst B r i e)))
    (hsize : Fintype.card (AnchoredGraph.Vertex B (r * j + i)) < M) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk B (r * j + i)) G) := by
  have hlen : (r + i - 1) + r * (j - 1) = r * j + i - 1 := by
    have h1 : r + i - 1 + 1 = r + i := by omega
    have h2 : j - 1 + 1 = j := by omega
    have h3 : r * j + i - 1 + 1 = r * j + i := by
      have : 0 < r * j := Nat.mul_pos hr hj
      omega
    nlinarith
  have hbudget : Fintype.card (AnchoredGraph.Vertex B (r + i)) +
      Fintype.card (AnchoredGraph.Chain.Link B r) * (j - 1) < M := by
    rw [AnchoredGraph.card_vertex] at hsize ⊢
    simp only [AnchoredGraph.Chain.Link, Fintype.card_prod, Fintype.card_fin]
    calc
      _ = Fintype.card U + Fintype.card W +
          ((r + i - 1) + r * (j - 1)) * Fintype.card (AnchoredGraph.Edge B) + 2 := by ring
      _ < M := by rw [hlen]; exact hsize
  obtain ⟨cert⟩ := exists_expansion_certificate G (AnchoredGraph.Chain.fixedGraph B r i)
    (AnchoredGraph.Chain.src B r i) (AnchoredGraph.Chain.dst B r i) j M
    (c.reserved (AnchoredGraph.anchor B (r + i) 0)) c.reserved c.fixed_adj hample hbudget
  exact ⟨cert.toCopy.comp (AnchoredGraph.Chain.toExpansionCopy B r i j hr hj)⟩


/-- Reservoir completion with the finite geometry boundary made explicit.
`hroles` only asserts class membership of already reserved chain endpoints;
it does not assume the long copy or any of the completing paths. -/
theorem complete_chain_from_reservoir {U W : Type*} [Fintype U] [Fintype W]
    (B : U → W → Prop) [DecidableRel B] (r i j M : ℕ) (hr : 0 < r) (hj : 0 < j)
    (a : A) (X Y : Finset A) (R : Input G j M a X Y) (c : ChainGeometry G B r i)
    (hroles : ∀ e : AnchoredGraph.Chain.Link B r,
      (c.reserved (AnchoredGraph.Chain.src B r i e) ∈ X ∧
        c.reserved (AnchoredGraph.Chain.dst B r i e) ∈ Y) ∨
      (c.reserved (AnchoredGraph.Chain.dst B r i e) ∈ X ∧
        c.reserved (AnchoredGraph.Chain.src B r i e) ∈ Y))
    (hsize : Fintype.card (AnchoredGraph.Vertex B (r * j + i)) < M) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk B (r * j + i)) G) := by
  apply complete_chain_geometry G B r i j M hr hj c _ hsize
  intro e
  rcases hroles e with h | h
  · exact R.ample _ h.1 _ h.2
  · exact (R.ample _ h.1 _ h.2).symm G

end Links


section BranchPlacement

variable {U W A : Type*}

/-- Branch roles with explicitly named anchors. -/
def branchMap (u : U → A) (w : W → A) (a b : A) : ((U ⊕ W) ⊕ Fin 2) → A :=
  Sum.elim (Sum.elim u w) (fun t => if t = 0 then a else b)

theorem branchMap_injective (u : U ↪ A) (w : W ↪ A) (a b : A)
    (huw : ∀ i t, u i ≠ w t)
    (hua : ∀ i, u i ≠ a) (hub : ∀ i, u i ≠ b)
    (hwa : ∀ t, w t ≠ a) (hwb : ∀ t, w t ≠ b) (hab : a ≠ b) :
    Function.Injective (branchMap u w a b) := by
  rintro ((i | t) | c) ((i' | t') | c') he
  · exact congrArg (fun i => Sum.inl (Sum.inl i)) (u.injective he)
  · exact (huw i t' he).elim
  · fin_cases c' <;> simp [branchMap] at he
    · exact (hua i he).elim
    · exact (hub i he).elim
  · exact (huw i' t he.symm).elim
  · exact congrArg (fun t => Sum.inl (Sum.inr t)) (w.injective he)
  · fin_cases c' <;> simp [branchMap] at he
    · exact (hwa t he).elim
    · exact (hwb t he).elim
  · fin_cases c <;> simp [branchMap] at he
    · exact (hua i' he.symm).elim
    · exact (hub i' he.symm).elim
  · fin_cases c <;> simp [branchMap] at he
    · exact (hwa t' he.symm).elim
    · exact (hwb t' he.symm).elim
  · fin_cases c <;> fin_cases c' <;> simp_all [branchMap]

/-- A labelled enumeration of a finite chosen role set. -/
noncomputable def enumerate (S : Finset A) {q : ℕ} (hS : S.card = q) : Fin q ↪ A :=
  (Fintype.equivFinOfCardEq (by simpa using hS) : S ≃ Fin q).symm.toEmbedding.trans
    (Function.Embedding.subtype (fun a => a ∈ S))

theorem enumerate_mem (S : Finset A) {q : ℕ} (hS : S.card = q) (t : Fin q) :
    enumerate S hS t ∈ S := by
  exact ((Fintype.equivFinOfCardEq (by simpa using hS) : S ≃ Fin q).symm t).property

end BranchPlacement


section FanCompletion

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- The fan's tail-slot map is genuinely injective, not just terminal-injective. -/
theorem fan_tails_injective {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (fan : DegreeFan G l q b P) : Function.Injective
      (fun p : (fan.centers × Fin q) × Fin l => fan.leg p.1.1 p.1.2 p.2.succ) := by
  rintro ⟨a, t⟩ ⟨a', t'⟩ he
  by_cases haa : a = a'
  · subst a'
    have hi := ((mem_simplePathsFrom G).mp (fan.leg_mem a.1 a.2)).2.2 he
    exact Prod.ext rfl (Fin.succ_injective l hi)
  · exact (Finset.disjoint_left.mp (fan.disjoint_tails haa)
      ((mem_tailVertices _ _).mpr ⟨t, rfl⟩)
      ((mem_tailVertices _ _).mpr ⟨t', he.symm⟩)).elim

/-- Protection of full fan paths protects every leg vertex, including centers
and terminals. -/
theorem fan_leg_avoids {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (fan : DegreeFan G l q b P) (F : Finset A)
    (hF : ∀ p ∈ P, Disjoint (vertices p) F) (z : fan.centers) (u : Fin q) :
    Disjoint (vertices (fan.leg z u)) F := by
  apply Finset.disjoint_left.mpr
  intro v hv hvF
  obtain ⟨t, ht⟩ := (mem_vertices _ _).mp hv
  exact Finset.disjoint_left.mp (hF _ (fan.full_mem z u))
    ((mem_vertices _ _).mpr ⟨t.succ, by simpa using ht⟩) hvF

/-- Complete one ordinary `j`-link followed by a reversed fan leg of length
`l`. All input fan vertices, both anchors, and all old vertices are protected.
Unlike a schematic concatenation, the conclusion is an actual ordinary copy. -/
theorem exists_copy_of_fan {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (j M : ℕ) (hj : 0 < j) (fan : DegreeFan G l q b P)
    (u : Fin q ↪ A) (a : A) (F : Finset A)
    (hua : ∀ t, G.Adj a (u t)) (huF : ∀ t, u t ∈ F) (haF : a ∈ F) (hbF : b ∉ F)
    (hF : ∀ p ∈ P, Disjoint (vertices p) F)
    (hample : ∀ (z : fan.centers) t,
      Ample G j M (u t) (fan.leg z t (Fin.last l)))
    (hsize : Fintype.card (AnchoredGraph.Vertex (AnchoredGraph.Complete q) (j + l)) < M) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) (j + l)) G) := by
  classical
  let Z : Fin q ≃ fan.centers :=
    (Fintype.equivFinOfCardEq (by simpa using fan.card_centers) : fan.centers ≃ Fin q).symm
  let z : Fin q ↪ A := Z.toEmbedding.trans (Function.Embedding.subtype _)
  have hzF (v : Fin q) : z v ∉ F := by
    have h0 := ((mem_simplePathsFrom G).mp (fan.leg_mem (Z v) v)).1
    intro hv
    exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF (Z v) v)
      ((mem_vertices _ _).mpr ⟨0, h0⟩) hv
  have huz (t v : Fin q) : u t ≠ z v := fun he => hzF v (he ▸ huF t)
  have hua' (t : Fin q) : u t ≠ a := (hua t).ne.symm
  have hub (t : Fin q) : u t ≠ b := fun he => hbF (he ▸ huF t)
  have hza (v : Fin q) : z v ≠ a := fun he => hzF v (he.symm ▸ haF)
  have hzb (v : Fin q) : z v ≠ b := (fan.centers_adj _ (Z v).property).ne.symm
  have hab : a ≠ b := fun he => hbF (he ▸ haF)
  let br : ((Fin q ⊕ Fin q) ⊕ Fin 2) ↪ A :=
    ⟨branchMap u z a b, branchMap_injective u z a b huz hua' hub hza hzb hab⟩
  let revSlot : Fin (1 + l - 1) → Fin l :=
    fun t => ⟨l - 1 - t.val, by have := t.isLt; omega⟩
  have hrev : Function.Injective revSlot := by
    intro t t' he
    have hv := congrArg Fin.val he
    have := t.isLt
    have := t'.isLt
    apply Fin.ext
    dsimp [revSlot] at hv
    omega
  let idx : (AnchoredGraph.Edge (AnchoredGraph.Complete q) × Fin (1 + l - 1)) →
      (fan.centers × Fin q) × Fin l := fun p => ((Z p.1.val.2, p.1.val.1), revSlot p.2)
  have hidx : Function.Injective idx := by
    rintro ⟨e, t⟩ ⟨e', t'⟩ he
    have he1 := congrArg (fun p : (fan.centers × Fin q) × Fin l => p.1.1) he
    have he2 := congrArg (fun p : (fan.centers × Fin q) × Fin l => p.1.2) he
    have he3 := congrArg (fun p : (fan.centers × Fin q) × Fin l => p.2) he
    exact Prod.ext (Subtype.ext (Prod.ext he2 (Z.injective he1))) (hrev he3)
  let mid : (AnchoredGraph.Edge (AnchoredGraph.Complete q) × Fin (1 + l - 1)) ↪ A :=
    ⟨fun p => fan.leg (Z p.1.val.2) p.1.val.1 (revSlot p.2).succ,
      (fan_tails_injective G fan).comp hidx⟩
  have hmid : ∀ p v, mid p ≠ br v := by
    intro p v he
    have hleg : mid p ∈ vertices (fan.leg (Z p.1.val.2) p.1.val.1) :=
      (mem_vertices _ _).mpr ⟨(revSlot p.2).succ, rfl⟩
    have htail : mid p ∈ tailVertices (fan.leg (Z p.1.val.2) p.1.val.1) :=
      (mem_tailVertices _ _).mpr ⟨revSlot p.2, rfl⟩
    rcases v with (t | v) | c
    · exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF _ _) hleg
        (he.symm ▸ huF t)
    · exact Finset.disjoint_left.mp (fan.avoids_centers _ _) htail
        (he.symm ▸ (Z v).property)
    · fin_cases c
      · exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF _ _) hleg
          (he.symm ▸ haF)
      · exact fan.avoids_root _ _ (he ▸ hleg)
  let reserved := AnchoredGraph.roleEmbedding (AnchoredGraph.Complete q) (1 + l) br mid hmid
  have htail (e : AnchoredGraph.Edge (AnchoredGraph.Complete q)) (t : Fin (l + 1)) :
      reserved (AnchoredGraph.pathVertex (AnchoredGraph.Complete q) (1 + l) e
        ⟨1 + t.val, by have := t.isLt; omega⟩) = fan.leg (Z e.val.2) e.val.1 t.rev := by
    by_cases ht : t.val = l
    · have ht' : t = Fin.last l := Fin.ext ht
      subst t
      have he : (⟨1 + (Fin.last l).val, by omega⟩ : Fin (1 + l + 1)) = Fin.last (1 + l) := rfl
      rw [he, AnchoredGraph.pathVertex_last _ (by omega), Fin.rev_last]
      exact (((mem_simplePathsFrom G).mp (fan.leg_mem (Z e.val.2) e.val.1)).1).symm
    · let ti : Fin (1 + l - 1) := ⟨t.val, by have := t.isLt; omega⟩
      have hpos : (⟨1 + t.val, by have := t.isLt; omega⟩ : Fin (1 + l + 1)) =
          AnchoredGraph.interiorIndex ti := by apply Fin.ext; simp [ti, Nat.add_comm]
      rw [hpos, AnchoredGraph.pathVertex_interior]
      change fan.leg (Z e.val.2) e.val.1 (revSlot ti).succ = _
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_rev]
      dsimp [revSlot, ti]
      have := t.isLt
      omega
  have hfixed : ∀ {v w}, (AnchoredGraph.Chain.fixedGraph (AnchoredGraph.Complete q) 1 l).Adj v w →
      G.Adj (reserved v) (reserved w) := by
    have hs : ∀ v w, AnchoredGraph.Chain.FixedStep (AnchoredGraph.Complete q) 1 l v w →
        G.Adj (reserved v) (reserved w) := by
      intro v w h
      rcases h with ⟨t, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨e, t, rfl, rfl⟩
      · exact hua t
      · exact fan.centers_adj _ (Z v).property
      · have hp := ((mem_simplePathsFrom G).mp (fan.leg_mem (Z e.val.2) e.val.1)).2.1 t.rev
        have h1 := htail e t.castSucc
        have h2 := htail e t.succ
        erw [h1]
        have hi : (⟨1 + t.val + 1, by have := t.isLt; omega⟩ : Fin (1 + l + 1)) =
            ⟨1 + t.succ.val, by have := t.isLt; omega⟩ := by apply Fin.ext; simp; omega
        erw [hi, h2]
        simpa only [Fin.rev_castSucc, Fin.rev_succ] using hp.symm
    intro v w h
    rcases h.2 with h | h
    · exact hs v w h
    · exact (hs w v h).symm
  let geom : ChainGeometry G (AnchoredGraph.Complete q) 1 l := ⟨reserved, hfixed⟩
  have hamp : ∀ e : AnchoredGraph.Chain.Link (AnchoredGraph.Complete q) 1,
      Ample G j M (reserved (AnchoredGraph.Chain.src (AnchoredGraph.Complete q) 1 l e))
        (reserved (AnchoredGraph.Chain.dst (AnchoredGraph.Complete q) 1 l e)) := by
    rintro ⟨e, t⟩
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    have hd := htail e 0
    simp only [Fin.val_zero, Nat.add_zero, Fin.rev_zero] at hd
    change Ample G j M (u e.val.1) (reserved (AnchoredGraph.pathVertex _ _ e _))
    erw [hd]
    exact hample (Z e.val.2) e.val.1
  have hcopy := complete_chain_geometry G (AnchoredGraph.Complete q) 1 l j M (by omega) hj
    geom hamp (by simpa only [Nat.one_mul] using hsize)
  exact Eq.mp (congrArg (fun k => Nonempty
    (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) k) G))
    (by omega : 1 * j + l = j + l)) hcopy

end FanCompletion


section ProtectedStructures

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

def fanSupport {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (fan : DegreeFan G l q b P) : Finset A :=
  insert b (fan.centers ∪ Finset.univ.biUnion
    (fun t : fan.centers × Fin q => tailVertices (fan.leg t.1 t.2)))

theorem card_fanSupport_le {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (fan : DegreeFan G l q b P) : (fanSupport G fan).card ≤ 1 + q + l * q ^ 2 := by
  classical
  have hU : (Finset.univ.biUnion
      (fun t : fan.centers × Fin q => tailVertices (fan.leg t.1 t.2))).card ≤ q ^ 2 * l := by
    simpa [fan.card_centers, pow_two] using Finset.card_biUnion_le_card_mul
      (Finset.univ : Finset (fan.centers × Fin q)) _ l
      (fun t _ => card_tailVertices_le (fan.leg t.1 t.2))
  calc
    (fanSupport G fan).card ≤
        (fan.centers ∪ Finset.univ.biUnion
          (fun t : fan.centers × Fin q => tailVertices (fan.leg t.1 t.2))).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ fan.centers.card + (Finset.univ.biUnion
        (fun t : fan.centers × Fin q => tailVertices (fan.leg t.1 t.2))).card + 1 :=
      Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ q + q ^ 2 * l + 1 := by rw [fan.card_centers]; omega
    _ = 1 + q + l * q ^ 2 := by ring

theorem fanSupport_avoids {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (fan : DegreeFan G l q b P) (F : Finset A) (hb : b ∉ F)
    (hF : ∀ p ∈ P, Disjoint (vertices p) F) : Disjoint (fanSupport G fan) F := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hv hvF
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hb hvF
  rcases Finset.mem_union.mp hv with hv | hv
  · have hq : 0 < q := by
      rw [← fan.card_centers]
      exact Finset.card_pos.mpr ⟨v, hv⟩
    let t : Fin q := ⟨0, hq⟩
    have h0 := ((mem_simplePathsFrom G).mp (fan.leg_mem ⟨v, hv⟩ t)).1
    exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF ⟨v, hv⟩ t)
      ((mem_vertices _ _).mpr ⟨0, h0⟩) hvF
  · obtain ⟨t, _, hvt⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, hu⟩ := (mem_tailVertices _ _).mp hvt
    exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF t.1 t.2)
      ((mem_vertices _ _).mpr ⟨u.succ, hu⟩) hvF

/-- The fresh-anchor parity switch, through selection of both disjoint partial
structures. In the intended even-quotient application the first star gives the
first anchor and old class in `Y`; the second fan may have zero prefix.
No pre-existing star, fan, or distinct-terminal hypothesis is assumed. -/
theorem exists_fresh_star_and_fan (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s l q M H : ℕ) (hl : 0 < l) (x : A) (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G (s + (l + 1)) M x y)
    (hxF : x ∉ F) (hbudget : F.card + q + 1 ≤ H)
    (hmass : max q (q - 1 + l * (q + l * q ^ 2)) * Δ ^ (s + l) <
      (M - H) * (Y.card - H)) :
    ∃ c₁ : SuffixSelection G (s + l) 1 x (survivingPaths G (s + l + 1) x Y F),
    ∃ star : DegreeStar G q (c₁.pre (Fin.last (s + l))) c₁.family,
      x ∉ star.support G ∧ Disjoint (star.support G) F ∧ star.leaves ⊆ Y ∧
    ∃ c₂ : SuffixSelection G s (l + 1) x
      (survivingPaths G (s + (l + 1)) x Y (F ∪ star.support G)),
    ∃ fan : DegreeFan G l q (c₂.pre (Fin.last s)) c₂.family,
      Disjoint (fanSupport G fan) (star.support G) := by
  classical
  obtain ⟨c₁, hc₁, ⟨star⟩⟩ := exists_reservoir_star G Δ hdeg (s + l) q M H x Y F
    hample hxF (by omega)
    ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt hmass)
  have hxS : x ∉ star.support G := by
    intro hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact c₁.root_ne_start G hc₁ (by omega)
        (fun _ hp => ((mem_survivingPaths G).mp hp).1) hx.symm
    · obtain ⟨p, hp, hpEnd⟩ := star.witness x hx
      exact c₁.avoids_start G (by omega)
        (fun _ hp => ((mem_survivingPaths G).mp hp).1) hp
        ((mem_vertices p x).mpr ⟨_, hpEnd⟩)
  have hSF : Disjoint (star.support G) F := by
    apply Finset.disjoint_left.mpr
    intro v hv hvF
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact c₁.root_avoids G hc₁ F
        (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hvF
    · obtain ⟨p, hp, hpEnd⟩ := star.witness v hv
      exact Finset.disjoint_left.mp (c₁.avoids G F
        (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hp)
        ((mem_vertices p v).mpr ⟨_, hpEnd⟩) hvF
  have hSY : star.leaves ⊆ Y := star.leaves_palette G Y
    (fun _ hp => c₁.terminal_mem G Y (fun _ hp => ((mem_survivingPaths G).mp hp).2.1) hp)
  have hF' : (F ∪ star.support G).card ≤ H := by
    apply (Finset.card_union_le _ _).trans
    rw [star.card_support G]
    omega
  obtain ⟨c₂, hc₂, ⟨fan⟩⟩ := exists_reservoir_fan G Δ hdeg s l q M H hl x Y
    (F ∪ star.support G) hample (by simp [hxF, hxS]) hF'
    ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans_lt hmass)
  refine ⟨c₁, star, hxS, hSF, hSY, c₂, fan, ?_⟩
  have hfan := fanSupport_avoids G fan (F ∪ star.support G)
    (c₂.root_avoids G hc₂ _ (fun _ hp => ((mem_survivingPaths G).mp hp).2.2))
    (fun _ hp => c₂.avoids G _ (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hp)
  exact (Finset.disjoint_union_right.mp hfan).2


/-- A selected star comes with all role protections needed for reuse as a
fresh anchor. The positive prefix protects the old reservoir root as well. -/
theorem exists_protected_star (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s q M H : ℕ) (hs : 0 < s) (x : A) (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G (s + 1) M x y)
    (hxF : x ∉ F) (hF : F.card ≤ H)
    (hmass : q * Δ ^ s < (M - H) * (Y.card - H)) :
    ∃ c : SuffixSelection G s 1 x (survivingPaths G (s + 1) x Y F),
    ∃ star : DegreeStar G q (c.pre (Fin.last s)) c.family,
      x ∉ star.support G ∧ Disjoint (star.support G) F ∧ star.leaves ⊆ Y := by
  classical
  obtain ⟨c, hc, ⟨star⟩⟩ := exists_reservoir_star G Δ hdeg s q M H x Y F hample hxF hF hmass
  refine ⟨c, star, ?_, ?_, ?_⟩
  · intro hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact c.root_ne_start G hc hs (fun _ hp => ((mem_survivingPaths G).mp hp).1) hx.symm
    · obtain ⟨p, hp, hpEnd⟩ := star.witness x hx
      exact c.avoids_start G hs (fun _ hp => ((mem_survivingPaths G).mp hp).1) hp
        ((mem_vertices p x).mpr ⟨_, hpEnd⟩)
  · apply Finset.disjoint_left.mpr
    intro v hv hvF
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact c.root_avoids G hc F (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hvF
    · obtain ⟨p, hp, hpEnd⟩ := star.witness v hv
      exact Finset.disjoint_left.mp (c.avoids G F
        (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hp)
        ((mem_vertices p v).mpr ⟨_, hpEnd⟩) hvF
  · exact star.leaves_palette G Y
      (fun _ hp => c.terminal_mem G Y (fun _ hp => ((mem_survivingPaths G).mp hp).2.1) hp)

/-- The zero-remainder parity-switch version: two genuinely disjoint stars,
not zero-length fans with falsely distinct terminal slots. -/
theorem exists_two_fresh_stars (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s q M H : ℕ) (hs : 0 < s) (x : A) (Y F : Finset A)
    (hample : ∀ y ∈ Y, Ample G (s + 1) M x y)
    (hxF : x ∉ F) (hbudget : F.card + q + 1 ≤ H)
    (hmass : q * Δ ^ s < (M - H) * (Y.card - H)) :
    ∃ c₁ : SuffixSelection G s 1 x (survivingPaths G (s + 1) x Y F),
    ∃ star₁ : DegreeStar G q (c₁.pre (Fin.last s)) c₁.family,
      x ∉ star₁.support G ∧ star₁.leaves ⊆ Y ∧
    ∃ c₂ : SuffixSelection G s 1 x
      (survivingPaths G (s + 1) x Y (F ∪ star₁.support G)),
    ∃ star₂ : DegreeStar G q (c₂.pre (Fin.last s)) c₂.family,
      Disjoint (star₂.support G) (star₁.support G) ∧ star₂.leaves ⊆ Y := by
  classical
  obtain ⟨c₁, star₁, hx₁, _, hY₁⟩ := exists_protected_star G Δ hdeg s q M H hs x Y F
    hample hxF (by omega) hmass
  have hF' : (F ∪ star₁.support G).card ≤ H := by
    apply (Finset.card_union_le _ _).trans
    rw [star₁.card_support G]
    omega
  obtain ⟨c₂, star₂, _, hd₂, hY₂⟩ := exists_protected_star G Δ hdeg s q M H hs x Y
    (F ∪ star₁.support G) hample (by simp [hxF, hx₁]) hF' hmass
  exact ⟨c₁, star₁, hx₁, hY₁, c₂, star₂, (Finset.disjoint_union_right.mp hd₂).2, hY₂⟩

end ProtectedStructures

section Constants

/-- The tuple, target, and forbidden budgets from the audited local lemma. -/
def tupleSize (k q : ℕ) : ℕ := 1 + q + k * q ^ 2

def targetSize (k q : ℕ) : ℕ := 2 * q + 2 + (k - 1) * q ^ 2

def forbiddenBudget (k j q : ℕ) : ℕ := targetSize k q + tupleSize k q + j + 5

/-- A common sufficient coefficient for stars and every fan depth up to `j`. -/
def fanConstant (j q : ℕ) : ℕ := q + (j - 1) * (q + (j - 1) * q ^ 2) + 1

theorem star_coefficient_le (j q : ℕ) : q ≤ fanConstant j q := by
  unfold fanConstant
  omega

theorem fan_coefficient_le {j l q : ℕ} (hl : l ≤ j - 1) :
    q - 1 + l * (q + l * q ^ 2) ≤ fanConstant j q := by
  have hprod := Nat.mul_le_mul hl
    (Nat.add_le_add_left (Nat.mul_le_mul_right (q ^ 2) hl) q)
  unfold fanConstant
  omega

theorem target_lt_budget (k j q : ℕ) : targetSize k q < forbiddenBudget k j q := by
  unfold forbiddenBudget
  omega

theorem two_structures_budget (k j q : ℕ) : tupleSize k q + q + 2 ≤ forbiddenBudget k j q := by
  unfold forbiddenBudget targetSize
  omega

/-- A division-free natural-number threshold for the pure local argument.
The hypothesis can be checked at `K*d` and then used at the actual maximum
degree `Δ`. It is a cross-multiplied palette-mass condition, not a real power. -/
theorem mass_from_degree_bound {j M H C Δ K d Y : ℕ}
    (hΔ : Δ ≤ K * d) (hY : 2 * H ≤ Y)
    (hmass : 2 * C * (K * d) ^ (j - 1) < (M - H) * Y) :
    C * Δ ^ (j - 1) < (M - H) * (Y - H) := by
  have hpow : Δ ^ (j - 1) ≤ (K * d) ^ (j - 1) := Nat.pow_le_pow_left hΔ _
  exact (Nat.mul_le_mul_left C hpow).trans_lt (mass_after_deletion hY hmass)

/-- Quotient/remainder data for the all-length completion interface. -/
theorem quotient_remainder {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    0 < k / j ∧ k % j < j ∧ k = (k / j) * j + k % j := by
  exact ⟨Nat.div_pos hjk hj, Nat.mod_lt k hj, by
    simpa [Nat.mul_comm] using (Nat.div_add_mod k j).symm⟩

end Constants

section ReservoirCopy

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- A complete finite-reservoir-to-copy theorem at the original link length
`k = j = s+1`. The second star is selected, not assumed. This theorem uses
ordinary ample fibers, protects both anchors and all old vertices, and returns
an actual non-induced copy. The all-length selectors and link completion above
also apply when a longer alternating-chain geometry is supplied. -/
theorem exists_copy_at_link_length (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s q M H : ℕ) (a x : A) (X Y : Finset A)
    (hinput : Input G (s + 1) M a X Y) (hx : x ∈ X)
    (hX : q + 1 ≤ X.card) (hH : X.card + 1 ≤ H)
    (hM : 2 * q + 2 + s * q ^ 2 < M)
    (hmass : q * Δ ^ s < (M - H) * (Y.card - H)) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) (s + 1)) G) := by
  classical
  let F := insert a (X.erase x)
  have hxF : x ∉ F := by
    simp [F, (hinput.roots_adj x hx).ne.symm]
  have hF : F.card ≤ H := by
    exact (Finset.card_insert_le _ _).trans
      ((Nat.add_le_add_right (Finset.card_erase_le (s := X) (a := x)) 1).trans hH)
  obtain ⟨c, hc, star⟩ := exists_reservoir_star G Δ hdeg s q M H x Y F
    (hinput.ample x hx) hxF hF hmass
  obtain ⟨star⟩ := star
  have hbF : c.pre (Fin.last s) ∉ F := c.root_avoids G hc F
    (fun p hp => ((mem_survivingPaths G).mp hp).2.2)
  have hpalette : star.leaves ⊆ Y := star.leaves_palette G Y
    (fun p hp => c.terminal_mem G Y
      (fun t ht => ((mem_survivingPaths G).mp ht).2.1) hp)
  have hqX : q ≤ (X.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨Uset, hUsub, hUc⟩ := Finset.exists_subset_card_eq hqX
  let u : Fin q ↪ A := enumerate Uset hUc
  let w : Fin q ↪ A := enumerate star.leaves star.card_leaves
  let b := c.pre (Fin.last s)
  change b ∉ F at hbF
  have huX (i : Fin q) : u i ∈ X := Finset.mem_of_mem_erase
    (hUsub (enumerate_mem Uset hUc i))
  have huF (i : Fin q) : u i ∈ F := Finset.mem_insert_of_mem
    (hUsub (enumerate_mem Uset hUc i))
  have hwS (t : Fin q) : w t ∈ star.leaves := enumerate_mem _ _ t
  have hwY (t : Fin q) : w t ∈ Y := hpalette (hwS t)
  have huw (i t : Fin q) : u i ≠ w t := by
    intro he
    exact Finset.disjoint_left.mp hinput.disjoint_classes (huX i) (he ▸ hwY t)
  have hua (i : Fin q) : u i ≠ a := (hinput.roots_adj _ (huX i)).ne.symm
  have hub (i : Fin q) : u i ≠ b := by
    intro he
    exact hbF (he ▸ huF i)
  have hwa (t : Fin q) : w t ≠ a := by
    intro he
    exact hinput.anchor_not_palette (he ▸ hwY t)
  have hwb (t : Fin q) : w t ≠ b := by
    intro he
    have hnot : b ∉ star.leaves := star.root_not_mem G
    exact hnot (he ▸ hwS t)
  have hab : a ≠ b := by
    intro he
    exact hbF (he ▸ Finset.mem_insert_self a (X.erase x))
  let branches : ((Fin q ⊕ Fin q) ⊕ Fin 2) ↪ A :=
    ⟨branchMap u w a b, branchMap_injective u w a b huw hua hub hwa hwb hab⟩
  apply exists_copy_of_ample G (AnchoredGraph.Complete q) (s + 1) M branches
  · intro i
    exact hinput.roots_adj _ (huX i)
  · intro t
    exact star.adjacent _ (hwS t)
  · intro e
    exact hinput.ample _ (huX e.val.1) _ (hwY e.val.2)
  · simpa [AnchoredGraph.card_complete_vertex, pow_two, two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hM


/-- Full finite-reservoir lifting for `j ≤ k < 2j`, with a positive remainder.
Here `j = s+l+1` and `k = j+l`. Together with `exists_copy_at_link_length`
this covers the entire first quotient block, including the zero-prefix case
`s = 0`. No fan or finite geometry is assumed in the input. -/
theorem exists_copy_with_short_remainder (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (s l q M H : ℕ) (hl : 0 < l) (a x : A) (X Y : Finset A)
    (hinput : Input G (s + (l + 1)) M a X Y) (hx : x ∈ X)
    (hX : q + 1 ≤ X.card) (hH : X.card + 1 ≤ H)
    (hM : 2 * q + 2 + (s + 2 * l) * q ^ 2 < M)
    (hmass : (q - 1 + l * (q + l * q ^ 2)) * Δ ^ (s + l) <
      (M - H) * (Y.card - H)) :
    Nonempty (SimpleGraph.Copy
      (AnchoredGraph.Tk (AnchoredGraph.Complete q) (s + (l + 1) + l)) G) := by
  classical
  let F := insert a (X.erase x)
  have hxF : x ∉ F := by simp [F, (hinput.roots_adj x hx).ne.symm]
  have hF : F.card ≤ H := (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right (Finset.card_erase_le (s := X) (a := x)) 1).trans hH)
  obtain ⟨c, hc, ⟨fan⟩⟩ := exists_reservoir_fan G Δ hdeg s l q M H hl x Y F
    (hinput.ample x hx) hxF hF hmass
  have hbF := c.root_avoids G hc F (fun p hp => ((mem_survivingPaths G).mp hp).2.2)
  have hqX : q ≤ (X.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨Uset, hUsub, hUc⟩ := Finset.exists_subset_card_eq hqX
  let u : Fin q ↪ A := enumerate Uset hUc
  have huX (t : Fin q) : u t ∈ X :=
    Finset.mem_of_mem_erase (hUsub (enumerate_mem Uset hUc t))
  apply exists_copy_of_fan G (s + (l + 1)) M (by omega) fan u a F
    (fun t => hinput.roots_adj _ (huX t))
    (fun t => Finset.mem_insert_of_mem (hUsub (enumerate_mem Uset hUc t)))
    (Finset.mem_insert_self _ _) hbF
    (fun p hp => c.avoids G F (fun t ht => ((mem_survivingPaths G).mp ht).2.2) hp)
  · intro z t
    apply hinput.ample _ (huX t)
    exact fan.terminal_mem G Y
      (fun p hp => c.terminal_mem G Y
        (fun p hp => ((mem_survivingPaths G).mp hp).2.1) hp) z t
  · have hc := AnchoredGraph.card_complete_vertex q (s + (l + 1) + l)
    have hlen : s + (l + 1) + l - 1 = s + 2 * l := by omega
    have he : 2 * q + 2 + (s + (l + 1) + l - 1) * q ^ 2 =
        2 * q + 2 + (s + 2 * l) * q ^ 2 := by rw [hlen]
    exact lt_of_eq_of_lt (hc.trans he) hM


/-- A parameter-facing version of the complete first quotient block. Only
natural-number palette mass and finite cardinality inequalities are used. -/
theorem exists_copy_first_block (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (k j q M H : ℕ) (hj : 0 < j) (hjk : j ≤ k) (hk : k < 2 * j)
    (a x : A) (X Y : Finset A) (R : Input G j M a X Y) (hx : x ∈ X)
    (hX : q + 1 ≤ X.card) (hH : X.card + 1 ≤ H)
    (hM : targetSize k q < M) (hY : 2 * H ≤ Y.card)
    (hmass : 2 * fanConstant j q * Δ ^ (j - 1) < (M - H) * Y.card) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) k) G) := by
  have hmass' := mass_after_deletion hY hmass
  by_cases hkj : k = j
  · subst k
    have hs : j - 1 + 1 = j := by omega
    have hcopy := exists_copy_at_link_length G Δ hdeg (j - 1) q M H a x X Y
      (by simpa only [hs] using R) hx hX hH hM
      ((Nat.mul_le_mul_right _ (star_coefficient_le j q)).trans_lt hmass')
    exact Eq.mp (congrArg (fun n => Nonempty
      (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) n) G)) hs) hcopy
  · let l := k - j
    let s := j - l - 1
    have hl : 0 < l := by dsimp [l]; omega
    have hlj : l ≤ j - 1 := by dsimp [l]; omega
    have hs : s + (l + 1) = j := by dsimp [s]; omega
    have hpow : s + l = j - 1 := by omega
    have hlength : s + (l + 1) + l = k := by dsimp [l] at *; omega
    have hM' : 2 * q + 2 + (s + 2 * l) * q ^ 2 < M := by
      have he : s + 2 * l = k - 1 := by omega
      simpa only [targetSize, he] using hM
    have hmass'' : (q - 1 + l * (q + l * q ^ 2)) * Δ ^ (s + l) <
        (M - H) * (Y.card - H) := by
      rw [hpow]
      exact (Nat.mul_le_mul_right _ (fan_coefficient_le hlj)).trans_lt hmass'
    have hcopy := exists_copy_with_short_remainder G Δ hdeg s l q M H hl a x X Y
      (by simpa only [hs] using R) hx hX hH hM' hmass''
    exact Eq.mp (congrArg (fun n => Nonempty
      (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) n) G)) hlength) hcopy

/-- Audited `S,H,C` budgets, with the scalar density assumptions replaced by
their usable division-free natural-number palette-mass condition. This is an
unconditional reservoir theorem on the range `j ≤ k < 2j`; for larger `k`
use the explicit geometry interface `complete_chain_from_reservoir`. -/
theorem exists_copy_first_block_budget (K d k j q M : ℕ)
    (hdeg : ∀ v, G.degree v ≤ K * d) (hj : 0 < j) (hjk : j ≤ k) (hk : k < 2 * j)
    (a x : A) (X Y : Finset A) (R : Input G j M a X Y) (hx : x ∈ X)
    (hX : X.card = tupleSize k q) (hM : forbiddenBudget k j q < M)
    (hY : 2 * forbiddenBudget k j q ≤ Y.card)
    (hmass : 2 * fanConstant j q * (K * d) ^ (j - 1) <
      (M - forbiddenBudget k j q) * Y.card) :
    Nonempty (SimpleGraph.Copy (AnchoredGraph.Tk (AnchoredGraph.Complete q) k) G) := by
  apply exists_copy_first_block G (K * d) hdeg k j q M (forbiddenBudget k j q)
    hj hjk hk a x X Y R hx _ _ ((target_lt_budget k j q).trans hM) hY hmass
  · rw [hX]
    unfold tupleSize
    omega
  · rw [hX]
    unfold forbiddenBudget
    omega

end ReservoirCopy

end Reservoir
