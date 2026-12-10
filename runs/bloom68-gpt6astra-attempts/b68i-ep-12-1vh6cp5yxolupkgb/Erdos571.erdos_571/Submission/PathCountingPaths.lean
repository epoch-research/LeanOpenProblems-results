import Submission.PathCounting

/-! Ordered injective paths, their finite fibres, and weighted last-edge pruning. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset
attribute [local instance] Classical.propDecidable

/-- An ordered simple path, represented by its vertices (not by a walk quotient). -/
def OrderedPath {V : Type*} (G : SimpleGraph V) (j : ℕ) :=
  {p : Fin (j + 1) → V // Function.Injective p ∧
    ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)}

namespace OrderedPath

variable {V : Type*} {G : SimpleGraph V} {j : ℕ}

instance : CoeFun (OrderedPath G j) (fun _ => Fin (j + 1) → V) := ⟨Subtype.val⟩

instance [Finite V] : Finite (OrderedPath G j) :=
  inferInstanceAs (Finite {p : Fin (j + 1) → V // _})

noncomputable instance [Finite V] : Fintype (OrderedPath G j) := Fintype.ofFinite _

@[ext] theorem ext {p q : OrderedPath G j} (h : ∀ i, p i = q i) : p = q :=
  Subtype.ext (funext h)

theorem injective (p : OrderedPath G j) : Function.Injective p := p.property.1

theorem adj (p : OrderedPath G j) (i : Fin j) :
    G.Adj (p i.castSucc) (p i.succ) := p.property.2 i

def first (p : OrderedPath G j) : V := p 0

def last (p : OrderedPath G j) : V := p (Fin.last j)

/-- Contiguous subpaths, including length zero. -/
def segment (p : OrderedPath G j) (a m : ℕ) (h : a + m ≤ j) : OrderedPath G m :=
  ⟨fun i => p ⟨a + i.val, by omega⟩,
    (fun i i' hh => Fin.ext (by have := congrArg Fin.val (p.injective hh); dsimp at this; omega)),
    fun i => by
      have hi : a + i.val < j := by omega
      exact p.adj ⟨a + i.val, hi⟩⟩

@[simp] theorem segment_apply (p : OrderedPath G j) (a m : ℕ) (h : a + m ≤ j)
    (i : Fin (m + 1)) : p.segment a m h i = p ⟨a + i.val, by omega⟩ := rfl

/-- Delete the final edge. -/
def init (p : OrderedPath G (j + 1)) : OrderedPath G j :=
  ⟨fun i => p i.castSucc,
    p.injective.comp (Fin.castSucc_injective _),
    fun i => p.adj i.castSucc⟩

@[simp] theorem prefix_apply (p : OrderedPath G (j + 1)) (i : Fin (j + 1)) :
    p.init i = p i.castSucc := rfl

@[simp] theorem first_prefix (p : OrderedPath G (j + 1)) : p.init.first = p.first := rfl

theorem last_edge (p : OrderedPath G (j + 1)) : G.Adj p.init.last p.last :=
  p.adj (Fin.last j)

/-- A prefix and the last vertex uniquely specify an ordered path. -/
theorem prefix_last_injective :
    Function.Injective (fun p : OrderedPath G (j + 1) => (p.init, p.last)) := by
  intro p q hh
  apply ext
  intro i
  induction i using Fin.lastCases with
  | last => exact congrArg Prod.snd hh
  | cast i => exact congrArg (fun r : OrderedPath G j => r i) (congrArg Prod.fst hh)

/-- Cutting a path at a specified position loses no information. -/
theorem segments_injective (a b : ℕ) :
    Function.Injective (fun p : OrderedPath G (a + b) =>
      (p.segment 0 a (by omega), p.segment a b (by omega))) := by
  intro p q hh
  apply ext
  intro i
  by_cases hi : i.val ≤ a
  · have h := congrArg (fun r : OrderedPath G a => r ⟨i.val, by omega⟩)
      (congrArg Prod.fst hh)
    simpa [segment] using h
  · have h := congrArg (fun r : OrderedPath G b => r ⟨i.val - a, by omega⟩)
      (congrArg Prod.snd hh)
    have he : a + (i.val - a) = i.val := by omega
    simpa [segment, he] using h

end OrderedPath

/-- All ordered paths starting in a prescribed set. -/
noncomputable def pathsFrom {V : Type*} [Fintype V] (G : SimpleGraph V)
    (j : ℕ) (X : Finset V) : Finset (OrderedPath G j) :=
  Finset.univ.filter (fun p => p.first ∈ X)

@[simp] theorem mem_pathsFrom {V : Type*} [Fintype V] (G : SimpleGraph V)
    (j : ℕ) (X : Finset V) (p : OrderedPath G j) :
    p ∈ pathsFrom G j X ↔ p.first ∈ X := by simp [pathsFrom]

/-- Greedy maximum-degree upper count; simple paths are only a subfamily of walks. -/
theorem card_pathsFrom_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) (j : ℕ) (X : Finset V) :
    (pathsFrom G j X).card ≤ X.card * Δ ^ j := by
  classical
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    apply Finset.card_le_card_of_injOn OrderedPath.first
    · intro p hp
      exact (mem_pathsFrom _ _ _ _).mp hp
    · intro p hp q hq hh
      apply OrderedPath.ext
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      simpa [hi, OrderedPath.first] using hh
  | succ j ih =>
    have hfib : ∀ q ∈ pathsFrom G j X,
        ((pathsFrom G (j + 1) X).filter (fun p => p.init = q)).card ≤ Δ := by
      intro q hq
      apply le_trans (Finset.card_le_card_of_injOn OrderedPath.last ?_ ?_) (hΔ q.last)
      · intro p hp
        have hh := (Finset.mem_filter.mp hp).2
        change p.last ∈ G.neighborFinset q.last
        simpa only [SimpleGraph.mem_neighborFinset, ← hh] using p.last_edge
      · intro p hp p' hp' hh
        apply OrderedPath.prefix_last_injective
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) hh
    have hh := card_le_mul_of_fibres (pathsFrom G (j + 1) X) (pathsFrom G j X)
      OrderedPath.init Δ (by simp only [mem_pathsFrom, OrderedPath.first_prefix]; exact fun _ hh => hh) hfib
    calc
      (pathsFrom G (j + 1) X).card ≤ (pathsFrom G j X).card * Δ := hh
      _ ≤ (X.card * Δ ^ j) * Δ := Nat.mul_le_mul_right Δ ih
      _ = X.card * Δ ^ (j + 1) := by rw [pow_succ, mul_assoc]

/-- A bound on fibres indexed by both the first and the last vertex gives the
`|X| D` bound needed for the final-vertex deletion charge. -/
theorem prefix_tip_fibre_le {V Q : Type*} [DecidableEq V] [DecidableEq Q]
    (T : Finset Q) (X : Finset V) (first tip : Q → V) (D : ℕ)
    (hfirst : ∀ q ∈ T, first q ∈ X)
    (hlight : ∀ x z, (T.filter (fun q => first q = x ∧ tip q = z)).card ≤ D)
    (z : V) : (T.filter (fun q => tip q = z)).card ≤ X.card * D := by
  classical
  apply card_le_mul_of_fibres _ X first D
  · intro q hq
    exact hfirst q (mem_filter.mp hq).1
  · intro x hx
    simpa [Finset.filter_filter, and_comm, and_left_comm, and_assoc] using hlight x z

/-- The audited last-edge estimate (including path weights) for actual ordered
paths.  The hypothesis concerns only proper prefixes; no bound on the number
of penultimate vertices is made. -/
theorem ordered_paths_last_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j Δ d D : ℕ)
    (P : Finset (OrderedPath G (j + 1))) (S X Y : Finset V)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (hdeg : DegenerateOn G d S)
    (hfirst : ∀ p ∈ P, p.first ∈ X)
    (hlast : ∀ p ∈ P, p.last ∈ Y)
    (hend : ∀ p ∈ P, p.init.last ∈ S ∧ p.last ∈ S)
    (hlight : ∀ x z,
      ((P.image OrderedPath.init).filter (fun q => q.first = x ∧ q.last = z)).card ≤ D) :
    P.card ≤ d * X.card * (Δ ^ j + D * Y.card) := by
  classical
  let T := P.image OrderedPath.init
  have hpre : ∀ p ∈ P, p.init ∈ T := fun p hp => mem_image_of_mem _ hp
  have hfst : ∀ q ∈ T, q.first ∈ X := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact hfirst p hp
  have hcard : T.card ≤ X.card * Δ ^ j := by
    apply le_trans (Finset.card_le_card ?_) (card_pathsFrom_le G Δ hΔ j X)
    intro q hq
    exact (mem_pathsFrom _ _ _ _).mpr (hfst q hq)
  have hh := weighted_last_edge_bound G S P T Y OrderedPath.init OrderedPath.last
    OrderedPath.last d (X.card * D) hdeg hpre hlast
    (fun p hp => ⟨(hend p hp).1, (hend p hp).2, p.last_edge⟩)
    OrderedPath.prefix_last_injective.injOn
    (prefix_tip_fibre_le T X OrderedPath.first OrderedPath.last D hfst hlight)
  calc
    P.card ≤ d * (T.card + Y.card * (X.card * D)) := hh
    _ ≤ d * (X.card * Δ ^ j + Y.card * (X.card * D)) := by gcongr
    _ = d * X.card * (Δ ^ j + D * Y.card) := by ring

/-- The maximum-degree form of the two deletion charges. -/
theorem ordered_paths_last_edge_bound_maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j Δ d D : ℕ)
    (P : Finset (OrderedPath G (j + 1))) (S X Y : Finset V)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hdeg : DegenerateOn G d S)
    (hfirst : ∀ p ∈ P, p.first ∈ X) (hlast : ∀ p ∈ P, p.last ∈ Y)
    (hend : ∀ p ∈ P, p.init.last ∈ S ∧ p.last ∈ S)
    (hlight : ∀ x z,
      ((P.image OrderedPath.init).filter (fun q => q.first = x ∧ q.last = z)).card ≤ D)
    (hX : X.card ≤ Δ) (hY : Y.card ≤ Δ ^ j) :
    P.card ≤ d * (1 + D) * Δ ^ (j + 1) := by
  calc
    P.card ≤ d * X.card * (Δ ^ j + D * Y.card) :=
      ordered_paths_last_edge_bound G j Δ d D P S X Y hΔ hdeg hfirst hlast hend hlight
    _ ≤ d * Δ * (Δ ^ j + D * Δ ^ j) := by gcongr
    _ = d * (1 + D) * Δ ^ (j + 1) := by rw [pow_succ]; ring

/-- Large weighted path mass forces a core of the **host graph**, avoiding any
vertices omitted from `S`. This is the last-edge pruning conclusion used in
root exchange. -/
theorem core_of_many_ordered_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j Δ d D : ℕ)
    (P : Finset (OrderedPath G (j + 1))) (S X Y : Finset V)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (hfirst : ∀ p ∈ P, p.first ∈ X) (hlast : ∀ p ∈ P, p.last ∈ Y)
    (hend : ∀ p ∈ P, p.init.last ∈ S ∧ p.last ∈ S)
    (hlight : ∀ x z,
      ((P.image OrderedPath.init).filter (fun q => q.first = x ∧ q.last = z)).card ≤ D)
    (hX : X.card ≤ Δ) (hY : Y.card ≤ Δ ^ j)
    (hmass : d * (1 + D) * Δ ^ (j + 1) < P.card) :
    ∃ C ⊆ S, C.Nonempty ∧ ∀ v ∈ C, d < (C.filter (G.Adj v)).card := by
  classical
  by_contra hh
  have hdeg : DegenerateOn G d S := by
    intro C hCS hC
    by_contra h
    push Not at h
    exact hh ⟨C, hCS, hC, h⟩
  exact (not_lt_of_ge (ordered_paths_last_edge_bound_maxDegree G j Δ d D P S X Y
    hΔ hdeg hfirst hlast hend hlight hX hY)) hmass

/-- Forbidden-penultimate-vertex deletion counts prefix fibres, not endpoint
fibres and not the number of penultimate vertices in the host. -/
theorem forbidden_penultimate_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j Δ D : ℕ)
    (P : Finset (OrderedPath G (j + 1))) (X Z : Finset V)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (hfirst : ∀ p ∈ P, p.first ∈ X)
    (hlight : ∀ x z,
      ((P.image OrderedPath.init).filter (fun q => q.first = x ∧ q.last = z)).card ≤ D) :
    (P.filter (fun p => p.init.last ∈ Z)).card ≤ Z.card * X.card * D * Δ := by
  classical
  let T := P.image OrderedPath.init
  have hfst : ∀ q ∈ T, q.first ∈ X := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact hfirst p hp
  have hfib := prefix_tip_fibre_le T X OrderedPath.first OrderedPath.last D hfst hlight
  have hh : (P.filter (fun p => p.init.last ∈ Z)).card ≤ Z.card * (X.card * D * Δ) := by
    apply card_le_mul_of_fibres _ Z (fun p => p.init.last) (X.card * D * Δ)
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro z hz
      let Pz := (P.filter (fun p => p.init.last ∈ Z)).filter (fun p => p.init.last = z)
      have hb : Pz.card ≤ (T.filter (fun q => q.last = z)).card * Δ := by
        apply card_le_mul_of_fibres Pz (T.filter (fun q => q.last = z)) OrderedPath.init Δ
        · intro p hp
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp (mem_filter.mp hp).1).1,
            (mem_filter.mp hp).2⟩
        · intro q hq
          apply le_trans (Finset.card_le_card_of_injOn OrderedPath.last ?_ ?_) (hΔ q.last)
          · intro p hp
            change p.last ∈ G.neighborFinset q.last
            simpa only [SimpleGraph.mem_neighborFinset, ← (mem_filter.mp hp).2] using p.last_edge
          · intro p hp p' hp' heq
            exact OrderedPath.prefix_last_injective
              (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) heq)
      exact hb.trans (Nat.mul_le_mul_right Δ (hfib z))
  exact hh.trans_eq (by ring)

end Turan.PathCounting
