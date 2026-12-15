import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Path families and full regular shrubs

A path from a specified start is represented by the list of vertices *after*
the start. `Shrub G h i` is an injectively labelled full `h`-ary tree of depth
`i`. The extraction lemma preserves membership of every root-to-leaf path in
an arbitrary prescribed finite family, not just the set of endpoints.
-/

namespace Apex

open Finset Function SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

variable {V : Type*}

/-- A simple ordered path of length `i`, storing the `i` vertices after `x`. -/
structure PathFrom (G : SimpleGraph V) (x : V) (i : ℕ) (p : List V) : Prop where
  length_eq : p.length = i
  nodup : (x :: p).Nodup
  chain : (x :: p).IsChain G.Adj

namespace PathFrom

@[simp] theorem nil (G : SimpleGraph V) (x : V) : PathFrom G x 0 [] :=
  ⟨rfl, by simp, by simp⟩

@[simp] theorem cons_iff {G : SimpleGraph V} {x y : V} {i : ℕ} {p : List V} :
    PathFrom G x (i + 1) (y :: p) ↔ G.Adj x y ∧ x ∉ y :: p ∧ PathFrom G y i p := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp h.nodup
    obtain ⟨h₃, h₄⟩ := List.isChain_cons_cons.mp h.chain
    exact ⟨h₃, h₁, ⟨by simpa using h.length_eq, h₂, h₄⟩⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by simp [h₃.length_eq], List.nodup_cons.mpr ⟨h₂, h₃.nodup⟩,
      List.isChain_cons_cons.mpr ⟨h₁, h₃.chain⟩⟩

/-- The distinct suffix lists of paths whose first vertex after the start is `y`. -/
noncomputable def branch (P : Finset (List V)) (y : V) : Finset (List V) :=
  (P.filter (fun p ↦ p.head? = some y)).image List.tail

@[simp] theorem mem_branch {P : Finset (List V)} {y : V} {p : List V} :
    p ∈ branch P y ↔ y :: p ∈ P := by
  simp only [branch, mem_image, mem_filter]
  constructor
  · rintro ⟨l, ⟨hl, hy⟩, rfl⟩
    obtain ⟨q, rfl⟩ := List.head?_eq_some_iff.mp hy
    exact hl
  · intro h
    exact ⟨y :: p, ⟨h, rfl⟩, rfl⟩

/-- Splitting an ordered path into two consecutive paths, in the tail-list
representation. The second root is the last vertex of the first segment. -/
theorem append_parts {G : SimpleGraph V} {x : V} {p q : List V} {a b : ℕ}
    (hp : p.length = a) (h : PathFrom G x (a+b) (p ++ q)) :
    PathFrom G x a p ∧ PathFrom G (p.getLastD x) b q := by
  induction p generalizing x a with
  | nil =>
    have ha : a = 0 := hp.symm
    subst a
    exact ⟨nil G x, by simpa using h⟩
  | cons y p ih =>
    have ha : a = p.length + 1 := hp.symm
    subst a
    have h' : PathFrom G x ((p.length+b)+1) (y :: (p ++ q)) := by
      simpa only [List.cons_append, List.length_cons, Nat.succ_add] using h
    obtain ⟨hxy, hx, hs⟩ := cons_iff.mp h'
    obtain ⟨hpre, hsuf⟩ := ih rfl hs
    refine ⟨cons_iff.mpr ⟨hxy, ?_, hpre⟩, ?_⟩
    · intro hmem
      exact hx (by simpa only [List.cons_append] using List.mem_append_left q hmem)
    · simpa only [List.getLastD_cons] using hsuf

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Finite first-step bucketing at the start of a positive-length path. -/
theorem card_le_sum_branch {x : V} {i : ℕ} {P : Finset (List V)}
    (hP : ∀ p ∈ P, PathFrom G x (i + 1) p) :
    P.card ≤ ∑ y ∈ G.neighborFinset x, (branch P y).card := by
  let B (y : V) := (branch P y).image (List.cons y)
  have hsub : P ⊆ (G.neighborFinset x).biUnion B := by
    intro p hp
    have h := hP p hp
    cases p with
    | nil => simpa using h.length_eq
    | cons y t =>
      exact mem_biUnion.mpr ⟨y, (G.mem_neighborFinset x y).mpr (cons_iff.mp h).1,
        mem_image.mpr ⟨t, mem_branch.mpr hp, rfl⟩⟩
  calc
    P.card ≤ ((G.neighborFinset x).biUnion B).card := card_le_card hsub
    _ ≤ ∑ y ∈ G.neighborFinset x, (B y).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun _ _ ↦ card_image_le

/-- All families of length `i` paths from one vertex have size at most `Δ^i`. -/
theorem card_le_pow {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (i : ℕ) {x : V}
    {P : Finset (List V)} (hP : ∀ p ∈ P, PathFrom G x i p) : P.card ≤ Δ ^ i := by
  induction i generalizing x P with
  | zero =>
    simpa using (card_le_card (t := ({[]} : Finset (List V))) (fun p hp ↦
      mem_singleton.mpr (List.length_eq_zero_iff.mp (hP p hp).length_eq)))
  | succ i ih =>
    calc
      _ ≤ ∑ y ∈ G.neighborFinset x, (branch P y).card := card_le_sum_branch hP
      _ ≤ ∑ _y ∈ G.neighborFinset x, Δ ^ i := sum_le_sum fun y _ ↦
        ih (fun p hp ↦ (cons_iff.mp (hP (y :: p) (mem_branch.mp hp))).2.2)
      _ ≤ Δ ^ (i + 1) := by
        rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, pow_succ']
        exact Nat.mul_le_mul_right _ (hΔ x)

private theorem card_pin_first_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (i : ℕ) {x v : V}
    {P : Finset (List V)} (hP : ∀ p ∈ P, PathFrom G x (i + 1) p)
    (hpin : ∀ p ∈ P, p[0]? = some v) : P.card ≤ Δ ^ i := by
  have hsub : P ⊆ (branch P v).image (List.cons v) := by
    intro p hp
    cases p with
    | nil => simpa using (hP _ hp).length_eq
    | cons y p =>
      have hy : y = v := by simpa using hpin _ hp
      subst y
      exact mem_image.mpr ⟨p, mem_branch.mpr hp, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans
    (card_le_pow hΔ i fun p hp ↦ (cons_iff.mp (hP _ (mem_branch.mp hp))).2.2))

/-- Pinning one list coordinate (a positive path position) saves one factor `Δ`.
The pin is zero-indexed in the stored tail. -/
theorem card_pin_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (i : ℕ) {x v : V}
    {P : Finset (List V)} (hP : ∀ p ∈ P, PathFrom G x (i + 1) p)
    {k : ℕ} (hk : k ≤ i) (hpin : ∀ p ∈ P, p[k]? = some v) : P.card ≤ Δ ^ i := by
  induction i generalizing x k P with
  | zero =>
    have hk' : k = 0 := by omega
    subst k
    exact card_pin_first_le hΔ 0 hP hpin
  | succ i ih =>
    cases k with
    | zero => exact card_pin_first_le hΔ (i+1) hP hpin
    | succ k =>
      calc
        _ ≤ ∑ y ∈ G.neighborFinset x, (branch P y).card := card_le_sum_branch hP
        _ ≤ ∑ _y ∈ G.neighborFinset x, Δ ^ i := sum_le_sum fun y _ ↦
          ih (k := k) (fun p hp ↦ (cons_iff.mp (hP (y :: p) (mem_branch.mp hp))).2.2)
            (by omega) (fun p hp ↦ by simpa using hpin (y :: p) (mem_branch.mp hp))
        _ ≤ Δ ^ (i + 1) := by
          rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, pow_succ']
          exact Nat.mul_le_mul_right _ (hΔ x)

/-- Deleting all paths that hit `W` after the root costs at most the
single-position bound summed over the pins and the positions. -/
theorem card_meets_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (i : ℕ) {x : V}
    {P : Finset (List V)} (hP : ∀ p ∈ P, PathFrom G x i p) (W : Finset V) :
    (P.filter (fun p ↦ ∃ v ∈ W, v ∈ p)).card ≤ i * W.card * Δ ^ (i - 1) := by
  cases i with
  | zero =>
    rw [show P.filter (fun p ↦ ∃ v ∈ W, v ∈ p) = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun p hp ↦ by
        obtain ⟨hp, v, _, hv⟩ := mem_filter.mp hp
        rw [List.length_eq_zero_iff.mp (hP p hp).length_eq] at hv
        exact List.not_mem_nil hv)]
    simp
  | succ i =>
    let B (v : V) (k : Fin (i+1)) := P.filter (fun p ↦ p[k.val]? = some v)
    have hcov : P.filter (fun p ↦ ∃ v ∈ W, v ∈ p) ⊆
        W.biUnion (fun v ↦ univ.biUnion (B v)) := by
      intro p hp
      obtain ⟨hp, v, hv, hvp⟩ := mem_filter.mp hp
      obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hvp
      have hk' : k < i+1 := by rwa [← (hP p hp).length_eq]
      refine mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨⟨k, hk'⟩, mem_univ _, ?_⟩⟩
      exact mem_filter.mpr ⟨hp, (List.getElem?_eq_getElem hk).trans (congrArg some e)⟩
    have hB (v : V) (k : Fin (i+1)) : (B v k).card ≤ Δ ^ i :=
      card_pin_le hΔ i (fun p hp ↦ hP p (mem_filter.mp hp).1) (by omega)
        (fun _ hp ↦ (mem_filter.mp hp).2)
    calc
      _ ≤ (W.biUnion (fun v ↦ univ.biUnion (B v))).card := card_le_card hcov
      _ ≤ ∑ v ∈ W, (univ.biUnion (B v)).card := card_biUnion_le
      _ ≤ ∑ v ∈ W, ∑ k : Fin (i+1), (B v k).card := sum_le_sum fun _ _ ↦ card_biUnion_le
      _ ≤ ∑ _v ∈ W, ∑ _k : Fin (i+1), Δ ^ i := sum_le_sum fun v _ ↦ sum_le_sum fun k _ ↦ hB v k
      _ = _ := by simp [mul_comm, mul_left_comm]

/-- A heavy family at one start has a large first-neighbour fibre. -/
theorem exists_branch_of_le {Δ m : ℕ} (hΔ₀ : 0 < Δ) (hm : 0 < m)
    (hΔ : ∀ v, G.degree v ≤ Δ) {x : V} {i : ℕ} {P : Finset (List V)}
    (hP : ∀ p ∈ P, PathFrom G x (i + 1) p) (hlarge : Δ * m ≤ P.card) :
    ∃ y, G.Adj x y ∧ m ≤ (branch P y).card := by
  by_contra! h
  have hbound : P.card ≤ Δ * (m - 1) := calc
    _ ≤ ∑ y ∈ G.neighborFinset x, (branch P y).card := card_le_sum_branch hP
    _ ≤ ∑ _y ∈ G.neighborFinset x, (m - 1) := sum_le_sum fun y hy ↦ by
      have := h y ((G.mem_neighborFinset x y).mp hy)
      omega
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (hΔ x)
  exact (not_lt_of_ge (hlarge.trans hbound)) (Nat.mul_lt_mul_of_pos_left (by omega) hΔ₀)

/-- Quantitative prefix fixing. All returned suffixes extend the same chosen
prefix and remain distinct under that extension, including when `a=0`. -/
theorem exists_suffix_family {Δ m : ℕ} (hΔ₀ : 0 < Δ) (hm : 0 < m)
    (hΔ : ∀ v, G.degree v ≤ Δ) (a b : ℕ) {x : V} {P : Finset (List V)}
    (hP : ∀ p ∈ P, PathFrom G x (a+b) p) (hlarge : Δ^a * m ≤ P.card) :
    ∃ pre : List V, ∃ Q : Finset (List V), PathFrom G x a pre ∧ m ≤ Q.card ∧
      ∀ q ∈ Q, pre ++ q ∈ P ∧ PathFrom G (pre.getLastD x) b q := by
  induction a generalizing x P with
  | zero =>
    exact ⟨[], P, nil G x, by simpa using hlarge,
      fun q hq ↦ ⟨hq, by simpa using hP q hq⟩⟩
  | succ a ih =>
    have hP' (p : List V) (hp : p ∈ P) : PathFrom G x ((a+b)+1) p := by
      simpa only [Nat.succ_add] using hP p hp
    obtain ⟨y, hxy, hy⟩ := exists_branch_of_le hΔ₀ (Nat.mul_pos (Nat.pow_pos hΔ₀) hm)
      hΔ hP' (by simpa only [pow_succ', Nat.mul_assoc] using hlarge)
    obtain ⟨pre,Q,hpre,hQ,hsub⟩ := ih
      (fun q hq ↦ (cons_iff.mp (hP' _ (mem_branch.mp hq))).2.2) hy
    obtain ⟨q,hq⟩ := card_pos.mp (hm.trans_le hQ)
    have hx := (cons_iff.mp (hP' _ (mem_branch.mp (hsub q hq).1))).2.1
    refine ⟨y :: pre,Q,cons_iff.mpr ⟨hxy, ?_, hpre⟩,hQ, ?_⟩
    · intro hmem
      exact hx (by simpa only [List.cons_append] using List.mem_append_left q hmem)
    · intro r hr
      exact ⟨mem_branch.mp (hsub r hr).1, by simpa only [List.getLastD_cons] using (hsub r hr).2⟩


end PathFrom

/-- Label set of the vertices of a full `h`-ary tree of depth `i`. At positive
depth, `none` is the root and `some (a,s)` is site `s` in branch `a`. -/
def Site (h : ℕ) : ℕ → Type
  | 0 => PUnit
  | i + 1 => Option (Fin h × Site h i)

/-- Labels for root-to-leaf routes, one choice at every nonterminal level. -/
def Thread (h : ℕ) : ℕ → Type
  | 0 => PUnit
  | i + 1 => Fin h × Thread h i

instance siteFintype (h : ℕ) : (i : ℕ) → Fintype (Site h i)
  | 0 => inferInstanceAs (Fintype PUnit)
  | i + 1 => by
    letI := siteFintype h i
    exact inferInstanceAs (Fintype (Option (Fin h × Site h i)))

instance threadFintype (h : ℕ) : (i : ℕ) → Fintype (Thread h i)
  | 0 => inferInstanceAs (Fintype PUnit)
  | i + 1 => by
    letI := threadFintype h i
    exact inferInstanceAs (Fintype (Fin h × Thread h i))

instance threadDecidableEq (h : ℕ) : (i : ℕ) → DecidableEq (Thread h i)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | i + 1 => by
    letI := threadDecidableEq h i
    exact inferInstanceAs (DecidableEq (Fin h × Thread h i))

namespace Site

/-- Total number of sites, including the root. -/
def size (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => h * size h i + 1

@[simp] theorem card (h i : ℕ) : Fintype.card (Site h i) = size h i := by
  induction i with
  | zero => exact Fintype.card_punit
  | succ i ih =>
    change Fintype.card (Option (Fin h × Site h i)) = _
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ih]
    rfl

/-- The root site. -/
def root (h : ℕ) : (i : ℕ) → Site h i
  | 0 => PUnit.unit
  | _ + 1 => none

/-- Embed a child branch's sites. -/
def child {h i : ℕ} (a : Fin h) (s : Site h i) : Site h (i + 1) := some (a, s)

/-- The site at the end of a thread. -/
def leaf (h : ℕ) : (i : ℕ) → Thread h i → Site h i
  | 0, _ => root h 0
  | i + 1, t =>
    let t : Fin h × Thread h i := t
    child t.1 (leaf h i t.2)

end Site

namespace Thread

@[simp] theorem card (h i : ℕ) : Fintype.card (Thread h i) = h ^ i := by
  induction i with
  | zero => exact Fintype.card_punit
  | succ i ih =>
    change Fintype.card (Fin h × Thread h i) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

/-- One thread when the branching width is positive. -/
def first {h : ℕ} (hh : 0 < h) : (i : ℕ) → Thread h i
  | 0 => PUnit.unit
  | i + 1 => (⟨0, hh⟩, first hh i)

/-- Ordered list of the images of the sites on a thread, including the root. -/
def track (h : ℕ) : (i : ℕ) → (Site h i → V) → Thread h i → List V
  | 0, f, _ => [f (Site.root h 0)]
  | i + 1, f, t =>
    let t : Fin h × Thread h i := t
    f (Site.root h (i+1)) :: track h i (fun s ↦ f (Site.child t.1 s)) t.2

theorem track_eq_cons {h i : ℕ} (f : Site h i → V) (t : Thread h i) :
    track h i f t = f (Site.root h i) :: (track h i f t).tail := by
  cases i <;> rfl

theorem track_getLastD {h i : ℕ} (f : Site h i → V) (t : Thread h i) (x : V) :
    (track h i f t).getLastD x = f (Site.leaf h i t) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    change (f (Site.root h (i+1)) :: track h i _ _).getLastD x = _
    rw [List.getLastD_cons, ih]
    rfl

/-- At positive width, every site belongs to some root-to-leaf route. -/
theorem exists_track_mem {h i : ℕ} (hh : 0 < h) (f : Site h i → V) (s : Site h i) :
    ∃ t : Thread h i, f s ∈ track h i f t := by
  induction i with
  | zero =>
    cases s
    exact ⟨PUnit.unit, by simp [track, Site.root]⟩
  | succ i ih =>
    change Option (Fin h × Site h i) at s
    rcases s with _ | ⟨a,s⟩
    · exact ⟨first hh (i+1), List.mem_cons_self⟩
    · obtain ⟨t, ht⟩ := ih (fun s ↦ f (Site.child a s)) s
      exact ⟨(a,t), List.mem_cons_of_mem _ ht⟩

end Thread

/-- An adjacency-respecting labelling of the abstract shrub. -/
def ShrubEdges (G : SimpleGraph V) (h : ℕ) : (i : ℕ) → (Site h i → V) → Prop
  | 0, _ => True
  | i + 1, f => ∀ a : Fin h,
    G.Adj (f (Site.root h (i+1))) (f (Site.child a (Site.root h i))) ∧
    ShrubEdges G h i (fun s ↦ f (Site.child a s))

/-- A full regular rooted tree injected into the host graph. Extra host edges
are permitted. -/
structure Shrub (G : SimpleGraph V) (h i : ℕ) where
  label : Site h i ↪ V
  edges : ShrubEdges G h i label

namespace Shrub

variable {G : SimpleGraph V} {h i : ℕ}

/-- Root image. -/
def top (T : Shrub G h i) : V := T.label (Site.root h i)

/-- Terminal image of a chosen thread. -/
def leaf (T : Shrub G h i) (t : Thread h i) : V := T.label (Site.leaf h i t)

/-- The path tail after the root along the chosen thread. -/
def tail (T : Shrub G h i) (t : Thread h i) : List V :=
  (Thread.track h i T.label t).tail

theorem top_cons_tail (T : Shrub G h i) (t : Thread h i) :
    T.top :: T.tail t = Thread.track h i T.label t := (Thread.track_eq_cons _ _).symm

@[simp] theorem tail_getLastD (T : Shrub G h i) (t : Thread h i) :
    (T.tail t).getLastD T.top = T.leaf t := by
  change (T.tail t).getLastD T.top = T.label (Site.leaf h i t)
  rw [← List.getLastD_cons (a := T.top), top_cons_tail, Thread.track_getLastD]

/-- The host vertices actually used by the embedding. -/
noncomputable def used (T : Shrub G h i) : Finset V := univ.map T.label

@[simp] theorem mem_used {T : Shrub G h i} {v : V} :
    v ∈ T.used ↔ ∃ s, T.label s = v := by simp [used]

@[simp] theorem card_used (T : Shrub G h i) : T.used.card = Site.size h i := by simp [used]

theorem exists_track_mem (T : Shrub G h i) (hh : 0 < h) {v : V} (hv : v ∈ T.used) :
    ∃ t : Thread h i, v ∈ T.top :: T.tail t := by
  obtain ⟨s, rfl⟩ := mem_used.mp hv
  simpa only [top_cons_tail] using Thread.exists_track_mem hh T.label s

/-- The height-zero shrub is a single vertex. -/
def singleton (G : SimpleGraph V) (h : ℕ) (x : V) : Shrub G h 0 where
  label := ⟨fun _ ↦ x, fun a b _ ↦ @Subsingleton.elim PUnit _ a b⟩
  edges := trivial

@[simp] theorem singleton_top (G : SimpleGraph V) (h : ℕ) (x : V) :
    (singleton G h x).top = x := rfl

@[simp] theorem singleton_tail (G : SimpleGraph V) (h : ℕ) (x : V) (t : Thread h 0) :
    (singleton G h x).tail t = [] := rfl

/-- The rooted shrub below a fixed first branch. -/
def childShrub (T : Shrub G h (i+1)) (a : Fin h) : Shrub G h i where
  label := ⟨fun u ↦ T.label (Site.child a u), fun _u _v e ↦
    congrArg Prod.snd (Option.some.inj (T.label.injective e))⟩
  edges := (T.edges a).2

theorem adj_child_top (T : Shrub G h (i+1)) (a : Fin h) :
    G.Adj T.top (T.childShrub a).top := (T.edges a).1

theorem child_used_subset (T : Shrub G h (i+1)) (a : Fin h) :
    (T.childShrub a).used ⊆ T.used := by
  intro v hv
  obtain ⟨u,hu⟩ := mem_used.mp hv
  exact mem_used.mpr ⟨Site.child a u, hu⟩

theorem top_notMem_child_used (T : Shrub G h (i+1)) (a : Fin h) :
    T.top ∉ (T.childShrub a).used := by
  intro hv
  obtain ⟨u,hu⟩ := mem_used.mp hv
  have e := T.label.injective hu
  change some (a,u) = none at e
  cases e

theorem child_used_disjoint (T : Shrub G h (i+1)) :
    Pairwise fun a b ↦ Disjoint (T.childShrub a).used (T.childShrub b).used := by
  intro a b hab
  refine Finset.disjoint_left.mpr fun v ha hb ↦ hab ?_
  obtain ⟨u,hu⟩ := mem_used.mp ha
  obtain ⟨z,hz⟩ := mem_used.mp hb
  have he := T.label.injective (hu.trans hz.symm)
  exact congrArg Prod.fst (Option.some.inj he)

@[simp] theorem tail_child (T : Shrub G h (i+1)) (a : Fin h) (t : Thread h i) :
    T.tail (a,t) = (T.childShrub a).top :: (T.childShrub a).tail t := by
  exact (T.childShrub a).top_cons_tail t |>.symm

@[simp] theorem leaf_child (T : Shrub G h (i+1)) (a : Fin h) (t : Thread h i) :
    T.leaf (a,t) = (T.childShrub a).leaf t := rfl

theorem mem_used_of_mem_track (T : Shrub G h i) (t : Thread h i) {v : V}
    (hv : v ∈ T.top :: T.tail t) : v ∈ T.used := by
  induction i with
  | zero =>
    have he : v = T.top := by simpa [tail, Thread.track] using hv
    exact mem_used.mpr ⟨Site.root h 0, he.symm⟩
  | succ i ih =>
    rcases List.mem_cons.mp hv with he | htail
    · exact mem_used.mpr ⟨Site.root h (i+1), he.symm⟩
    · rcases t with ⟨a,t⟩
      rw [tail_child] at htail
      exact T.child_used_subset a (ih (T.childShrub a) t htail)

/-- Every labelled root-to-leaf route is a simple path. -/
theorem tail_isPath (T : Shrub G h i) (t : Thread h i) : PathFrom G T.top i (T.tail t) := by
  induction i with
  | zero => exact PathFrom.nil G T.top
  | succ i ih =>
    rcases t with ⟨a,t⟩
    rw [tail_child]
    exact PathFrom.cons_iff.mpr ⟨T.adj_child_top a,
      fun hv ↦ T.top_notMem_child_used a ((T.childShrub a).mem_used_of_mem_track t hv),
      ih (T.childShrub a) t⟩

/-- Join disjoint child shrubs to a new root. -/
def join (x : V) (S : Fin h → Shrub G h i)
    (ha : ∀ a, G.Adj x (S a).top) (hx : ∀ a, x ∉ (S a).used)
    (hd : Pairwise fun a b ↦ Disjoint (S a).used (S b).used) : Shrub G h (i+1) where
  label := ⟨(fun s : Option (Fin h × Site h i) ↦ match s with
    | none => x
    | some (a,b) => (S a).label b), by
    intro u v e
    change Option (Fin h × Site h i) at u v
    rcases u with _ | ⟨a,u⟩ <;> rcases v with _ | ⟨b,v⟩
    · rfl
    · exact (hx b (mem_used.mpr ⟨v, e.symm⟩)).elim
    · exact (hx a (mem_used.mpr ⟨u, e⟩)).elim
    · have hab : a = b := by
        by_contra hn
        exact (Finset.disjoint_left.mp (hd hn) (mem_used.mpr ⟨u, rfl⟩))
          (mem_used.mpr ⟨v, e.symm⟩)
      subst b
      have huv := (S a).label.injective (show (S a).label u = (S a).label v from e)
      rw [huv]⟩
  edges := fun a ↦ ⟨ha a, (S a).edges⟩

@[simp] theorem join_top (x : V) (S : Fin h → Shrub G h i)
    (ha : ∀ a, G.Adj x (S a).top) (hx : ∀ a, x ∉ (S a).used)
    (hd : Pairwise fun a b ↦ Disjoint (S a).used (S b).used) :
    (join x S ha hx hd).top = x := rfl

@[simp] theorem join_tail (x : V) (S : Fin h → Shrub G h i)
    (ha : ∀ a, G.Adj x (S a).top) (hx : ∀ a, x ∉ (S a).used)
    (hd : Pairwise fun a b ↦ Disjoint (S a).used (S b).used)
    (a : Fin h) (t : Thread h i) :
    (join x S ha hx hd).tail (a,t) = (S a).top :: (S a).tail t := by
  change Thread.track h i (S a).label t = _
  exact (S a).top_cons_tail t |>.symm

/-- Uniform greedy packing of bounded supports. The supply oracle may depend
on the forbidden union but its guarantee is uniform over that union. -/
theorem exists_disjoint_family {C : Type*} (U : C → Finset V) (ok : C → Prop) (h m : ℕ)
    (hsize : ∀ c, (U c).card ≤ m)
    (hsupply : ∀ W : Finset V, W.card ≤ h*m → ∃ c, ok c ∧ Disjoint (U c) W) :
    ∀ n ≤ h, ∃ f : Fin n → C, (∀ a, ok (f a)) ∧ Pairwise fun a b ↦ Disjoint (U (f a)) (U (f b)) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a, fun {a} ↦ Fin.elim0 a⟩
  | succ n ih =>
    intro hn
    obtain ⟨f, hf, hdis⟩ := ih (by omega)
    let W := univ.biUnion (fun a ↦ U (f a))
    have hnW : W.card ≤ h * m := calc
      _ ≤ ∑ a : Fin n, (U (f a)).card := card_biUnion_le
      _ ≤ ∑ _a : Fin n, m := sum_le_sum (fun _ _ ↦ hsize _)
      _ = n * m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨c, hc, hd⟩ := hsupply W hnW
    have hsep (a : Fin n) : Disjoint (U c) (U (f a)) :=
      hd.mono_right (show U (f a) ⊆ W from
        subset_biUnion_of_mem (fun b ↦ U (f b)) (mem_univ a))
    refine ⟨Fin.cases c f, ?_, ?_⟩
    · intro a
      refine Fin.cases ?_ (fun a ↦ ?_) a
      · simpa using hc
      · simpa using hf a
    · intro a b
      refine Fin.cases ?_ (fun a ↦ ?_) a <;> refine Fin.cases ?_ (fun b ↦ ?_) b
      · intro e
        exact (e rfl).elim
      · intro _
        simpa using hsep _
      · intro _
        simpa using (hsep _).symm
      · intro e
        simpa using hdis (show _ ≠ _ from fun he ↦ e (congrArg Fin.succ he))

/-- Sufficient constant in the path-density hypothesis. `threshold h i` has
no dependence on the host or its maximum degree. -/
def threshold (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => threshold h i + (i+1) * (h * Site.size h i)

theorem threshold_pos (h i : ℕ) : 0 < threshold h i := by
  induction i with
  | zero => exact Nat.zero_lt_succ 0
  | succ i ih =>
    exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)

variable [Fintype V] [DecidableRel G.Adj]

/-- Dense finite families of simple paths contain all root-to-leaf paths of
an injective full regular shrub. The exponent at depth zero is interpreted
as zero, so the zero-height case asks for the empty tail. -/
theorem exists_of_many_paths {Δ : ℕ} (hΔ₀ : 0 < Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hh : 0 < h) (i : ℕ) {x : V} {P : Finset (List V)}
    (hP : ∀ p ∈ P, PathFrom G x i p) (hlarge : threshold h i * Δ ^ (i - 1) ≤ P.card) :
    ∃ T : Shrub G h i, T.top = x ∧ ∀ t : Thread h i, T.tail t ∈ P := by
  induction i generalizing x P with
  | zero =>
    have hcard : 0 < P.card := by simpa [threshold] using hlarge
    obtain ⟨p, hp⟩ := card_pos.mp hcard
    have e := List.length_eq_zero_iff.mp (hP p hp).length_eq
    subst p
    exact ⟨singleton G h x, rfl, fun _ ↦ hp⟩
  | succ i ih =>
    let ok (S : Shrub G h i) := G.Adj x S.top ∧ x ∉ S.used ∧
      ∀ t : Thread h i, S.top :: S.tail t ∈ P
    have hsupply (W : Finset V) (hW : W.card ≤ h * Site.size h i) :
        ∃ S, ok S ∧ Disjoint S.used W := by
      let bad (p : List V) : Prop := ∃ v ∈ W, v ∈ p
      let Q := P.filter (fun p ↦ ¬ bad p)
      have hQpath : ∀ p ∈ Q, PathFrom G x (i+1) p := fun p hp ↦ hP p (mem_filter.mp hp).1
      have hbadCard : (P.filter bad).card ≤ (i+1) * (h * Site.size h i) * Δ ^ i :=
        (PathFrom.card_meets_le hΔ (i+1) hP W).trans
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hW))
      have hpart := card_filter_add_card_filter_not (s := P) bad
      have hm : threshold h i * Δ ^ i ≤ Q.card := by
        have hl : (threshold h i + (i+1) * (h * Site.size h i)) * Δ ^ i ≤ P.card := hlarge
        rw [Nat.add_mul] at hl
        change (P.filter bad).card + Q.card = P.card at hpart
        omega
      have hpick : ∃ y, G.Adj x y ∧ threshold h i * Δ ^ (i-1) ≤ (PathFrom.branch Q y).card := by
        cases i with
        | zero =>
          have hQne : Q.Nonempty := card_pos.mp (by simpa [threshold] using hm)
          obtain ⟨p, hp⟩ := hQne
          have hl := (hQpath p hp).length_eq
          cases p with
          | nil => simp at hl
          | cons y p =>
            have hbr := PathFrom.mem_branch.mpr hp
            exact ⟨y, (PathFrom.cons_iff.mp (hQpath _ hp)).1,
              by simpa [threshold] using (card_pos.mpr ⟨p, hbr⟩)⟩
        | succ k =>
          apply PathFrom.exists_branch_of_le hΔ₀ (Nat.mul_pos (threshold_pos h _) (Nat.pow_pos hΔ₀)) hΔ hQpath
          simpa only [Nat.succ_sub_one, pow_succ', Nat.mul_left_comm] using hm
      obtain ⟨y, hy, hbranch⟩ := hpick
      have hsuffix : ∀ p ∈ PathFrom.branch Q y, PathFrom G y i p := fun p hp ↦
        (PathFrom.cons_iff.mp (hQpath _ (PathFrom.mem_branch.mp hp))).2.2
      obtain ⟨S, hyS, hS⟩ := ih hsuffix hbranch
      have hSQ (t : Thread h i) : S.top :: S.tail t ∈ Q := by
        rw [hyS]
        exact PathFrom.mem_branch.mp (hS t)
      refine ⟨S, ⟨hyS ▸ hy, ?_, fun t ↦ (mem_filter.mp (hSQ t)).1⟩, ?_⟩
      · intro hx
        obtain ⟨t, ht⟩ := S.exists_track_mem hh hx
        exact (List.nodup_cons.mp (hQpath _ (hSQ t)).nodup).1 ht
      · apply Finset.disjoint_left.mpr
        intro v hv hvW
        obtain ⟨t, ht⟩ := S.exists_track_mem hh hv
        exact (mem_filter.mp (hSQ t)).2 ⟨v, hvW, ht⟩
    obtain ⟨S, hS, hd⟩ := exists_disjoint_family used ok h (Site.size h i)
      (fun S ↦ S.card_used.le) hsupply h le_rfl
    let T := join x S (fun a ↦ (hS a).1) (fun a ↦ (hS a).2.1) hd
    refine ⟨T, rfl, ?_⟩
    rintro ⟨a,t⟩
    simpa only [T, join_tail] using (hS a).2.2 t

end Shrub

end Apex
