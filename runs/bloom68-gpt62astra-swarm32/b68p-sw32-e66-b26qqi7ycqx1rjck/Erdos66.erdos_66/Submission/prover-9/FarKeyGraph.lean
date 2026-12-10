import FormalConjecturesUtil

/-!
# The graph of a finite bipartite assignment

An index is one *oriented* representation, and is assigned one vertex on each
side. Equal pairs of vertices give just one edge `E`, of weight `w` equal to
the number of indices with that pair. Neither vertex type has to be finite.
`onSides` restricts both vertex types to their finite images. If both labels
are keys from a single independent event family, disjointness of these images
makes the pullback to the sum of the two sides independent as well.

For natural summands, start with `h : Supported key n S` or take
`h := eligible_supported key n T` for a candidate finset `T`. The graph is
`h.graph`, with `h.weight_eq`, `h.activated_count`, `h.edge_mean`, `h.left_star`
and `h.right_star` all stated on the original natural indices. The `matrix_`
variants sum over the full finite image types, with zero entries off the support.
-/

namespace Erdos66.FarKeyGraph

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The endpoint maps need only be defined on the chosen indices. -/
structure Assignment (ι U V : Type*) where
  I : Finset ι
  left : I → U
  right : I → V

namespace Assignment

variable {ι U V M : Type*} (G : Assignment ι U V)

/-- The ordered pair contributed by an index. -/
def edge (i : G.I) : U × V := (G.left i, G.right i)

variable [DecidableEq U] [DecidableEq V]

/-- All distinct realized pairs (one copy per edge). -/
def E : Finset (U × V) := G.I.attach.image G.edge

/-- Multiplicity, defined even off `E` (where it is zero). -/
def w (e : U × V) : ℕ := (G.I.attach.filter (fun i => G.edge i = e)).card

/-- Realized vertices on the left. -/
def L : Finset U := G.I.attach.image G.left

/-- Realized vertices on the right. -/
def R : Finset V := G.I.attach.image G.right

@[simp] theorem edge_mem (i : G.I) : G.edge i ∈ G.E :=
  mem_image_of_mem _ (G.I.mem_attach i)

omit [DecidableEq V] in
@[simp] theorem left_mem (i : G.I) : G.left i ∈ G.L :=
  mem_image_of_mem _ (G.I.mem_attach i)

omit [DecidableEq U] in
@[simp] theorem right_mem (i : G.I) : G.right i ∈ G.R :=
  mem_image_of_mem _ (G.I.mem_attach i)

omit [DecidableEq V] in
@[simp] theorem mem_L {u : U} : u ∈ G.L ↔ ∃ i : G.I, G.left i = u := by
  simp [L]

omit [DecidableEq U] in
@[simp] theorem mem_R {v : V} : v ∈ G.R ↔ ∃ i : G.I, G.right i = v := by
  simp [R]

@[simp] theorem image_fst_E : G.E.image Prod.fst = G.L := by
  rw [E, image_image]; rfl

@[simp] theorem image_snd_E : G.E.image Prod.snd = G.R := by
  rw [E, image_image]; rfl

theorem w_pos_iff (e : U × V) : 0 < G.w e ↔ e ∈ G.E := by
  simp [w, E, card_pos, filter_nonempty_iff]

@[simp] theorem w_eq_zero_of_notMem {e : U × V} (he : e ∉ G.E) : G.w e = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => he ((G.w_pos_iff e).mp hp))

theorem card_sides_le : G.L.card + G.R.card ≤ 2 * G.I.card := by
  have hl : G.L.card ≤ G.I.card := by simpa [L] using (card_image_le (f := G.left) (s := G.I.attach))
  have hr : G.R.card ≤ G.I.card := by simpa [R] using (card_image_le (f := G.right) (s := G.I.attach))
  omega

/-- Group a test function over any finite collection `T` of pairs, by fiber. -/
theorem sum_w_on [AddCommMonoid M] (T : Finset (U × V)) (f : U × V → M) :
    (∑ e ∈ T, G.w e • f e) = ∑ i ∈ G.I.attach with G.edge i ∈ T, f (G.edge i) := by
  simpa only [w, sum_const] using sum_fiberwise_eq_sum_filter' G.I.attach T G.edge f

/-- No condition remains on the indices when we sum over the support. -/
theorem sum_w [AddCommMonoid M] (f : U × V → M) :
    (∑ e ∈ G.E, G.w e • f e) = ∑ i ∈ G.I.attach, f (G.edge i) :=
  (sum_comp (s := G.I.attach) f G.edge).symm

theorem sum_weights : (∑ e ∈ G.E, G.w e) = G.I.card := by
  simpa using G.sum_w (fun _ => (1 : ℕ))

/-- For the unweighted matching term: the unweighted edge sum is at most its physical-index
sum for a nonnegative test, since every realized edge has weight at least one. -/
theorem sum_support_le [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    (f : U × V → M) (hf : ∀ e ∈ G.E, 0 ≤ f e) :
    (∑ e ∈ G.E, f e) ≤ ∑ i ∈ G.I.attach, f (G.edge i) := by
  rw [← G.sum_w]
  exact sum_le_sum fun e he => by
    simpa using nsmul_le_nsmul_left (n := 1) (hf e he) ((G.w_pos_iff e).mpr he)

/-- Restricting the sum by an edge predicate pulls the predicate back to the indices. -/
theorem sum_w_filter [AddCommMonoid M] (P : U × V → Prop) [DecidablePred P] (f : U × V → M) :
    (∑ e ∈ G.E with P e, G.w e • f e) =
      ∑ i ∈ G.I.attach with P (G.edge i), f (G.edge i) := by
  simpa only [mem_filter, edge_mem, true_and] using G.sum_w_on (G.E.filter P) f

/-- Sum of the weights of edges passing a test is the number of indices passing it. -/
theorem sum_weight_filter (P : U × V → Prop) [DecidablePred P] :
    (∑ e ∈ G.E with P e, G.w e) = (G.I.attach.filter (fun i => P (G.edge i))).card := by
  simpa using G.sum_w_filter P (fun _ => (1 : ℕ))

open scoped Classical in
/-- Deterministic, for every mask (independence is not needed for counting).
The filtered edge set on the right is definitionally `Tail.activeEdges A G.E ω`. -/
theorem activated_count {Ω : Type*} (A : U ⊕ V → Set Ω) (ω : Ω) :
    (G.I.attach.filter (fun i => ω ∈ A (.inl (G.left i)) ∧ ω ∈ A (.inr (G.right i)))).card =
      ∑ e ∈ G.E with ω ∈ A (.inl e.1) ∧ ω ∈ A (.inr e.2), G.w e :=
  (G.sum_weight_filter (fun e => ω ∈ A (.inl e.1) ∧ ω ∈ A (.inr e.2))).symm

section Mean

variable [Semiring M]

/-- Product-of-marginals mean, with multiplicities. -/
theorem edge_mean (qL : U → M) (qR : V → M) :
    (∑ e ∈ G.E, (G.w e : M) * qL e.1 * qR e.2) =
      ∑ i ∈ G.I.attach, qL (G.left i) * qR (G.right i) := by
  simpa only [nsmul_eq_mul, mul_assoc, edge] using G.sum_w (fun e => qL e.1 * qR e.2)

/-- Opposing marginal for a fixed left vertex; the fixed vertex's own marginal is omitted. -/
theorem left_star (u : U) (qR : V → M) :
    (∑ e ∈ G.E with e.1 = u, (G.w e : M) * qR e.2) =
      ∑ i ∈ G.I.attach with G.left i = u, qR (G.right i) := by
  simp_rw [← nsmul_eq_mul]
  exact G.sum_w_filter (·.1 = u) (fun e => qR e.2)

/-- Opposing marginal for a fixed right vertex. -/
theorem right_star (v : V) (qL : U → M) :
    (∑ e ∈ G.E with e.2 = v, (G.w e : M) * qL e.1) =
      ∑ i ∈ G.I.attach with G.right i = v, qL (G.left i) := by
  simp_rw [← nsmul_eq_mul]
  exact G.sum_w_filter (·.2 = v) (fun e => qL e.1)

/-- Dense matrix form of `edge_mean`. This can always be used on `G.onSides`. -/
theorem matrix_mean [Fintype U] [Fintype V] (qL : U → M) (qR : V → M) :
    (∑ u : U, ∑ v : V, (G.w (u, v) : M) * qL u * qR v) =
      ∑ i ∈ G.I.attach, qL (G.left i) * qR (G.right i) := by
  simpa [Fintype.sum_prod_type, nsmul_eq_mul, mul_assoc, edge] using
    G.sum_w_on univ (fun e => qL e.1 * qR e.2)

theorem matrix_left_star [Fintype V] (u : U) (qR : V → M) :
    (∑ v : V, (G.w (u, v) : M) * qR v) =
      ∑ i ∈ G.I.attach with G.left i = u, qR (G.right i) := by
  simpa [mem_map, edge, nsmul_eq_mul, eq_comm] using
    G.sum_w_on (univ.map (Embedding.sectR u V)) (fun e => qR e.2)

theorem matrix_right_star [Fintype U] (v : V) (qL : U → M) :
    (∑ u : U, (G.w (u, v) : M) * qL u) =
      ∑ i ∈ G.I.attach with G.right i = v, qL (G.left i) := by
  simpa [mem_map, edge, nsmul_eq_mul, eq_comm] using
    G.sum_w_on (univ.map (Embedding.sectL U v)) (fun e => qL e.1)

end Mean

/-- The finite vertex types. Left and right roles stay distinct even when `U = V`. -/
abbrev Left := ↥G.L
abbrev Right := ↥G.R

/-- Restrict endpoint types to their images, without changing the index set. -/
def onSides : Assignment ι G.Left G.Right where
  I := G.I
  left i := ⟨G.left i, G.left_mem i⟩
  right i := ⟨G.right i, G.right_mem i⟩

@[simp] theorem onSides_I : G.onSides.I = G.I := rfl
@[simp] theorem onSides_left_val (i : G.I) : (G.onSides.left i).val = G.left i := rfl
@[simp] theorem onSides_right_val (i : G.I) : (G.onSides.right i).val = G.right i := rfl

@[simp] theorem onSides_L : G.onSides.L = univ := by
  apply eq_univ_of_forall
  intro u
  obtain ⟨a, ha⟩ := G.mem_L.mp u.property
  exact G.onSides.mem_L.mpr ⟨a, Subtype.ext ha⟩

@[simp] theorem onSides_R : G.onSides.R = univ := by
  apply eq_univ_of_forall
  intro v
  obtain ⟨a, ha⟩ := G.mem_R.mp v.property
  exact G.onSides.mem_R.mpr ⟨a, Subtype.ext ha⟩

theorem card_vertex_types_le : Fintype.card G.Left + Fintype.card G.Right ≤ 2 * G.I.card := by
  simpa only [Fintype.card_coe] using G.card_sides_le

end Assignment

section SameKeys

variable {ι K Ω : Type*} [DecidableEq K] (G : Assignment ι K K)

/-- Forget only the side tag, without any choice of inverse or default key. -/
def Assignment.sideKey : G.Left ⊕ G.Right → K := Sum.elim Subtype.val Subtype.val

theorem Assignment.disjoint_of_ne (h : ∀ a b : G.I, G.left a ≠ G.right b) : Disjoint G.L G.R := by
  apply disjoint_iff_ne.mpr
  intro u hu v hv
  obtain ⟨a, rfl⟩ := G.mem_L.mp hu
  obtain ⟨b, rfl⟩ := G.mem_R.mp hv
  exact h a b

/-- E.g. the old stages are strictly below either possible recent stage. The
comparison is across *all* pairs of indices, not just the endpoints of an edge. -/
theorem Assignment.disjoint_of_stage_lt {J : Type*} [Preorder J] (stage : K → J)
    (h : ∀ a b : G.I, stage (G.left a) < stage (G.right b)) : Disjoint G.L G.R :=
  G.disjoint_of_ne fun a b he => (h a b).ne (congrArg stage he)

theorem Assignment.sideKey_injective (hd : Disjoint G.L G.R) : Injective G.sideKey :=
  Subtype.val_injective.sumElim Subtype.val_injective fun u v =>
    disjoint_iff_ne.mp hd _ u.property _ v.property

def Assignment.sideEmbedding (hd : Disjoint G.L G.R) : G.Left ⊕ G.Right ↪ K :=
  ⟨G.sideKey, G.sideKey_injective hd⟩

/-- One may feed this family directly to the independent weighted-graph tail bound. -/
theorem Assignment.indep_onSides [MeasurableSpace Ω] {μ : Measure Ω} {A : K → Set Ω}
    (hA : iIndepSet A μ) (hd : Disjoint G.L G.R) : iIndepSet (A ∘ G.sideKey) μ :=
  hA.precomp (G.sideKey_injective hd)

end SameKeys

/- Optional keys on natural summands. -/

/-- No arbitrary default is introduced, including when `K` or `S` is empty. -/
def Supported {K : Type*} (key : ℕ → Option K) (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, (key a).isSome ∧ (key (n - a)).isSome

/-- Canonical supported indices from a small-first candidate finset `T`.
The bound `a ≤ n` keeps `n - a` an actual complementary summand. -/
def eligible {K : Type*} (key : ℕ → Option K) (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun a => a ≤ n ∧ (key a).isSome ∧ (key (n - a)).isSome

@[simp] theorem mem_eligible {K : Type*} {key : ℕ → Option K} {n a : ℕ} {T : Finset ℕ} :
    a ∈ eligible key n T ↔ a ∈ T ∧ a ≤ n ∧ (key a).isSome ∧ (key (n - a)).isSome := mem_filter

theorem eligible_supported {K : Type*} (key : ℕ → Option K) (n : ℕ) (T : Finset ℕ) :
    Supported key n (eligible key n T) := fun _ ha => (mem_eligible.mp ha).2.2

/-- Physical point weight; undefined keys have probability zero. -/
abbrev marginal {K M : Type*} [Zero M] (key : ℕ → Option K) (q : K → M) (a : ℕ) : M :=
  (key a).elim 0 q

/-- The set of natural points selected by events on the key space. -/
def picked {K Ω : Type*} (key : ℕ → Option K) (A : K → Set Ω) (ω : Ω) : Set ℕ :=
  {a | ∃ k, key a = some k ∧ ω ∈ A k}

theorem mem_picked_of_key {K Ω : Type*} {key : ℕ → Option K} {a : ℕ} {k : K}
    (hk : key a = some k) (A : K → Set Ω) (ω : Ω) : a ∈ picked key A ω ↔ ω ∈ A k := by
  simp [picked, hk]

theorem isSome_of_mem_picked {K Ω : Type*} {key : ℕ → Option K} {a : ℕ} {A : K → Set Ω} {ω : Ω}
    (ha : a ∈ picked key A ω) : (key a).isSome := by
  obtain ⟨u, hu, _⟩ := ha
  exact Option.isSome_iff_exists.mpr ⟨u, hu⟩

open scoped Classical in
/-- No selected pair is lost by dropping missing keys before constructing the graph. -/
theorem filter_eligible_picked {K Ω : Type*} (key : ℕ → Option K) (n : ℕ) (T : Finset ℕ)
    (A : K → Set Ω) (ω : Ω) :
    (eligible key n T).filter (fun a => a ∈ picked key A ω ∧ n - a ∈ picked key A ω) =
      T.filter (fun a => a ≤ n ∧ a ∈ picked key A ω ∧ n - a ∈ picked key A ω) := by
  ext a
  simp only [mem_filter, mem_eligible]
  constructor
  · rintro ⟨⟨ha, hle, _⟩, hL, hR⟩; exact ⟨ha, hle, hL, hR⟩
  · rintro ⟨ha, hle, hL, hR⟩
    exact ⟨⟨ha, hle, isSome_of_mem_picked hL, isSome_of_mem_picked hR⟩, hL, hR⟩

private theorem card_filter_attach_congr {α : Type*} {s : Finset α} {p : s → Prop} {P : α → Prop}
    [DecidablePred p] [DecidablePred P] (hp : ∀ a, p a ↔ P a) :
    (s.attach.filter p).card = (s.filter P).card := by
  rw [filter_congr (q := fun a : s => P a) (fun a _ => hp a), filter_attach, card_map, card_attach]

private theorem sum_filter_attach_congr {α M : Type*} [AddCommMonoid M] {s : Finset α}
    {p : s → Prop} {P : α → Prop} [DecidablePred p] [DecidablePred P] {f : s → M} {F : α → M}
    (hp : ∀ a, p a ↔ P a) (hf : ∀ a, f a = F a) :
    (∑ a ∈ s.attach with p a, f a) = ∑ a ∈ s with P a, F a := by
  rw [sum_filter, sum_filter, ← sum_attach s]
  exact sum_congr rfl fun a _ => by simp only [hp a, hf a]

namespace Supported

variable {K M Ω : Type*} {key : ℕ → Option K} {n : ℕ} {S : Finset ℕ} (h : Supported key n S)

/-- Raw endpoint maps into `K`, obtained by `Option.get` *only* on supported indices. -/
def assignment : Assignment ℕ K K where
  I := S
  left a := (key a).get (h a a.property).1
  right a := (key (n - a)).get (h a a.property).2

theorem key_left (a : S) : key a = some (h.assignment.left a) := (Option.some_get _).symm

theorem key_right (a : S) : key (n - a) = some (h.assignment.right a) := (Option.some_get _).symm

variable [DecidableEq K]

abbrev Left := h.assignment.Left
abbrev Right := h.assignment.Right

/-- The small-first graph. Use `h.graph.E` and `h.graph.w` as the tail-bound arguments. -/
abbrev graph : Assignment ℕ h.Left h.Right := h.assignment.onSides

theorem mem_left_keys {u : K} : u ∈ h.assignment.L ↔ ∃ a ∈ S, key a = some u := by
  rw [Assignment.mem_L]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.property, h.key_left a⟩
  · rintro ⟨a, ha, hk⟩; exact ⟨⟨a, ha⟩, Option.some.inj ((h.key_left ⟨a, ha⟩).symm.trans hk)⟩

theorem mem_right_keys {v : K} : v ∈ h.assignment.R ↔ ∃ a ∈ S, key (n - a) = some v := by
  rw [Assignment.mem_R]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.property, h.key_right a⟩
  · rintro ⟨a, ha, hk⟩; exact ⟨⟨a, ha⟩, Option.some.inj ((h.key_right ⟨a, ha⟩).symm.trans hk)⟩

theorem left_eq_iff (a : S) (u : h.Left) : h.graph.left a = u ↔ key a = some u.val := by
  rw [Subtype.ext_iff, h.key_left a, Option.some.injEq]; rfl

theorem right_eq_iff (a : S) (v : h.Right) : h.graph.right a = v ↔ key (n - a) = some v.val := by
  rw [Subtype.ext_iff, h.key_right a, Option.some.injEq]; rfl

/-- Physical interpretation of a single graph weight (for maximum-weight estimates). -/
theorem weight_eq (e : h.Left × h.Right) : h.graph.w e =
    (S.filter (fun a => key a = some e.1.val ∧ key (n - a) = some e.2.val)).card := by
  unfold Assignment.w
  refine card_filter_attach_congr ?_
  intro a
  exact Prod.ext_iff.trans (and_congr (h.left_eq_iff a e.1) (h.right_eq_iff a e.2))

theorem card_vertices_le : Fintype.card h.Left + Fintype.card h.Right ≤ 2 * S.card :=
  h.assignment.card_vertex_types_le

/-- A stage gap between the two ranges suffices; apply `h.assignment.sideEmbedding` or
`h.assignment.indep_onSides` to the resulting disjointness. -/
theorem disjoint_of_stage_lt {J : Type*} [Preorder J] (stage : K → J)
    (hlt : ∀ a ∈ S, ∀ b ∈ S, ∀ u v, key a = some u → key (n - b) = some v → stage u < stage v) :
    Disjoint h.assignment.L h.assignment.R :=
  h.assignment.disjoint_of_stage_lt stage fun a b =>
    hlt a a.property b b.property _ _ (h.key_left a) (h.key_right b)

open scoped Classical in
/-- The physical oriented count equals the active graph weight, pointwise in `ω`.
Here `A` is on the original keys; the tail's family is `A ∘ h.assignment.sideKey`. -/
theorem activated_count (A : K → Set Ω) (ω : Ω) :
    (S.filter (fun a => a ∈ picked key A ω ∧ n - a ∈ picked key A ω)).card =
      ∑ e ∈ h.graph.E with ω ∈ A e.1.val ∧ ω ∈ A e.2.val, h.graph.w e := by
  calc
    _ = (S.attach.filter (fun a => ω ∈ A (h.assignment.left a) ∧ ω ∈ A (h.assignment.right a))).card :=
      (card_filter_attach_congr (s := S) (p := fun a => ω ∈ A (h.assignment.left a) ∧ ω ∈ A (h.assignment.right a))
        (P := fun a => a ∈ picked key A ω ∧ n - a ∈ picked key A ω) fun a => and_congr
        (mem_picked_of_key (h.key_left a) A ω).symm (mem_picked_of_key (h.key_right a) A ω).symm).symm
    _ = _ := h.graph.activated_count (A ∘ h.assignment.sideKey) ω

section Mean

variable [Semiring M]

private theorem left_marginal (q : K → M) (a : S) : q (h.graph.left a).val = marginal key q a := by
  rw [marginal, h.key_left a]; rfl

private theorem right_marginal (q : K → M) (a : S) : q (h.graph.right a).val = marginal key q (n - a) := by
  rw [marginal, h.key_right a]; rfl

private theorem mean_indices (q : K → M) :
    (∑ i ∈ S.attach, q (h.graph.left i).val * q (h.graph.right i).val) =
      ∑ a ∈ S, marginal key q a * marginal key q (n - a) := by
  rw [← sum_attach S]
  exact sum_congr rfl fun a _ => congrArg₂ (· * ·) (h.left_marginal q a) (h.right_marginal q a)

private theorem left_indices (q : K → M) (u : h.Left) :
    (∑ i ∈ S.attach with h.graph.left i = u, q (h.graph.right i).val) =
      ∑ a ∈ S with key a = some u.val, marginal key q (n - a) :=
  sum_filter_attach_congr (fun i => h.left_eq_iff i u) (h.right_marginal q)

private theorem right_indices (q : K → M) (v : h.Right) :
    (∑ i ∈ S.attach with h.graph.right i = v, q (h.graph.left i).val) =
      ∑ a ∈ S with key (n - a) = some v.val, marginal key q a :=
  sum_filter_attach_congr (fun i => h.right_eq_iff i v) (h.left_marginal q)

/-- Sparse edge sum = fake mean on the physical oriented indices. -/
theorem edge_mean (q : K → M) :
    (∑ e ∈ h.graph.E, (h.graph.w e : M) * q e.1.val * q e.2.val) =
      ∑ a ∈ S, marginal key q a * marginal key q (n - a) :=
  (h.graph.edge_mean (fun u => q u.val) (fun v => q v.val)).trans (h.mean_indices q)

/-- Cost of one edge in the unweighted matching estimate, bounded by the physical fake mean. -/
theorem support_mean_le [Preorder M] [AddLeftMono M] [PosMulMono M] (q : K → M)
    (hq : ∀ k, 0 ≤ q k) : (∑ e ∈ h.graph.E, q e.1.val * q e.2.val) ≤
      ∑ a ∈ S, marginal key q a * marginal key q (n - a) :=
  (h.graph.sum_support_le (fun e => q e.1.val * q e.2.val)
    (fun e _ => mul_nonneg (hq e.1.val) (hq e.2.val))).trans_eq (h.mean_indices q)

theorem matrix_mean (q : K → M) :
    (∑ u : h.Left, ∑ v : h.Right, (h.graph.w (u, v) : M) * q u.val * q v.val) =
      ∑ a ∈ S, marginal key q a * marginal key q (n - a) :=
  (h.graph.matrix_mean (fun u => q u.val) (fun v => q v.val)).trans (h.mean_indices q)

/-- Fix the old (left) key and sum the opposing point weights. -/
theorem left_star (q : K → M) (u : h.Left) :
    (∑ e ∈ h.graph.E with e.1 = u, (h.graph.w e : M) * q e.2.val) =
      ∑ a ∈ S with key a = some u.val, marginal key q (n - a) :=
  (h.graph.left_star u (fun v => q v.val)).trans (h.left_indices q u)

/-- Fix the recent (right) key and sum the opposing point weights. -/
theorem right_star (q : K → M) (v : h.Right) :
    (∑ e ∈ h.graph.E with e.2 = v, (h.graph.w e : M) * q e.1.val) =
      ∑ a ∈ S with key (n - a) = some v.val, marginal key q a :=
  (h.graph.right_star v (fun u => q u.val)).trans (h.right_indices q v)

theorem matrix_left_star (q : K → M) (u : h.Left) :
    (∑ v : h.Right, (h.graph.w (u, v) : M) * q v.val) =
      ∑ a ∈ S with key a = some u.val, marginal key q (n - a) :=
  (h.graph.matrix_left_star u (fun v => q v.val)).trans (h.left_indices q u)

theorem matrix_right_star (q : K → M) (v : h.Right) :
    (∑ u : h.Left, (h.graph.w (u, v) : M) * q u.val) =
      ∑ a ∈ S with key (n - a) = some v.val, marginal key q a :=
  (h.graph.matrix_right_star v (fun u => q u.val)).trans (h.right_indices q v)

end Mean
end Supported

open scoped Classical in
/-- Candidate-finset version: the left-hand side need not first filter out undefined keys. -/
theorem eligible_activated_count {K Ω : Type*} [DecidableEq K] (key : ℕ → Option K) (n : ℕ)
    (T : Finset ℕ) (A : K → Set Ω) (ω : Ω) :
    let h := eligible_supported key n T
    (T.filter (fun a => a ≤ n ∧ a ∈ picked key A ω ∧ n - a ∈ picked key A ω)).card =
      ∑ e ∈ h.graph.E with ω ∈ A e.1.val ∧ ω ∈ A e.2.val, h.graph.w e := by
  rw [← filter_eligible_picked key n T A ω]
  exact (eligible_supported key n T).activated_count A ω

end Erdos66.FarKeyGraph
