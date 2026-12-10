import Submission.E571.Model

/-!
# Normalized counts of labelled tree homomorphisms

A connected copy in a tree can be grown across its frontier. At each step the new
role is a leaf of the partial tree. When the copy spans, minimal connectedness
ensures that no edges were missed. `TreeCount.list_extension_bounds` implements
this argument even with a list of allowed host vertices at each role. Constant
lists give the degree bounds; pinning one fresh role saves a neighbor choice.
-/

noncomputable section
open SimpleGraph Function Filter
open scoped Classical Topology BigOperators

namespace Erdos571.Upper
namespace TreeCount

variable {A B V : Type*} {S : SimpleGraph A} {T : SimpleGraph B} {X : SimpleGraph V}

/-- The vertices yet to be exposed. -/
def unused [Finite B] (f : S.Copy T) : Finset B := (Set.toFinite (Set.range f)ᶜ).toFinset

@[simp] theorem mem_unused [Finite B] {f : S.Copy T} {b : B} :
    b ∈ unused f ↔ b ∉ Set.range f := Set.Finite.mem_toFinset _

@[simp] theorem card_unused [Finite B] (f : S.Copy T) :
    (unused f).card = Nat.card B - Nat.card A := by
  classical
  let := Fintype.ofFinite B
  rw [unused, ← Nat.card_eq_card_finite_toFinset, ← Nat.card_range_of_injective f.injective]
  simp only [SimpleGraph.Copy.coe_toHom, Nat.card_eq_fintype_card, Fintype.card_compl_set]

/-- In a forest every connected copy reflects adjacency. -/
theorem adj_iff_of_connected_copy (hS : S.Connected) (hT : T.IsAcyclic) (f : S.Copy T)
    {a b : A} : T.Adj (f a) (f b) ↔ S.Adj a b := by
  have h : S ≤ T.comap f := fun _ _ h => f.toHom.map_adj h
  have ht : (T.comap f).IsTree := ⟨hS.mono h, hT.of_comap f.toEmbedding⟩
  exact ⟨fun hab => (isTree_iff_minimal_connected.mp ht).le_of_le hS h hab, f.toHom.map_adj⟩

private lemma exists_frontier (hT : T.Connected) (f : A → B) [Nonempty A]
    (hf : ¬Surjective f) : ∃ a b, T.Adj (f a) b ∧ b ∉ Set.range f := by
  by_contra! h
  apply hf
  intro b
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hr := (T.reachable_iff_reflTransGen _ _).mp (hT (f a₀) b)
  induction hr with
  | refl => exact ⟨a₀, rfl⟩
  | tail _ ha ih => obtain ⟨a, rfl⟩ := ih; exact h a _ ha

/-- Adjoin `none` as a leaf at `some a`. -/
private def withLeaf (S : SimpleGraph A) (a : A) : SimpleGraph (Option A) where
  Adj
    | some x, some y => S.Adj x y
    | some x, none => x = a
    | none, some y => y = a
    | none, none => False
  symm := ⟨by rintro (_|x) (_|y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_|x) <;> first | exact id | exact S.loopless.irrefl _⟩

private lemma connected_withLeaf (hS : S.Connected) (a : A) : (withLeaf S a).Connected := by
  let inc : S →g withLeaf S a := ⟨some, fun h => h⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨some a, ?_⟩
  rintro (_|x)
  · exact (show (withLeaf S a).Adj (some a) none from rfl).reachable
  · exact (hS a x).map inc

private def leafHom (a : A) (p : S →g X) (v : V) (h : X.Adj (p a) v) : withLeaf S a →g X where
  toFun := fun | none => v | some x => p x
  map_rel' := by
    rintro (_|x) (_|y) hxy
    · exact False.elim hxy
    · obtain rfl : y = a := hxy; exact h.symm
    · obtain rfl : x = a := hxy; exact h
    · exact p.map_adj hxy

private def leafCopy (a : A) (f : S.Copy T) (b : B) (h : T.Adj (f a) b)
    (hb : b ∉ Set.range f) : (withLeaf S a).Copy T :=
  ⟨leafHom a f.toHom b h, by
    rintro (_|x) (_|y) hxy
    · rfl
    · exact (hb ⟨y, hxy.symm⟩).elim
    · exact (hb ⟨x, hxy⟩).elim
    · exact congrArg some (f.injective hxy)⟩

private lemma unused_leafCopy [Finite B] (a : A) (f : S.Copy T) (b : B)
    (h : T.Adj (f a) b) (hb : b ∉ Set.range f) :
    unused (leafCopy a f b h hb) = (unused f).erase b := by
  ext w
  simp only [mem_unused, Finset.mem_erase, Set.mem_range]
  constructor
  · intro hw
    exact ⟨fun e => hw ⟨none, e.symm⟩, fun ⟨x, hx⟩ => hw ⟨some x, hx⟩⟩
  · rintro ⟨hne, hnot⟩ ⟨_|x, hx⟩
    · exact hne hx.symm
    · exact hnot ⟨x, hx⟩

/-- Extensions with allowed-value predicates at the roles. -/
abbrev ListExt (f : S.Copy T) (p : S →g X) (P : B → V → Prop) :=
  {q : T →g X // (∀ a, q (f a) = p a) ∧ ∀ b, P b (q b)}

private lemma card_span (hS : S.Connected) (hT : T.IsAcyclic)
    (f : S.Copy T) (hf : Surjective f) (p : S →g X) (P : B → V → Prop)
    (hp : ∀ a, P (f a) (p a)) : Nat.card (ListExt f p P) = 1 := by
  let e := Equiv.ofBijective f ⟨f.injective, hf⟩
  have inv (b : B) : f (e.symm b) = b := e.apply_symm_apply b
  let q : T →g X := ⟨fun b => p (e.symm b), fun {u v} huv =>
    p.map_adj ((adj_iff_of_connected_copy hS hT f).mp (by rwa [inv, inv]))⟩
  have hq (a : A) : q (f a) = p a := congrArg p (e.symm_apply_apply a)
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨q, hq, ?_⟩, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := hf b
    rw [hq]; exact hp a
  · intro r
    apply Subtype.ext; apply RelHom.ext; intro b
    obtain ⟨a, rfl⟩ := hf b
    exact (r.2.1 a).trans (hq a).symm

/-- Separate the choice for the first new role from all subsequent choices. -/
private def splitLeaf (f : S.Copy T) (p : S →g X) (P : B → V → Prop)
    (a : A) (b : B) (h : T.Adj (f a) b) (hb : b ∉ Set.range f) :
    (Σ y : {v // X.Adj (p a) v ∧ P b v},
      ListExt (leafCopy a f b h hb) (leafHom a p y.1 y.2.1) P) ≃ ListExt f p P where
  toFun := fun ⟨_, q⟩ => ⟨q.1, fun a => q.2.1 (some a), q.2.2⟩
  invFun := fun q => ⟨⟨q.1 b, q.2.1 a ▸ q.1.map_adj h, q.2.2 b⟩,
    ⟨q.1, (fun | none => rfl | some x => q.2.1 x), q.2.2⟩⟩
  left_inv := by
    rintro ⟨⟨y, hy⟩, ⟨q, hq, hP⟩⟩
    obtain rfl : q b = y := hq none
    rfl
  right_inv := fun _ => rfl

private theorem card_sigma_bounds {Y : Type*} [Finite Y] {Z : Y → Type*} [∀ y, Finite (Z y)]
    {l u : ℕ} (h : ∀ y, l ≤ Nat.card (Z y) ∧ Nat.card (Z y) ≤ u) :
    Nat.card Y * l ≤ Nat.card (Sigma Z) ∧ Nat.card (Sigma Z) ≤ Nat.card Y * u := by
  let := Fintype.ofFinite Y
  rw [Nat.card_sigma]
  constructor
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun y _ => (h y).1))
  · simpa using (Finset.sum_le_sum (s := Finset.univ) (fun y _ => (h y).2))

/-- Extension counts with vertex-dependent lists and neighbor-count bounds.
Only the roles outside the starting copy contribute factors to the products. -/
theorem list_extension_bounds {A : Type*} {S : SimpleGraph A} [Finite B] [Finite V]
    (hS : S.Connected) (hT : T.IsTree) (f : S.Copy T) (p : S →g X) (P : B → V → Prop) (hp : ∀ a, P (f a) (p a))
    (lo hi : B → ℕ) (h : ∀ b z, lo b ≤ Nat.card {y // X.Adj z y ∧ P b y} ∧
      Nat.card {y // X.Adj z y ∧ P b y} ≤ hi b) :
    (∏ b ∈ unused f, lo b) ≤ Nat.card (ListExt f p P) ∧
    Nat.card (ListExt f p P) ≤ ∏ b ∈ unused f, hi b := by
  classical
  by_cases hf : Surjective f
  · have he : unused f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb => mem_unused.mp hb (hf b)
    simp [he, card_span hS hT.isAcyclic f hf p P hp]
  have := hS.nonempty
  obtain ⟨a, b, hab, hb⟩ := exists_frontier hT.connected f hf
  let f' := leafCopy a f b hab hb
  have hrem : unused f' = (unused f).erase b := unused_leafCopy ..
  have hmem : b ∈ unused f := mem_unused.mpr hb
  let Y := {y // X.Adj (p a) y ∧ P b y}
  let p' (y : Y) := leafHom a p y.1 y.2.1
  have ih (y : Y) := list_extension_bounds (connected_withLeaf hS a) hT f' (p' y) P
    (fun | none => y.2.2 | some x => hp x) lo hi h
  have hs := card_sigma_bounds ih
  rw [Nat.card_congr (splitLeaf f p P a b hab hb)] at hs
  rw [← Finset.mul_prod_erase _ lo hmem, ← Finset.mul_prod_erase _ hi hmem, ← hrem]
  exact ⟨(Nat.mul_le_mul_right _ (h b (p a)).1).trans hs.1,
    hs.2.trans (Nat.mul_le_mul_right _ (h b (p a)).2)⟩
termination_by (unused f).card
decreasing_by rw [hrem]; exact Finset.card_erase_lt_of_mem hmem

/-- Degree bounds in any finite host, with no injectivity condition on the homs. -/
theorem extension_bounds [Finite B] [Finite V] (hS : S.Connected) (hT : T.IsTree)
    (f : S.Copy T) (p : S →g X) {d D : ℕ}
    (h : ∀ z, d ≤ Nat.card (X.neighborSet z) ∧ Nat.card (X.neighborSet z) ≤ D) :
    d ^ (Nat.card B - Nat.card A) ≤ Nat.card {q : T →g X // q.comp f.toHom = p} ∧
    Nat.card {q : T →g X // q.comp f.toHom = p} ≤ D ^ (Nat.card B - Nat.card A) := by
  have he : Nat.card (ListExt f p (fun _ _ => True)) =
      Nat.card {q : T →g X // q.comp f.toHom = p} := Nat.card_congr <|
    Equiv.subtypeEquivRight fun _ => ⟨fun h => RelHom.ext h.1,
      fun h => ⟨DFunLike.congr_fun h, fun _ => trivial⟩⟩
  have hb := list_extension_bounds hS hT f p (fun _ _ => True) (fun _ => trivial)
    (fun _ => d) (fun _ => D) (fun _ z => by simp only [and_true]; exact h z)
  simpa only [Finset.prod_const, card_unused, he] using hb

/-- Prescribing the value at any one new role costs a neighbor choice, even if
that role is not adjacent to the starting subtree. -/
theorem pinned_extension_le [Finite B] [Finite V] (hS : S.Connected) (hT : T.IsTree)
    (f : S.Copy T) (p : S →g X) {b : B} (hb : b ∉ Set.range f) (z : V) {D : ℕ}
    (h : ∀ x, Nat.card (X.neighborSet x) ≤ D) :
    Nat.card {q : T →g X // q.comp f.toHom = p ∧ q b = z} ≤ D ^ (Nat.card B - Nat.card A - 1) := by
  classical
  let P (w : B) (y : V) := w = b → y = z
  let hi (w : B) := if w = b then 1 else D
  have hu (w : B) (x : V) : Nat.card {y // X.Adj x y ∧ P w y} ≤ hi w := by
    by_cases hw : w = b
    · subst w; rw [show hi b = 1 by simp [hi]]
      exact (Nat.card_le_card_of_injective (fun _ : {y // X.Adj x y ∧ P b y} => ())
        (fun v w _ => Subtype.ext ((v.2.2 rfl).trans (w.2.2 rfl).symm))).trans_eq Nat.card_unique
    · exact (Nat.card_le_card_of_injective (fun y : {y // X.Adj x y ∧ P w y} =>
        (⟨y.1, y.2.1⟩ : X.neighborSet x)) (fun _ _ he => Subtype.ext (congrArg (fun u : X.neighborSet x => (u : V)) he))).trans
        ((h x).trans_eq (if_neg hw).symm)
  have hp (a : A) : P (f a) (p a) := fun he => (hb ⟨a, he⟩).elim
  have hu' := (list_extension_bounds hS hT f p P hp (fun _ => 0) hi
    (fun w x => ⟨Nat.zero_le _, hu w x⟩)).2
  have he : Nat.card (ListExt f p P) = Nat.card {q : T →g X // q.comp f.toHom = p ∧ q b = z} :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ =>
      ⟨fun h => ⟨RelHom.ext h.1, h.2 b rfl⟩, fun h =>
        ⟨DFunLike.congr_fun h.1, fun w (hw : w = b) => hw ▸ h.2⟩⟩
  have hm := mem_unused.mpr hb
  rw [he, ← Finset.mul_prod_erase _ hi hm, show hi b = 1 by simp [hi], one_mul,
    Finset.prod_eq_pow_card (b := D) (fun w hw => if_neg (Finset.mem_erase.mp hw).1),
    Finset.card_erase_of_mem hm, card_unused] at hu'
  exact hu'

private def rootCopy (T : SimpleGraph B) (b : B) : (⊥ : SimpleGraph Unit).Copy T :=
  Copy.bot ⟨fun _ => b, fun _ _ _ => Subsingleton.elim ..⟩

private def rootHom (X : SimpleGraph V) (x : V) : (⊥ : SimpleGraph Unit) →g X :=
  ⟨fun _ => x, False.elim⟩

private lemma restrict_root_iff (q : T →g X) (b : B) (x : V) :
    q.comp (rootCopy T b).toHom = rootHom X x ↔ q b = x :=
  ⟨fun he => DFunLike.congr_fun he (), fun he => RelHom.ext (fun _ => he)⟩

/-- Counts at a specified root value. -/
theorem rooted_bounds [Finite B] [Finite V] (hT : T.IsTree) (b : B) (x : V) {d D : ℕ}
    (h : ∀ z, d ≤ Nat.card (X.neighborSet z) ∧ Nat.card (X.neighborSet z) ≤ D) :
    d ^ (Nat.card B - 1) ≤ Nat.card {q : T →g X // q b = x} ∧
    Nat.card {q : T →g X // q b = x} ≤ D ^ (Nat.card B - 1) := by
  have hb := extension_bounds .of_subsingleton hT (rootCopy T b) (rootHom X x) h
  rwa [Nat.card_unique (α := Unit), Nat.card_congr (Equiv.subtypeEquivRight (fun q => restrict_root_iff q b x))] at hb

/-- Two distinct roles with specified images (not necessarily distinct images). -/
theorem two_pins_le [Finite B] [Finite V] (hT : T.IsTree) {a b : B} (hab : a ≠ b)
    (x y : V) {D : ℕ} (h : ∀ z, Nat.card (X.neighborSet z) ≤ D) :
    Nat.card {q : T →g X // q a = x ∧ q b = y} ≤ D ^ (Nat.card B - 2) := by
  have hn : b ∉ Set.range (rootCopy T a) := fun ⟨_, he⟩ => hab he
  have hu := pinned_extension_le .of_subsingleton hT (rootCopy T a) (rootHom X x) hn y h
  rwa [Nat.card_unique (α := Unit), Nat.sub_sub, Nat.card_congr (Equiv.subtypeEquivRight (fun q =>
    and_congr_left (fun _ => restrict_root_iff q a x)))] at hu

end TreeCount

namespace HostSeq
variable {β : ℝ} (H : HostSeq β) {A B : Type*} [Finite B]
variable {S : SimpleGraph A} {T : SimpleGraph B}

private lemma degree_card_bounds (i : ℕ) (z : H.V i) :
    H.d i ≤ Nat.card ((H.G i).neighborSet z) ∧ Nat.card ((H.G i).neighborSet z) ≤ H.K * H.d i := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact ⟨H.degLo i z, H.degHi i z⟩

/-- Fiber of restriction along a copy of a tree. For a graph embedding use `f.toCopy`. -/
theorem extension_bounds (hS : S.IsTree) (hT : T.IsTree) (f : S.Copy T) {i : ℕ} (p : S →g H.G i) :
    H.d i ^ (Nat.card B - Nat.card A) ≤ Nat.card {q : T →g H.G i // q.comp f.toHom = p} ∧
    Nat.card {q : T →g H.G i // q.comp f.toHom = p} ≤ (H.K * H.d i) ^ (Nat.card B - Nat.card A) :=
  TreeCount.extension_bounds hS.connected hT f p (H.degree_card_bounds i)

/-- Upper fiber bound with a further role pinned outside the copy. -/
theorem pinned_extension_le (hS : S.IsTree) (hT : T.IsTree) (f : S.Copy T) {i : ℕ}
    (p : S →g H.G i) {b : B} (hb : b ∉ Set.range f) (z : H.V i) :
    Nat.card {q : T →g H.G i // q.comp f.toHom = p ∧ q b = z} ≤
      (H.K * H.d i) ^ (Nat.card B - Nat.card A - 1) :=
  TreeCount.pinned_extension_le hS.connected hT f p hb z (fun x => (H.degree_card_bounds i x).2)

/-- Unnormalized hom count for a tree (including the one-vertex tree). -/
theorem card_hom_bounds (hT : T.IsTree) (i : ℕ) :
    H.n i * H.d i ^ (Nat.card B - 1) ≤ Nat.card (T →g H.G i) ∧
    Nat.card (T →g H.G i) ≤ H.n i * (H.K * H.d i) ^ (Nat.card B - 1) := by
  obtain ⟨b⟩ := hT.connected.nonempty
  have hc := TreeCount.card_sigma_bounds (fun z => TreeCount.rooted_bounds hT b z (H.degree_card_bounds i))
  rwa [Nat.card_congr (Equiv.sigmaFiberEquiv (fun q : T →g H.G i => q b)), Nat.card_fin] at hc

variable [Finite A]

/-- Sum the restriction fibers over the old maps satisfying an arbitrary predicate. -/
theorem card_lift_bounds (hS : S.IsTree) (hT : T.IsTree) (f : S.Copy T) (i : ℕ)
    (P : (A → H.V i) → Prop) :
    Nat.card {p : S →g H.G i // P p} * H.d i ^ (Nat.card B - Nat.card A) ≤
      Nat.card {q : T →g H.G i // P (q ∘ f)} ∧
    Nat.card {q : T →g H.G i // P (q ∘ f)} ≤
      Nat.card {p : S →g H.G i // P p} * (H.K * H.d i) ^ (Nat.card B - Nat.card A) := by
  let res (q : T →g H.G i) := q.comp f.toHom
  have he := Equiv.sigmaSubtypeFiberEquivSubtype res (p := fun q => P (q ∘ f)) (q := fun p => P p)
    (fun _ => Iff.rfl)
  have hc := TreeCount.card_sigma_bounds (fun p : {p : S →g H.G i // P p} => H.extension_bounds hS hT f p.1)
  rwa [Nat.card_congr he] at hc

/-! ### Calculus of normalized counts -/

theorem scale_pos (e i : ℕ) : 0 < H.scale e i :=
  mul_pos (by exact_mod_cast H.npos i) (pow_pos (by exact_mod_cast H.dpos i) e)

theorem scale_add (e k i : ℕ) : H.scale (e + k) i = H.scale e i * (H.d i : ℝ)^k := by
  simp only [scale, pow_add, mul_assoc]

theorem mass_nonneg (T : SimpleGraph B) (P : ∀ i, (B → H.V i) → Prop) (i : ℕ) :
    0 ≤ H.mass T P i := div_nonneg (Nat.cast_nonneg _) (H.scale_pos _ _).le

/-- It suffices to compare the predicates on actual homomorphisms at the index in question. -/
theorem mass_mono (T : SimpleGraph B) {P Q : ∀ i, (B → H.V i) → Prop} (i : ℕ)
    (h : ∀ q : T →g H.G i, P i q → Q i q) : H.mass T P i ≤ H.mass T Q i := by
  apply div_le_div_of_nonneg_right _ (H.scale_pos _ _).le
  exact_mod_cast Nat.card_le_card_of_injective
    (fun q : {q : T →g H.G i // P i q} => (⟨q.1, h q.1 q.2⟩ : {q : T →g H.G i // Q i q}))
    (fun _ _ he => Subtype.ext (congrArg (fun q : {q : T →g H.G i // Q i q} => q.1) he))

theorem mass_or_le (T : SimpleGraph B) (P Q : ∀ i, (B → H.V i) → Prop) (i : ℕ) :
    H.mass T (fun j q => P j q ∨ Q j q) i ≤ H.mass T P i + H.mass T Q i := by
  classical
  let := Fintype.ofFinite (T →g H.G i)
  unfold mass
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (H.scale_pos _ _).le
  simp only [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.card_subtype_or (fun q : T →g H.G i => P i q) (fun q => Q i q)

/-- Removing a bad event costs at most its mass, with no independence assumption. -/
theorem mass_sub_le_mass_and_not (T : SimpleGraph B) (P Q : ∀ i, (B → H.V i) → Prop) (i : ℕ) :
    H.mass T P i - H.mass T Q i ≤ H.mass T (fun j q => P j q ∧ ¬Q j q) i := by
  classical
  apply sub_le_iff_le_add.mpr
  exact (H.mass_mono T (Q := fun j q => (P j q ∧ ¬Q j q) ∨ Q j q) i
    (fun q hp => (em (Q i q)).elim Or.inr (fun hn => Or.inl ⟨hp, hn⟩))).trans
    (H.mass_or_le T _ _ i)

/-- Union bound over any finite type of tests. -/
theorem mass_exists_le_sum {R : Type*} [Fintype R] (T : SimpleGraph B)
    (P : R → ∀ i, (B → H.V i) → Prop) (i : ℕ) :
    H.mass T (fun j q => ∃ r, P r j q) i ≤ ∑ r, H.mass T (P r) i := by
  let Y := (r : R) × {q : T →g H.G i // P r i q}
  let Z := {q : T →g H.G i // ∃ r, P r i q}
  let forget : Y → Z := fun ⟨r, q⟩ => ⟨q.1, r, q.2⟩
  have hs : Surjective forget := by rintro ⟨q, r, hq⟩; exact ⟨⟨r, q, hq⟩, rfl⟩
  have hc := Nat.card_le_card_of_surjective forget hs
  change Nat.card Z ≤ Nat.card ((r : R) × {q : T →g H.G i // P r i q}) at hc
  rw [Nat.card_sigma] at hc
  unfold mass
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (inv_nonneg.mpr (H.scale_pos _ _).le)

/-- Uniform-cost union bound without needing a `Fintype` instance for the test roles. -/
theorem mass_exists_le_card_mul {R : Type*} [Finite R] (T : SimpleGraph B)
    (P : R → ∀ i, (B → H.V i) → Prop) (i : ℕ) {c : ℝ} (h : ∀ r, H.mass T (P r) i ≤ c) :
    H.mass T (fun j q => ∃ r, P r j q) i ≤ (Nat.card R : ℝ) * c := by
  let := Fintype.ofFinite R
  calc
    _ ≤ ∑ r, H.mass T (P r) i := H.mass_exists_le_sum T P i
    _ ≤ ∑ _ : R, c := Finset.sum_le_sum fun r _ => h r
    _ = _ := by simp

/-- The mass of all homomorphisms lies between `1` and the almost-regularity factor per edge. -/
theorem mass_true_bounds (hT : T.IsTree) (i : ℕ) :
    1 ≤ H.mass T (fun _ _ => True) i ∧ H.mass T (fun _ _ => True) i ≤ (H.K : ℝ) ^ (Nat.card B - 1) := by
  have hc := H.card_hom_bounds hT i
  unfold mass
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : T →g H.G i => trivial))]
  constructor
  · apply (le_div_iff₀ (H.scale_pos _ _)).mpr
    rw [one_mul, scale]; exact_mod_cast hc.1
  · apply (div_le_iff₀ (H.scale_pos _ _)).mpr
    calc
      _ ≤ (H.n i : ℝ) * ((H.K : ℝ) * H.d i) ^ (Nat.card B - 1) := by exact_mod_cast hc.2
      _ = _ := by rw [mul_pow, scale]; ring

theorem mass_le_of_isTree (hT : T.IsTree) (P : ∀ i, (B → H.V i) → Prop) (i : ℕ) :
    H.mass T P i ≤ (H.K : ℝ) ^ (Nat.card B - 1) :=
  (H.mass_mono T i (fun _ _ => trivial)).trans (H.mass_true_bounds hT i).2

/-- Pulling a test back along restriction to a subtree preserves its lower mass,
and increases it by at most `K` per newly exposed role. -/
theorem mass_lift_bounds (hS : S.IsTree) (hT : T.IsTree) (f : S.Copy T)
    (P : ∀ i, (A → H.V i) → Prop) (i : ℕ) :
    H.mass S P i ≤ H.mass T (fun j q => P j (q ∘ f)) i ∧
    H.mass T (fun j q => P j (q ∘ f)) i ≤ (H.K : ℝ) ^ (Nat.card B - Nat.card A) * H.mass S P i := by
  let k := Nat.card B - Nat.card A
  have hk : Nat.card B - 1 = Nat.card A - 1 + k := by
    have := Nat.card_le_card_of_injective _ f.injective
    have := Nat.card_pos_iff.mpr ⟨hS.connected.nonempty, inferInstance⟩
    dsimp only [k]; omega
  have hd : 0 < (H.d i : ℝ) ^ k := pow_pos (by exact_mod_cast H.dpos i) _
  have hs := H.scale_pos (Nat.card A - 1) i
  have hc := H.card_lift_bounds hS hT f i (P i)
  unfold mass
  rw [hk, scale_add]
  constructor
  · apply (le_div_iff₀ (mul_pos hs hd)).mpr
    rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
    exact_mod_cast hc.1
  · apply (div_le_iff₀ (mul_pos hs hd)).mpr
    calc
      _ ≤ (Nat.card {p : S →g H.G i // P i p} : ℝ) * ((H.K : ℝ) * H.d i) ^ k := by exact_mod_cast hc.2
      _ = _ := by change _ = (H.K : ℝ)^k * _ * _; rw [mul_pow]; field_simp [hs.ne']

/-- Bound a full-tree predicate by testing only a restriction to a connected copy. -/
theorem mass_le_of_restriction (hS : S.Connected) (hT : T.IsTree) (f : S.Copy T)
    {P : ∀ i, (A → H.V i) → Prop} {Q : ∀ i, (B → H.V i) → Prop} (i : ℕ)
    (h : ∀ q : T →g H.G i, Q i q → P i (q ∘ f)) :
    H.mass T Q i ≤ (H.K : ℝ) ^ (Nat.card B - Nat.card A) * H.mass S P i :=
  (H.mass_mono T i h).trans
    (H.mass_lift_bounds ⟨hS, hT.isAcyclic.comap f.toHom f.injective⟩ hT f P i).2

/-! ### Negligible deletion costs -/

theorem rare_iff (T : SimpleGraph B) (P : ∀ i, (B → H.V i) → Prop) :
    H.Rare T P ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, H.mass T P i < ε := by
  simp only [Rare, Metric.tendsto_nhds, Real.dist_eq, sub_zero, abs_of_nonneg (H.mass_nonneg T P _)]

theorem rare_mono (T : SimpleGraph B) {P Q : ∀ i, (B → H.V i) → Prop}
    (h : ∀ i (q : T →g H.G i), P i q → Q i q) (hQ : H.Rare T Q) : H.Rare T P :=
  squeeze_zero (H.mass_nonneg T P) (fun i => H.mass_mono T i (h i)) hQ

theorem rare_or (T : SimpleGraph B) {P Q : ∀ i, (B → H.V i) → Prop}
    (hP : H.Rare T P) (hQ : H.Rare T Q) : H.Rare T (fun i q => P i q ∨ Q i q) := by
  apply squeeze_zero (H.mass_nonneg T _) (H.mass_or_le T P Q)
  simpa only [add_zero] using (Filter.Tendsto.add hP hQ)

theorem rare_exists {R : Type*} [Finite R] (T : SimpleGraph B) (P : R → ∀ i, (B → H.V i) → Prop)
    (h : ∀ r, H.Rare T (P r)) : H.Rare T (fun i q => ∃ r, P r i q) := by
  let := Fintype.ofFinite R
  apply squeeze_zero (H.mass_nonneg T _) (H.mass_exists_le_sum T P)
  simpa only [Finset.sum_const_zero] using (tendsto_finsetSum Finset.univ (fun r _ => h r))

/-- A negligible deletion cost on the subtree remains negligible on the full tree. -/
theorem rare_lift (hS : S.IsTree) (hT : T.IsTree) (f : S.Copy T) {P : ∀ i, (A → H.V i) → Prop}
    (hP : H.Rare S P) : H.Rare T (fun i q => P i (q ∘ f)) := by
  apply squeeze_zero (H.mass_nonneg T _) (fun i => (H.mass_lift_bounds hS hT f P i).2)
  simpa only [mul_zero] using (Filter.Tendsto.const_mul ((H.K : ℝ)^(Nat.card B - Nat.card A)) hP)

theorem rare_lift_iff (hS : S.IsTree) (hT : T.IsTree) (f : S.Copy T) (P : ∀ i, (A → H.V i) → Prop) :
    H.Rare T (fun i q => P i (q ∘ f)) ↔ H.Rare S P :=
  ⟨fun h => squeeze_zero (H.mass_nonneg S P) (fun i => (H.mass_lift_bounds hS hT f P i).1) h,
    H.rare_lift hS hT f⟩

/-- A full-tree event which forces a rare test on a connected subgraph is rare. -/
theorem rare_of_restriction (hS : S.Connected) (hT : T.IsTree) (f : S.Copy T)
    {P : ∀ i, (A → H.V i) → Prop} {Q : ∀ i, (B → H.V i) → Prop}
    (h : ∀ i (q : T →g H.G i), Q i q → P i (q ∘ f)) (hP : H.Rare S P) : H.Rare T Q :=
  H.rare_mono T h (H.rare_lift ⟨hS, hT.isAcyclic.comap f.toHom f.injective⟩ hT f hP)

/-! ### Coincidences -/

/-- Charge a specified coincidence to two pins, summing over their common value. -/
theorem card_collision_le (hT : T.IsTree) {a b : B} (hab : a ≠ b) (i : ℕ) :
    Nat.card {q : T →g H.G i // q a = q b} ≤ H.n i * (H.K * H.d i) ^ (Nat.card B - 2) := by
  let Y := (z : H.V i) × {q : T →g H.G i // q a = z ∧ q b = z}
  let forget : Y → {q : T →g H.G i // q a = q b} := fun ⟨_, q⟩ => ⟨q.1, q.2.1.trans q.2.2.symm⟩
  have hs : Surjective forget := by rintro ⟨q, hq⟩; exact ⟨⟨q a, q, rfl, hq.symm⟩, rfl⟩
  have hc := TreeCount.card_sigma_bounds (fun z : H.V i => ⟨Nat.zero_le _,
    TreeCount.two_pins_le hT hab z z (fun x => (H.degree_card_bounds i x).2)⟩)
  exact (Nat.card_le_card_of_surjective forget hs).trans (by simpa only [Nat.card_fin] using hc.2)

/-- A prescribed pair of different roles collides at normalized cost `O(1/d)`. -/
theorem mass_collision_le (hT : T.IsTree) {a b : B} (hab : a ≠ b) (i : ℕ) :
    H.mass T (fun _ q => q a = q b) i ≤ (H.K : ℝ) ^ (Nat.card B - 2) / H.d i := by
  have ht : 1 < Nat.card B := by
    let := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  have he : Nat.card B - 1 = (Nat.card B - 2) + 1 := by omega
  have hd : (H.d i : ℝ) ≠ 0 := by exact_mod_cast (H.dpos i).ne'
  apply (div_le_iff₀ (H.scale_pos _ _)).mpr
  calc
    _ ≤ (H.n i : ℝ) * ((H.K : ℝ) * H.d i) ^ (Nat.card B - 2) := by exact_mod_cast H.card_collision_le hT hab i
    _ = _ := by rw [scale, he, pow_succ, mul_pow]; field_simp [hd]

theorem mass_eq_zero_of_forall_not (T : SimpleGraph B) {P : ∀ i, (B → H.V i) → Prop} (i : ℕ)
    (h : ∀ q : T →g H.G i, ¬P i q) : H.mass T P i = 0 := by
  have : IsEmpty {q : T →g H.G i // P i q} := ⟨fun q => h q.1 q.2⟩
  simp [mass]

/-- The finite union over all pairs costs at most `|T|²` times the one-pair bound.
This includes singleton trees, for which the event is empty. -/
theorem mass_noninjective_le (hT : T.IsTree) (i : ℕ) :
    H.mass T (fun _ q => ¬Injective q) i ≤
      (Nat.card B : ℝ)^2 * (H.K : ℝ) ^ (Nat.card B - 2) / H.d i := by
  classical
  let P (r : B × B) (j : ℕ) (q : B → H.V j) := r.1 ≠ r.2 ∧ q r.1 = q r.2
  let C := (H.K : ℝ) ^ (Nat.card B - 2) / H.d i
  have hu (r : B × B) : H.mass T (P r) i ≤ C := by
    by_cases he : r.1 = r.2
    · rw [H.mass_eq_zero_of_forall_not T i (fun _ h => h.1 he)]
      dsimp only [C]; positivity
    · exact (H.mass_mono T i (fun _ h => h.2)).trans (H.mass_collision_le hT he i)
  calc
    _ ≤ H.mass T (fun j q => ∃ r, P r j q) i := H.mass_mono T i fun q h => by
      obtain ⟨a, b, he, hne⟩ := not_injective_iff.mp h
      exact ⟨(a, b), hne, he⟩
    _ ≤ (Nat.card (B × B) : ℝ) * C := H.mass_exists_le_card_mul T P i hu
    _ = _ := by rw [Nat.card_prod, Nat.cast_mul]; dsimp only [C]; ring

private theorem tendsto_const_div_degree (c : ℝ) : Tendsto (fun i => c / (H.d i : ℝ)) atTop (𝓝 0) := by
  have hd : Tendsto (fun i => (H.d i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp H.dgrow
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hd).const_mul c

theorem rare_collision (hT : T.IsTree) {a b : B} (hab : a ≠ b) :
    H.Rare T (fun _ q => q a = q b) :=
  squeeze_zero (H.mass_nonneg T _) (H.mass_collision_le hT hab) (H.tendsto_const_div_degree _)

theorem rare_noninjective (hT : T.IsTree) : H.Rare T (fun _ q => ¬Injective q) :=
  squeeze_zero (H.mass_nonneg T _) (H.mass_noninjective_le hT) (H.tendsto_const_div_degree _)

end HostSeq
end Erdos571.Upper
