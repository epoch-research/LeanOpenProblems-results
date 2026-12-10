import Mathlib

/-!
# One-step densification for bipartite Turán numbers

The parts of a pattern are separate types: a relation `R : A → B → Prop` describes
its graph `relGraph R`. The two new roots in `Fplus R` are **not** adjacent.
All containment in the extremal-number statement is ordinary, non-induced graph
containment, not containment with a prescribed orientation of the parts.

Main interfaces: `extremalNumber_addRoots_le` for a graph on a specified
partition, and `extremalNumber_Fplus_le` for a pattern given by a relation.
The key finite estimate is `fourth_power_le`: if a bipartite `Fplus`-free host
has `m > 0` edges and minimum degree greater than `k > 0`, then
`k⁴ ≤ ex(2k,F) * m`. It counts length-three walks with distinct vertices and
uses uniform restriction to `k` vertices in each of the two hub neighborhoods.
A half-edge cut and low-degree pruning pass this estimate to arbitrary hosts.
-/

namespace Erdos571.Densification

open Finset SimpleGraph Function

variable {A B X Y V : Type*}

/-- The simple graph associated to a bipartite relation, with its parts tagged. -/
def relGraph (R : A → B → Prop) : SimpleGraph (A ⊕ B) where
  Adj
    | .inl a, .inr b | .inr b, .inl a => R a b
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) <;> exact id⟩
  loopless := ⟨by rintro (_ | _) <;> exact id⟩

/-- `none` on each side is universal to the *old* vertices on the other side. -/
def plusRel (R : A → B → Prop) : Option A → Option B → Prop
  | some a, some b => R a b
  | none, none => False
  | _, _ => True

/-- Add one root in each part, without adding a root-root edge. -/
abbrev Fplus (R : A → B → Prop) := relGraph (plusRel R)

@[simp] theorem Fplus_roots_not_adj (R : A → B → Prop) :
    ¬ (Fplus R).Adj (.inl none) (.inr none) := id

theorem relGraph_isBipartite (R : A → B → Prop) : (relGraph R).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) ?_⟩
  rintro (_ | _) (_ | _) h <;> first | contradiction | exact zero_ne_one | exact one_ne_zero

/-- The tags really are the two parts (also for `Fplus`, by applying this to `plusRel R`). -/
theorem relGraph_le_completeBipartiteGraph (R : A → B → Prop) :
    relGraph R ≤ completeBipartiteGraph A B := by
  rintro (_ | _) (_ | _) h <;> first | contradiction | simp [completeBipartiteGraph]

/-- A bipartition-preserving (not necessarily induced) copy. -/
def RelContains (R : A → B → Prop) (S : X → Y → Prop) : Prop :=
  ∃ f : A ↪ X, ∃ g : B ↪ Y, ∀ a b, R a b → S (f a) (g b)

theorem RelContains.isContained {R : A → B → Prop} {S : X → Y → Prop}
    (h : RelContains R S) : relGraph R ⊑ relGraph S := by
  obtain ⟨f, g, h⟩ := h
  refine ⟨⟨⟨Sum.map f g, ?_⟩, f.injective.sumMap g.injective⟩⟩
  rintro (_ | _) (_ | _) hab <;> first | contradiction | exact h _ _ hab

theorem RelContains.plus {R : A → B → Prop} {S : X → Y → Prop}
    (h : RelContains R S) : RelContains (plusRel R) (plusRel S) := by
  obtain ⟨f, g, h⟩ := h
  refine ⟨f.optionMap, g.optionMap, ?_⟩
  rintro (_ | _) (_ | _) hab <;> first | exact hab | trivial | exact h _ _ hab

/-- Exchanging the sides is a graph isomorphism. -/
def swapIso (R : A → B → Prop) : relGraph R ≃g relGraph (swap R) where
  toEquiv := Equiv.sumComm A B
  map_rel_iff' := by rintro (_ | _) (_ | _) <;> rfl

private theorem side_flip {R : A → B → Prop} {x z} (h : (relGraph R).Adj x z) :
    x.isLeft = !z.isLeft := by cases x <;> cases z <;> first | rfl | contradiction

private theorem oriented_of_preserves {R : A → B → Prop} {S : X → Y → Prop}
    (f : (relGraph R).Copy (relGraph S)) (hf : ∀ x, (f x).isLeft = x.isLeft) :
    RelContains R S := by
  have hL (a : A) : ∃ x, f (.inl a) = .inl x := Sum.isLeft_iff.mp (hf (.inl a))
  have hR (b : B) : ∃ y, f (.inr b) = .inr y := by
    cases he : f (.inr b) with
    | inr y => exact ⟨y, rfl⟩
    | inl x => simpa [he] using hf (.inr b)
  choose l hl using hL
  choose r hr using hR
  refine ⟨⟨l, fun a b h => Sum.inl.inj (f.injective ((hl a).trans ((congrArg Sum.inl h).trans (hl b).symm)))⟩,
    ⟨r, fun a b h => Sum.inr.inj (f.injective ((hr a).trans ((congrArg Sum.inr h).trans (hr b).symm)))⟩, ?_⟩
  intro a b h
  have hh := f.toHom.map_adj (show (relGraph R).Adj (.inl a) (.inr b) from h)
  change S (l a) (r b)
  change (relGraph S).Adj (f (.inl a)) (f (.inr b)) at hh
  rw [hl, hr] at hh
  exact hh

/-- Connectedness forces every ordinary copy to use a single orientation,
including when the pattern consists of just one vertex. -/
theorem orientations_of_isContained {R : A → B → Prop} {S : X → Y → Prop}
    (hc : (relGraph R).Connected) (h : relGraph R ⊑ relGraph S) :
    RelContains R S ∨ RelContains R (swap S) := by
  obtain ⟨f⟩ := h
  let same (x : A ⊕ B) := (f x).isLeft = x.isLeft
  have edge {x z} (h : (relGraph R).Adj x z) : same x ↔ same z := by
    change (f x).isLeft = x.isLeft ↔ _
    have hf : (f x).isLeft = !(f z).isLeft := side_flip (f.toHom.map_adj h)
    rw [side_flip h, hf]
    exact ⟨Bool.not_inj, congrArg (!·)⟩
  have along {x z} (w : (relGraph R).Walk x z) : same x ↔ same z := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (edge h).trans ih
  obtain ⟨x⟩ := hc.nonempty
  have hconst z : same x ↔ same z := (hc x z).elim along
  by_cases hs : same x
  · exact Or.inl (oriented_of_preserves f (fun z => (hconst z).mp hs))
  · right
    apply oriented_of_preserves ((swapIso S).toCopy.comp f)
    intro z
    have hn : ¬ same z := fun hz => hs ((hconst z).mpr hz)
    change ((f z).swap).isLeft = z.isLeft
    change (f z).isLeft ≠ z.isLeft at hn
    cases z <;> cases he : f _ <;> simp_all

/-- Adding both hubs respects ordinary containment when the source is connected. -/
theorem Fplus_mono {R : A → B → Prop} {S : X → Y → Prop}
    (hc : (relGraph R).Connected) (h : relGraph R ⊑ relGraph S) : Fplus R ⊑ Fplus S := by
  rcases orientations_of_isContained hc h with h | h
  · exact h.plus.isContained
  · refine h.plus.isContained.trans ⟨?_⟩
    refine ⟨⟨Sum.swap, ?_⟩, (Equiv.sumComm _ _).injective⟩
    rintro (a | b) (c | d) hab <;> first | contradiction | (cases a <;> cases d <;> exact hab) | (cases b <;> cases c <;> exact hab)

/-- The graph restricted to two finite sets. These are the *entire* vertex
sets, so there are no extraneous isolated vertices in the extremal bound. -/
abbrev rectGraph (R : X → Y → Prop) (s : Finset X) (t : Finset Y) :=
  relGraph (fun x : s => fun y : t => R x y)

private def adjoin {s : Finset X} (u : X) (h : u ∉ s) : Option s ↪ X where
  toFun o := o.elim u Subtype.val
  inj' := by
    rintro (_ | a) (_ | b) he
    · rfl
    · change u = ↑b at he
      exact (h (he.symm ▸ b.prop)).elim
    · change ↑a = u at he
      exact (h (he ▸ a.prop)).elim
    · exact congrArg some (Subtype.ext he)

/-- In a forbidden-`Fplus` host, *every* rectangle in the two neighborhoods,
with each hub excluded from the old vertices, is ordinary-`F`-free. There is
no hypothesis that the hubs are adjacent, or that they are nonadjacent. -/
theorem free_hub_rectangle {R : A → B → Prop} {S : X → Y → Prop}
    (hc : (relGraph R).Connected) (hH : (Fplus R).Free (relGraph S))
    {u : X} {v : Y} {s : Finset X} {t : Finset Y} (hu : u ∉ s) (hv : v ∉ t)
    (hs : ∀ x ∈ s, S x v) (ht : ∀ y ∈ t, S u y) : (relGraph R).Free (rectGraph S s t) := by
  intro h
  apply hH ((Fplus_mono hc h).trans (RelContains.isContained ?_))
  refine ⟨adjoin u hu, adjoin v hv, ?_⟩
  rintro (_ | x) (_ | y) hab
  · exact False.elim hab
  · exact ht y y.prop
  · exact hs x x.prop
  · exact hab

/-! ### Restriction to equal-sized parts -/

/-- Oriented edge count between two finite sets. -/
noncomputable def edges (S : X → Y → Prop) (s : Finset X) (t : Finset Y) : ℕ :=
  open Classical in ∑ x ∈ s, #(t.filter (S x))

open scoped Classical in
theorem edges_swap (S : X → Y → Prop) (s : Finset X) (t : Finset Y) :
    edges S s t = edges (swap S) t s :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow S

open scoped Classical in
theorem edges_eq_sum (S : X → Y → Prop) (s : Finset X) (t : Finset Y) :
    edges S s t = ∑ x ∈ s, ∑ y ∈ t, if S x y then 1 else 0 := by
  simp only [edges, card_filter]

private theorem avg_extend (f : X → ℝ) (D : ℝ) {k : ℕ} (hk : 0 < k)
    (s : Finset X) (hks : k ≤ #s)
    (h : ∀ p ⊆ s, #p = k → ∑ x ∈ p, f x ≤ #p * D) : ∑ x ∈ s, f x ≤ #s * D := by
  classical
  by_cases hsk : #s = k
  · exact h s Subset.rfl hsk
  by_cases low : ∃ a ∈ s, f a ≤ D
  · obtain ⟨a, ha, hlow⟩ := low
    have he : #(s.erase a) + 1 = #s := card_erase_add_one ha
    have ih := avg_extend f D hk (s.erase a) (by omega)
      (fun p hp => h p (hp.trans (erase_subset ..)))
    rw [← add_sum_erase s f ha, ← he, Nat.cast_add_one]
    linarith
  · obtain ⟨p, hp, hpk⟩ := exists_subset_card_eq hks
    have hn : p.Nonempty := card_pos.mp (hpk ▸ hk)
    have hlt := sum_lt_sum_of_nonempty hn (f := fun _ => D) (g := f)
      (fun a ha => lt_of_not_ge (fun hl => low ⟨a, hp ha, hl⟩))
    simp only [sum_const, nsmul_eq_mul] at hlt
    exact (not_lt_of_ge (h p hp hpk) hlt).elim
termination_by s.card
decreasing_by omega

/-- Uniform averaging, in both parts: a density bound for *every* `k` by `k`
restriction gives the same density bound on an arbitrarily unbalanced rectangle.
The proof peels one below-average weight at a time instead of dividing by
binomial coefficients. -/
theorem rectangle_density_of_balanced (S : X → Y → Prop) (s : Finset X) (t : Finset Y)
    {k : ℕ} (hk : 0 < k) (hs : k ≤ #s) (ht : k ≤ #t) {D : ℝ}
    (h : ∀ p ⊆ s, #p = k → ∀ q ⊆ t, #q = k → (edges S p q : ℝ) ≤ #p * (#q * D)) :
    (edges S s t : ℝ) ≤ #s * (#t * D) := by
  classical
  rw [edges, Nat.cast_sum]
  apply avg_extend _ _ hk s hs
  intro p hp hpk
  rw [← Nat.cast_sum, ← edges, edges_swap, edges, Nat.cast_sum, mul_left_comm]
  apply avg_extend _ _ hk t ht
  intro q hq hqk
  rw [← Nat.cast_sum, ← edges, ← edges_swap, mul_left_comm]
  exact h p hp hpk q hq hqk

open scoped Classical in
/-- The edge count of the graph on the restricted sum type is exactly the
relation count (there is no factor of two). -/
theorem card_edgeFinset_rectGraph (S : X → Y → Prop) (s : Finset X) (t : Finset Y) :
    #(rectGraph S s t).edgeFinset = edges S s t := by
  classical
  rw [← Nat.mul_left_cancel_iff (by decide : 0 < 2), two_mul_card_edgeFinset,
    Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp [rectGraph, relGraph, edges_eq_sum, -sum_boole, two_mul]
  change ((∑ y ∈ t.attach, ∑ x ∈ s.attach, if S x.val y.val then 1 else 0) +
    ∑ x ∈ s.attach, ∑ y ∈ t.attach, if S x.val y.val then 1 else 0) = _
  simp_rw [sum_attach t (fun y => ∑ x ∈ s.attach, if S x.val y then 1 else 0),
    sum_attach s (fun x => ∑ y ∈ t.attach, if S x y.val then 1 else 0)]
  simp_rw [fun y => sum_attach s (fun x => if S x y then 1 else 0),
    fun x => sum_attach t (fun y => if S x y then 1 else 0)]
  rw [sum_comm (s := t) (t := s)]

/-- Restricting either part gives an ordinary subgraph copy. -/
theorem rectGraph_mono (S : X → Y → Prop) {p s : Finset X} {q t : Finset Y}
    (hp : p ⊆ s) (hq : q ⊆ t) : rectGraph S p q ⊑ rectGraph S s t :=
  RelContains.isContained ⟨Set.embeddingOfSubset _ _ hp, Set.embeddingOfSubset _ _ hq,
    fun _ _ h => h⟩

/-- The extremal number on just `2*k` vertices controls the density in an
`F`-free rectangle whose two sides can be arbitrarily larger than `k`. -/
theorem edges_le_balanced_extremal {F : SimpleGraph V} (S : X → Y → Prop)
    (s : Finset X) (t : Finset Y) (hfree : F.Free (rectGraph S s t))
    {k : ℕ} (hk : 0 < k) (hs : k ≤ #s) (ht : k ≤ #t) :
    (edges S s t : ℝ) ≤ #s * (#t * ((extremalNumber (2 * k) F : ℝ) / ((k : ℝ) * k))) := by
  apply rectangle_density_of_balanced S s t hk hs ht
  intro p hp hpk q hq hqk
  have hf : F.Free (rectGraph S p q) := fun h => hfree (h.trans (rectGraph_mono S hp hq))
  classical
  have he : edges S p q ≤ extremalNumber (2 * k) F := by
    simpa [card_edgeFinset_rectGraph, hpk, hqk, two_mul] using card_edgeFinset_le_extremalNumber hf
  rw [hpk, hqk]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rwa [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero hk' hk'), Nat.cast_le]

/-- The usual unbalanced estimate `O(M m₀^y)`, for any forbidden graph `F`.
Here `M` and `m₀` denote the larger and the smaller part size. -/
theorem edges_le_unbalanced {F : SimpleGraph V} (S : X → Y → Prop)
    (s : Finset X) (t : Finset Y) (hfree : F.Free (rectGraph S s t)) {C y : ℝ}
    (hC : 0 ≤ C) (hex : ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + y)) :
    (edges S s t : ℝ) ≤ C * (2 : ℝ) ^ (1 + y) * (max #s #t : ℕ) * (min #s #t : ℕ) ^ y := by
  classical
  let k := min #s #t
  by_cases hk : k = 0
  · have hor : #s = 0 ∨ #t = 0 := by dsimp [k] at hk; omega
    rcases hor with h | h <;> have he := card_eq_zero.mp h <;> subst_vars <;>
      simp only [edges, filter_empty, card_empty, sum_const_zero, sum_empty, Nat.cast_zero] <;>
      positivity
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk'
  have hprod : (#s : ℝ) * #t = (k : ℝ) * (max #s #t : ℕ) := by
    exact_mod_cast (min_mul_max #s #t).symm
  change _ ≤ C * 2 ^ (1 + y) * (max #s #t : ℕ) * (k : ℝ) ^ y
  calc
    _ ≤ _ := edges_le_balanced_extremal S s t hfree hk' (min_le_left ..) (min_le_right ..)
    _ ≤ (#s : ℝ) * (#t * ((C * ((2 * k : ℕ) : ℝ) ^ (1 + y)) / ((k : ℝ) * k))) := by
      gcongr; exact hex (2 * k)
    _ = _ := by
      rw [← mul_assoc (#s : ℝ), hprod, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hkr.le, Real.rpow_add hkr, Real.rpow_one]
      field_simp

/-! ### Counting the three-edge walks with distinct vertices -/

/-- Neighbors of `x` in `t`, excluding `v` (a proposed hub). -/
noncomputable def punct (S : X → Y → Prop) (t : Finset Y) (x : X) (v : Y) :=
  open Classical in t.filter (fun y => S x y ∧ y ≠ v)

@[simp] theorem mem_punct {S : X → Y → Prop} {t : Finset Y} {x : X} {v y : Y} :
    y ∈ punct S t x v ↔ y ∈ t ∧ S x y ∧ y ≠ v := by classical simp [punct]

open scoped Classical in
private theorem punct_eq_erase (S : X → Y → Prop) (t : Finset Y) (x : X) (v : Y) :
    punct S t x v = (t.filter (S x)).erase v := by ext; simp [and_comm, and_assoc, and_left_comm]

open scoped Classical in
private theorem card_punct_lower {S : X → Y → Prop} {t : Finset Y} {x : X} (v : Y) {k : ℕ}
    (h : k < #(t.filter (S x))) : k ≤ #(punct S t x v) := by
  rw [punct_eq_erase]
  by_cases h' : v ∈ t.filter (S x)
  · rw [card_erase_of_mem h']; omega
  · simpa [erase_eq_of_notMem h'] using h.le

private noncomputable def bit (p : Prop) : ℕ := open Classical in if p then 1 else 0

private theorem sum_punct (S : X → Y → Prop) (t : Finset Y) (x : X) (v : Y) (f : Y → ℕ) :
    ∑ y ∈ punct S t x v, f y = ∑ y ∈ t, bit (S x y ∧ y ≠ v) * f y := by
  classical
  simp only [punct, sum_filter]
  apply sum_congr rfl; intro y _; by_cases h : S x y ∧ y ≠ v <;> simp [bit, h]

private theorem card_punct_sum (S : X → Y → Prop) (t : Finset Y) (x : X) (v : Y) :
    #(punct S t x v) = ∑ y ∈ t, bit (S x y ∧ y ≠ v) := by
  classical
  simp only [punct, card_filter, bit]
  exact sum_congr rfl fun y _ => by by_cases h : S x y ∧ y ≠ v <;> simp [h]

private theorem sum_swap_pairs {M : Type*} [AddCommMonoid M] (s : Finset X) (t : Finset Y)
    (f : X → Y → X → Y → M) :
    ∑ u ∈ s, ∑ v ∈ t, ∑ x ∈ s, ∑ y ∈ t, f u v x y =
      ∑ x ∈ s, ∑ y ∈ t, ∑ u ∈ s, ∑ v ∈ t, f u v x y := by
  simpa only [sum_product] using
    (sum_comm (s := s ×ˢ t) (t := s ×ˢ t) (f := fun p q => f p.1 p.2 q.1 q.2))

open scoped Classical in
/-- The exact hub double count. Each middle edge `xy` contributes one choice
of an outside neighbor of `y` other than `x`, times the analogous count for `x`.
In particular, a hub cannot be reused as an old pattern vertex. -/
theorem sum_hub_edges (S : X → Y → Prop) (s : Finset X) (t : Finset Y) :
    ∑ u ∈ s, ∑ v ∈ t, edges S (punct (swap S) s v u) (punct S t u v) =
      ∑ x ∈ s, ∑ y ∈ t, (if S x y then 1 else 0) *
        #(punct (swap S) s y x) * #(punct S t x y) := by
  classical
  calc
    _ = ∑ u ∈ s, ∑ v ∈ t, ∑ x ∈ s, ∑ y ∈ t,
        (if S x y then 1 else 0) * bit (S u y ∧ u ≠ x) * bit (S x v ∧ v ≠ y) := by
      simp only [edges_eq_sum, sum_punct, mul_sum, swap]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ =>
        sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : x = u
      · subst u; simp [bit]
      by_cases hy : y = v
      · subst v; simp [bit]
      simp [bit, hx, hy, Ne.symm hx, Ne.symm hy, mul_comm]
    _ = _ := by
      rw [sum_swap_pairs]
      simp only [card_punct_sum, swap, mul_sum, sum_mul]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm

open scoped Classical in
/-- A finite form of the counting step: if the minimum degrees exceed `k`
in a nonempty forbidden-`Fplus` relation, then `k⁴ ≤ ex(2k,F) · edges`.
This separates the entire density increment from real-power arithmetic. -/
theorem fourth_power_le {R : A → B → Prop} {S : X → Y → Prop}
    (hc : (relGraph R).Connected) (hH : (Fplus R).Free (relGraph S))
    (s : Finset X) (t : Finset Y) {k : ℕ} (hk : 0 < k) (hm : 0 < edges S s t)
    (hs : ∀ x ∈ s, k < #(t.filter (S x)))
    (ht : ∀ y ∈ t, k < #(s.filter (fun x => S x y))) :
    (k : ℝ) ^ 4 ≤ extremalNumber (2 * k) (relGraph R) * (edges S s t : ℝ) := by
  classical
  let E : ℝ := extremalNumber (2*k) (relGraph R)
  let D := E / ((k : ℝ) * k)
  have hD : 0 ≤ D := by dsimp [D, E]; positivity
  have localBound (u : X) (hu : u ∈ s) (v : Y) (hv : v ∈ t) :
      (edges S (punct (swap S) s v u) (punct S t u v) : ℝ) ≤
        #(s.filter (fun x => S x v)) * (#(t.filter (S u)) * D) := by
    have hh := free_hub_rectangle hc hH
      (u := u) (v := v) (s := punct (swap S) s v u) (t := punct S t u v)
      (fun h => (mem_punct.mp h).2.2 rfl) (fun h => (mem_punct.mp h).2.2 rfl)
      (fun x hx => (mem_punct.mp hx).2.1) (fun y hy => (mem_punct.mp hy).2.1)
    apply (edges_le_balanced_extremal S _ _ hh hk
      (card_punct_lower (S := swap S) u (ht v hv)) (card_punct_lower v (hs u hu))).trans
    rw [punct_eq_erase, punct_eq_erase]
    exact mul_le_mul (by exact_mod_cast card_erase_le) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_erase_le) hD) (by positivity) (by positivity)
  have lower : edges S s t * (k*k) ≤
      ∑ u ∈ s, ∑ v ∈ t, edges S (punct (swap S) s v u) (punct S t u v) := by
    rw [sum_hub_edges, edges_eq_sum]
    simp only [sum_mul, mul_assoc]
    refine sum_le_sum fun x hx => sum_le_sum fun y hy => Nat.mul_le_mul_left _ ?_
    exact Nat.mul_le_mul (card_punct_lower (S := swap S) x (ht y hy)) (card_punct_lower y (hs x hx))
  have upper := sum_le_sum (s := s) fun u hu => sum_le_sum (s := t) fun v hv => localBound u hu v hv
  have lower' : (edges S s t : ℝ) * (k*k) ≤
      ∑ u ∈ s, ∑ v ∈ t, (edges S (punct (swap S) s v u) (punct S t u v) : ℝ) := by
    exact_mod_cast lower
  have h := lower'.trans upper
  have degL : ∑ u ∈ s, (#(t.filter (S u)) : ℝ) = edges S s t := by rw [edges, Nat.cast_sum]
  have degR : ∑ v ∈ t, (#(s.filter (fun x => S x v)) : ℝ) = edges S s t := by
    rw [edges_swap, edges, Nat.cast_sum]
  have fact : ∑ u ∈ s, ∑ v ∈ t, (#(s.filter (fun x => S x v)) : ℝ) * (#(t.filter (S u)) * D) =
      (edges S s t : ℝ) * (edges S s t * D) := by
    simp_rw [← sum_mul, degR, ← mul_sum, ← sum_mul, degL]
  rw [fact] at h
  have hm' : 0 < (edges S s t : ℝ) := by exact_mod_cast hm
  have h' : (k:ℝ)*k ≤ edges S s t * D := le_of_mul_le_mul_left h hm'
  dsimp [D] at h'
  rw [← mul_div_assoc] at h'
  have := (le_div_iff₀ (by positivity : (0:ℝ) < k*k)).mp h'
  change (k:ℝ)^4 ≤ E * _
  nlinarith only [this]

/-! ### Pruning and the exponent -/

theorem edges_mono (S : X → Y → Prop) {p s : Finset X} {q t : Finset Y}
    (hp : p ⊆ s) (hq : q ⊆ t) : edges S p q ≤ edges S s t := by
  classical
  rw [edges, edges]
  exact (sum_le_sum (fun x _ => card_le_card (filter_subset_filter (S x) hq))).trans
    (sum_le_sum_of_subset hp)

open scoped Classical in
private theorem edges_erase_left (S : X → Y → Prop) {s : Finset X} (t : Finset Y)
    {u : X} (hu : u ∈ s) : #(t.filter (S u)) + edges S (s.erase u) t = edges S s t :=
  add_sum_erase s (fun x => #(t.filter (S x))) hu

open scoped Classical in
private theorem edges_erase_right (S : X → Y → Prop) (s : Finset X) {t : Finset Y}
    {v : Y} (hv : v ∈ t) : #(s.filter (fun x => S x v)) + edges S s (t.erase v) = edges S s t := by
  rw [edges_swap, edges_swap S s t]
  exact edges_erase_left (swap S) s hv

open scoped Classical in
/-- Delete vertices of degree at most `k`, preserving the strict density
inequality until both parts have minimum degree greater than `k`. -/
theorem prune (S : X → Y → Prop) (s : Finset X) (t : Finset Y) (k : ℕ)
    (h : k * (#s + #t) < edges S s t) :
    ∃ p ⊆ s, ∃ q ⊆ t, 0 < edges S p q ∧
      (∀ x ∈ p, k < #(q.filter (S x))) ∧ (∀ y ∈ q, k < #(p.filter (fun x => S x y))) := by
  classical
  by_cases hl : ∃ x ∈ s, #(t.filter (S x)) ≤ k
  · obtain ⟨x, hx, hlow⟩ := hl
    have he := edges_erase_left S t hx
    have ha := card_erase_add_one hx
    have hm : k * (#(s.erase x) + #t) + k = k * (#s + #t) := by rw [← ha]; ring
    obtain ⟨p, hp, q, hq, rest⟩ := prune S (s.erase x) t k (by omega)
    exact ⟨p, hp.trans (erase_subset ..), q, hq, rest⟩
  by_cases hr : ∃ y ∈ t, #(s.filter (fun x => S x y)) ≤ k
  · obtain ⟨y, hy, hlow⟩ := hr
    have he := edges_erase_right S s hy
    have ha := card_erase_add_one hy
    have hm : k * (#s + #(t.erase y)) + k = k * (#s + #t) := by rw [← ha]; ring
    obtain ⟨p, hp, q, hq, rest⟩ := prune S s (t.erase y) k (by omega)
    exact ⟨p, hp, q, hq.trans (erase_subset ..), rest⟩
  push Not at hl hr
  exact ⟨s, Subset.rfl, t, Subset.rfl, by omega, hl, hr⟩
termination_by s.card + t.card
decreasing_by all_goals omega

/-- An explicit uniform constant for the exponent step in general graphs. -/
noncomputable def stepConst (C y : ℝ) := 8 * (1 + (4 * C * (2:ℝ)^(1+y)) ^ (1/(2-y)))

private theorem recover_exponent {k n m C y : ℝ} (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hy : y < 1) (hm : m ≤ 4*n*k) (h : k^4 ≤ C * (2*k)^(1+y) * m) :
    m ≤ (stepConst C y / 2) * n^(1+1/(2-y)) := by
  let K := 4 * C * (2:ℝ)^(1+y)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hn' : 0 ≤ n := hn.le
  have hk' : 0 ≤ k := hk.le
  have hp : k^(2-y) ≤ K*n := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hk (2+y))).mp
    calc
      k^(2-y) * k^(2+y) = k^4 := by rw [← Real.rpow_add hk]; ring_nf; norm_num
      _ ≤ C * (2*k)^(1+y) * m := h
      _ ≤ C * (2*k)^(1+y) * (4*n*k) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = K*n * k^(2+y) := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hk',
          show (2+y) = (1+y)+1 by ring, Real.rpow_add hk (1+y) 1, Real.rpow_one]
        dsimp [K]; ring
  have h2 : 0 < 2-y := by linarith
  have hb : k ≤ (K*n)^(1/(2-y)) := by
    rw [one_div]; exact (Real.le_rpow_inv_iff_of_pos hk' (mul_nonneg hK hn') h2).mpr hp
  rw [Real.mul_rpow hK hn'] at hb
  rw [Real.rpow_add hn, Real.rpow_one]
  change m ≤ 8 * (1 + K^(1/(2-y))) / 2 * _
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 4*n)
  nlinarith only [hm, hmul, Real.rpow_pos_of_pos hn (1/(2-y)),
    mul_pos hn (Real.rpow_pos_of_pos hn (1/(2-y)))]

/-- The densification estimate on *arbitrary* bipartite host relations. There
is no regularity or minimum-degree assumption in this interface. -/
theorem edges_le_step {R : A → B → Prop} {S : X → Y → Prop}
    (hc : (relGraph R).Connected) (hH : (Fplus R).Free (relGraph S))
    {C y : ℝ} (hC : 0 ≤ C) (hy : y < 1)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n:ℝ)^(1+y))
    (s : Finset X) (t : Finset Y) :
    (edges S s t : ℝ) ≤ (stepConst C y / 2) * ((#s + #t : ℕ) : ℝ)^(1+1/(2-y)) := by
  classical
  let n := #s + #t
  let m := edges S s t
  change (m:ℝ) ≤ (stepConst C y / 2) * (n:ℝ)^(1+1/(2-y))
  have hconst : 0 ≤ (4*C*(2:ℝ)^(1+y))^(1/(2-y)) := Real.rpow_nonneg (by positivity) _
  by_cases hn : n = 0
  · have he : s = ∅ := Finset.card_eq_zero.mp (by dsimp [n] at hn; omega)
    have hm : m = 0 := by simp [m, he, edges]
    rw [hm, Nat.cast_zero, stepConst]; positivity
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hsmall : m < 2*n
  · have h2 : 0 ≤ 1/(2-y) := by positivity [show 0 < 2-y by linarith]
    have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn'
    have hpow := Real.one_le_rpow n1 h2
    have hnle : (n:ℝ) ≤ (n:ℝ)^(1+1/(2-y)) := by
      rw [Real.rpow_add hnpos, Real.rpow_one]; nlinarith [mul_le_mul_of_nonneg_left hpow hnpos.le]
    have hconst' : 2 ≤ stepConst C y / 2 := by unfold stepConst; linarith
    exact (show (m:ℝ) ≤ 2*n by exact_mod_cast hsmall.le).trans
      (mul_le_mul hconst' hnle (by positivity) (by linarith))
  let k := m / (2*n)
  have hk : 0 < k := Nat.div_pos (by omega) (by omega)
  have hle : k * (2*n) ≤ m := Nat.div_mul_le_self ..
  have hlt : k*n < m := by nlinarith [Nat.mul_pos hk hn']
  have hm : m ≤ 4*n*k := by
    have h0 := Nat.lt_mul_div_succ m (by omega : 0 < 2*n)
    change m < 2*n*(k+1) at h0
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ k from hk)]
  obtain ⟨p, hp, q, hq, hpq, hl, hr⟩ := prune S s t k hlt
  have hh := (fourth_power_le hc hH p q hk hpq hl hr).trans
    (mul_le_mul (hex (2*k)) (show (edges S p q : ℝ) ≤ m by exact_mod_cast edges_mono S hp hq)
      (by positivity) (by positivity))
  apply recover_exponent (k := (k:ℝ)) (by exact_mod_cast hk) (by exact_mod_cast hn') hC hy
    (by exact_mod_cast hm)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh

/-! ### From a bipartite host to the ordinary extremal number -/

private theorem edges_adj_comm (G : SimpleGraph V) (s t : Finset V) :
    edges G.Adj s t = edges G.Adj t s := by
  rw [edges_swap]; congr 1; funext a b; exact propext (G.adj_comm b a)

open scoped Classical in
private theorem edges_insert_left (S : X → Y → Prop) (s : Finset X) (t : Finset Y)
    {u : X} (hu : u ∉ s) : edges S (insert u s) t = #(t.filter (S u)) + edges S s t := by
  simp only [edges, sum_insert hu]

open scoped Classical in
/-- A cut retaining at least half the undirected edges. `edges G.Adj s s`
counts each original edge twice, whereas `edges G.Adj p q` counts it once. -/
theorem exists_cut (G : SimpleGraph V) (s : Finset V) :
    ∃ p q : Finset V, Disjoint p q ∧ p ∪ q = s ∧ edges G.Adj s s ≤ 4 * edges G.Adj p q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp [edges]⟩
  | @insert v s hv ih =>
    obtain ⟨p, q, hd, hpq, h⟩ := ih
    have hvp : v ∉ p := fun h' => hv (hpq ▸ mem_union_left _ h')
    have hvq : v ∉ q := fun h' => hv (hpq ▸ mem_union_right _ h')
    let d (r : Finset V) := #(r.filter (G.Adj v))
    have hds : d s = d p + d q := by
      dsimp [d]; rw [← hpq, filter_union, card_union_of_disjoint
        (hd.mono (filter_subset ..) (filter_subset ..))]
    have he : edges G.Adj (insert v s) (insert v s) = 2 * d s + edges G.Adj s s := by
      rw [edges_insert_left _ _ _ hv, edges_adj_comm G s, edges_insert_left _ _ _ hv]
      simp [d, filter_insert, two_mul, add_assoc]
    by_cases hdeg : d p ≤ d q
    · refine ⟨insert v p, q, disjoint_insert_left.mpr ⟨hvq, hd⟩, by simp [hpq], ?_⟩
      rw [he, edges_insert_left _ _ _ hvp]; change _ ≤ 4*(d q + _); omega
    · refine ⟨p, insert v q, disjoint_insert_right.mpr ⟨hvp, hd⟩, by simp [hpq], ?_⟩
      rw [he, edges_adj_comm G p, edges_insert_left _ _ _ hvq, edges_adj_comm G q]
      change _ ≤ 4*(d p + _); omega

/-- Disjoint sides ensure that the tagged graph of the cut embeds injectively
in the original host, even for patterns that are not complete bipartite. -/
theorem rectGraph_isContained (G : SimpleGraph V) {s t : Finset V} (h : Disjoint s t) :
    rectGraph G.Adj s t ⊑ G := by
  refine ⟨⟨⟨Sum.elim Subtype.val Subtype.val, ?_⟩, Sum.elim_injective.mpr
    ⟨Subtype.val_injective, Subtype.val_injective, ?_⟩⟩⟩
  · rintro (a | b) (c | d) hab <;> first | contradiction | exact hab | exact G.adj_symm hab
  · intro x y hxy
    exact Finset.disjoint_left.mp h x.prop (hxy ▸ y.prop)

private theorem edges_univ_rect (S : X → Y → Prop) (s : Finset X) (t : Finset Y) :
    edges (fun x : s => fun y : t => S x y) univ univ = edges S s t := by
  classical
  simp only [edges_eq_sum]
  simp_rw [fun x : X => sum_coe_sort t (fun y => if S x y then 1 else 0)]
  exact sum_coe_sort s (fun x => ∑ y ∈ t, if S x y then 1 else 0)

/-- Host version of the one-step theorem, with no bipartiteness assumption on `G`. -/
theorem card_edgeFinset_le_step {R : A → B → Prop} (hc : (relGraph R).Connected)
    {C y : ℝ} (hC : 0 ≤ C) (hy : y < 1)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n:ℝ)^(1+y))
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : (Fplus R).Free G) :
    (#G.edgeFinset : ℝ) ≤ stepConst C y * (Fintype.card V : ℝ)^(1+1/(2-y)) := by
  classical
  obtain ⟨p, q, hd, hpq, hedges⟩ := exists_cut G univ
  have h := edges_le_step hc (S := fun x : p => fun y : q => G.Adj x y)
    (fun h' => hG (h'.trans (rectGraph_isContained G hd))) hC hy hex univ univ
  have hcard : #p + #q = Fintype.card V := by rw [← card_union_of_disjoint hd, hpq, card_univ]
  simp only [edges_univ_rect, card_univ, Fintype.card_coe, hcard] at h
  have hdouble : edges G.Adj univ univ = 2 * #G.edgeFinset := by
    rw [G.two_mul_card_edgeFinset, Finset.card_filter, Fintype.sum_prod_type, edges_eq_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by by_cases h : G.Adj x y <;> simp [h]
  rw [hdouble] at hedges
  have hreal : 2 * (#G.edgeFinset : ℝ) ≤ 4 * (edges G.Adj p q : ℝ) := by exact_mod_cast hedges
  linarith

/-- **One-step densification.** If a connected bipartite pattern satisfies
`ex(n,F) ≤ C n^(1+y)`, adjoining two nonadjacent opposite-side roots gives
`ex(n,Fplus) ≤ C' n^(1+1/(2-y))` for every `n`, with `C' = stepConst C y`.
In particular this applies for all `0 < y < 1`. No regularity of the host,
orientation convention for copies, or lower bound on `n` is assumed. -/
theorem extremalNumber_Fplus_le {R : A → B → Prop} (hc : (relGraph R).Connected)
    {C y : ℝ} (hy : y < 1)
    (hex : ∀ n : ℕ, (extremalNumber n (relGraph R) : ℝ) ≤ C * (n:ℝ)^(1+y)) (n : ℕ) :
    (extremalNumber n (Fplus R) : ℝ) ≤ stepConst C y * (n:ℝ)^(1+1/(2-y)) := by
  have hC : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hex 1)
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by unfold stepConst; positivity)).mpr
  exact fun G _ hG => card_edgeFinset_le_step hc hC hy hex G hG

/-- When `F` has an edge, the output is connected. This lets the exponent
step be applied again: the chosen edge links the two stars of the new roots. -/
theorem Fplus_connected_of_edge {R : A → B → Prop} (h : ∃ a b, R a b) : (Fplus R).Connected := by
  obtain ⟨a, b, hab⟩ := h
  have left (b' : B) : (Fplus R).Adj (.inl none) (.inr (some b')) := trivial
  have right (a' : A) : (Fplus R).Adj (.inr none) (.inl (some a')) := trivial
  have old : (Fplus R).Adj (.inr (some b)) (.inl (some a)) := hab
  have bridge := ((left b).reachable.trans old.reachable).trans (right a).symm.reachable
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨.inl none, ?_⟩
  rintro (_ | _) <;> rename_i x <;> cases x with
  | none => first | exact .rfl | exact bridge
  | some w => first | exact bridge.trans (right w).reachable | exact (left w).reachable

/-! ### Interface for a graph with a specified bipartition -/

/-- Recover a graph on `A ⊕ B` from its cross-part adjacency, provided it
has no same-side edges (`F ≤ completeBipartiteGraph A B`). -/
theorem relGraph_cross_eq {F : SimpleGraph (A ⊕ B)} (h : F ≤ completeBipartiteGraph A B) :
    relGraph (fun a b => F.Adj (.inl a) (.inr b)) = F := by
  ext (a | b) (c | d)
  · exact ⟨False.elim, fun ha => by simpa [completeBipartiteGraph] using h ha⟩
  · rfl
  · exact F.adj_comm _ _
  · exact ⟨False.elim, fun ha => by simpa [completeBipartiteGraph] using h ha⟩

/-- The graph-level version of `Fplus` for the specified parts `A, B`. -/
abbrev addRoots (F : SimpleGraph (A ⊕ B)) : SimpleGraph (Option A ⊕ Option B) :=
  Fplus (fun a b => F.Adj (.inl a) (.inr b))

/-- One-step densification with a `SimpleGraph` as input and a `SimpleGraph`
as output. The input bipartition is recorded by the subgraph hypothesis. -/
theorem extremalNumber_addRoots_le {F : SimpleGraph (A ⊕ B)} (hpart : F ≤ completeBipartiteGraph A B)
    (hc : F.Connected) {C y : ℝ} (hy : y < 1)
    (hex : ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + y)) (n : ℕ) :
    (extremalNumber n (addRoots F) : ℝ) ≤ stepConst C y * (n : ℝ) ^ (1 + 1 / (2 - y)) :=
  extremalNumber_Fplus_le (by simpa only [relGraph_cross_eq hpart] using hc) hy
    (by simpa only [relGraph_cross_eq hpart] using hex) n

end Erdos571.Densification
