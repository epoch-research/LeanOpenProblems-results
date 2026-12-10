import Submission.ShortPath

/-!
# Counting labelled paths

The degree bounds count ordered paths (not paths modulo reversal).  An arbitrary
nonempty set of prescribed positions suffices: expose one position next to the
already prescribed set at each step.  Contiguous restrictions, in particular,
can be extended at the cost of one degree factor per missing vertex.

Light paths with prescribed ends are instead counted by splitting at an internal
vertex in a small hitting set. Their uniform bound `M` needs no degree hypothesis.
The last section counts paths containing a rich proper window by a union bound.
-/

namespace Erdos571.SP

open Finset Function

variable {V : Type*} {G : SimpleGraph V}

/-- Coordinatewise reconstruction of a labelled path. -/
theorem Path.ext {j : ℕ} {p q : Path G j} (h : ∀ t, p.val t = q.val t) : p = q :=
  Subtype.ext (Embedding.ext h)

/-- Embed the positions of a window of length `i`, starting at position `a`. -/
def Path.subindex {j : ℕ} (a i : ℕ) (h : a + i ≤ j) : Fin (i+1) ↪ Fin (j+1) where
  toFun t := ⟨a + t.val, by have := t.isLt; omega⟩
  inj' t u e := Fin.ext (by
    have e' := congrArg Fin.val e
    change a + t.val = a + u.val at e'
    omega)

@[simp] theorem Path.subindex_val {a i j : ℕ} (h : a + i ≤ j) (t : Fin (i+1)) :
    (Path.subindex a i h t).val = a + t.val := rfl

/-- The oriented contiguous subpath on positions `a, ..., a+i`. -/
def Path.subpath {j : ℕ} (p : Path G j) (a i : ℕ) (h : a+i ≤ j) : Path G i :=
  ⟨(Path.subindex a i h).trans p.val, fun t =>
    p.property ⟨a+t.val, by have := t.isLt; omega⟩⟩

@[simp] theorem Path.subpath_apply {j : ℕ} (p : Path G j) (a i : ℕ) (h : a+i ≤ j)
    (t : Fin (i+1)) : (p.subpath a i h).val t = p.val (Path.subindex a i h t) := rfl

private theorem exists_boundary {j : ℕ} (S : Finset (Fin (j+1))) (hs : S.Nonempty)
    (hu : S ≠ univ) : ∃ u ∈ S, ∃ v ∉ S, ∀ p : Path G j, G.Adj (p.val u) (p.val v) := by
  by_contra hn
  have step (k : Fin j) : k.castSucc ∈ S ↔ k.succ ∈ S := by
    constructor
    · intro hk
      by_contra hk'
      exact hn ⟨_, hk, _, hk', fun p => p.property k⟩
    · intro hk
      by_contra hk'
      exact hn ⟨_, hk, _, hk', fun p => (p.property k).symm⟩
  have same (t : Fin (j+1)) : 0 ∈ S ↔ t ∈ S :=
    Fin.induction Iff.rfl (fun k ih => ih.trans (step k)) t
  obtain ⟨t, ht⟩ := hs
  exact hu (eq_univ_iff_forall.mpr (fun u => (same u).mp ((same t).mpr ht)))

section Degree

variable [Fintype V] [DecidableRel G.Adj] {D : ℕ}

/-- The degree bound for any family agreeing on `S`. No consistency, contiguity,
    or spacing requirement on the prescribed coordinates is necessary. -/
theorem card_pathFamily_le_of_agreeOn (hD : G.maxDegree ≤ D) {j : ℕ}
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) (P : Finset (Path G j))
    (hfix : ∀ p ∈ P, ∀ q ∈ P, ∀ t ∈ S, p.val t = q.val t) :
    P.card ≤ D ^ (j+1-S.card) := by
  classical
  revert hS P
  apply Finset.strongDownwardInduction (n := Fintype.card (Fin (j+1))) ?_ S S.card_le_univ
  intro S ih _ hS P hfix
  by_cases hu : S = univ
  · subst S
    simp only [card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
    exact card_le_one.mpr fun p hp q hq => Path.ext (fun t => hfix p hp q hq t (mem_univ t))
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  obtain ⟨u, huS, v, hvS, hadj⟩ := exists_boundary (G := G) S hS hu
  let T := insert v S
  have he : j+1-T.card + 1 = j+1-S.card := by
    have hlt : S.card < j+1 := by
      simpa using card_lt_card (ssubset_univ_iff.mpr hu)
    dsimp only [T]
    rw [card_insert_of_notMem hvS]
    omega
  have hmaps (p) (hp : p ∈ P) : p.val v ∈ G.neighborFinset (p₀.val u) := by
    apply (G.mem_neighborFinset _ _).mpr
    rw [← hfix p hp p₀ hp₀ u huS]
    exact hadj p
  calc
    P.card ≤ D ^ (j+1-T.card) * (G.neighborFinset (p₀.val u)).card := by
      apply card_le_mul_card_image_of_maps_to (f := fun p : Path G j => p.val v) hmaps
      intro z _
      apply ih T.card_le_univ (ssubset_insert hvS) ⟨v, mem_insert_self ..⟩
      intro p hp q hq t ht
      rcases mem_filter.mp hp with ⟨hp, hpv⟩
      rcases mem_filter.mp hq with ⟨hq, hqv⟩
      rcases mem_insert.mp ht with rfl | ht
      · exact hpv.trans hqv.symm
      · exact hfix p hp q hq t ht
    _ ≤ D ^ (j+1-T.card) * D := Nat.mul_le_mul_left _ (by
      rw [G.card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree _).trans hD)
    _ = D ^ (j+1-S.card) := by rw [← pow_succ, he]

open scoped Classical in
/-- Fixed values at any nonempty collection of positions; the assignment is
    defined only on that collection. -/
theorem card_paths_fixed_on_le (hD : G.maxDegree ≤ D) {j : ℕ}
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) (f : S → V) :
    (univ.filter (fun p : Path G j => ∀ t : S, p.val t = f t)).card ≤ D ^ (j+1-S.card) := by
  apply card_pathFamily_le_of_agreeOn hD S hS
  intro p hp q hq t ht
  exact ((mem_filter.mp hp).2 ⟨t, ht⟩).trans (((mem_filter.mp hq).2 ⟨t, ht⟩).symm)

open scoped Classical in
/-- Fixed values supplied as a total assignment; values off `S` are irrelevant. -/
theorem card_paths_fixed_le (hD : G.maxDegree ≤ D) {j : ℕ}
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) (f : Fin (j+1) → V) :
    (univ.filter (fun p : Path G j => ∀ t ∈ S, p.val t = f t)).card ≤ D ^ (j+1-S.card) := by
  apply card_pathFamily_le_of_agreeOn hD S hS
  intro p hp q hq t ht
  exact ((mem_filter.mp hp).2 t ht).trans (((mem_filter.mp hq).2 t ht).symm)

open scoped Classical in
/-- The single-position special case, including internal positions. -/
theorem card_paths_through_le (hD : G.maxDegree ≤ D) {j : ℕ} (t : Fin (j+1)) (x : V) :
    (univ.filter (fun p : Path G j => p.val t = x)).card ≤ D^j := by
  simpa using card_paths_fixed_le hD {t} (singleton_nonempty _) (fun _ => x)

/-- Without prescribed positions, choose the starting vertex freely. -/
theorem card_paths_le (hD : G.maxDegree ≤ D) (j : ℕ) :
    Nat.card (Path G j) ≤ Fintype.card V * D^j := by
  classical
  rw [Nat.card_eq_fintype_card, ← card_univ (α := Path G j), ← card_univ (α := V), mul_comm]
  apply card_le_mul_card_image_of_maps_to (f := fun p : Path G j => p.start)
    (fun _ _ => mem_univ _) (D^j)
  exact fun x _ => card_paths_through_le hD 0 x

open scoped Classical in
/-- A prescribed oriented `i`-path in a specified window has at most `D^(j-i)`
    extensions to an oriented `j`-path. This includes `i = 0` and `i = j`. -/
theorem card_subpath_extensions_le (hD : G.maxDegree ≤ D) {j : ℕ} (a i : ℕ)
    (h : a+i ≤ j) (q : Path G i) :
    (univ.filter (fun p : Path G j => p.subpath a i h = q)).card ≤ D^(j-i) := by
  let S := univ.map (Path.subindex a i h)
  have hS : S.Nonempty := ⟨_, mem_map_of_mem _ (mem_univ (0 : Fin (i+1)))⟩
  have bound := card_pathFamily_le_of_agreeOn hD S hS
    (univ.filter (fun p : Path G j => p.subpath a i h = q)) (by
      intro p hp r hr t ht
      obtain ⟨k, _, rfl⟩ := mem_map.mp ht
      change (p.subpath a i h).val k = (r.subpath a i h).val k
      rw [(mem_filter.mp hp).2, (mem_filter.mp hr).2])
  simpa [S] using bound

end Degree

@[simp] theorem Path.subpath_start {j : ℕ} (p : Path G j) (a i : ℕ) (h : a+i ≤ j) :
    (p.subpath a i h).start = p.val ⟨a, by omega⟩ := rfl

@[simp] theorem Path.subpath_finish {j : ℕ} (p : Path G j) (a i : ℕ) (h : a+i ≤ j) :
    (p.subpath a i h).finish = p.val ⟨a+i, by omega⟩ := rfl

/-- Prefix ending at `t`. -/
def Path.take {j : ℕ} (p : Path G j) (t : Fin (j+1)) : Path G t.val :=
  p.subpath 0 t.val (by have := t.isLt; omega)

/-- Suffix beginning at `t`. The vertex at `t` belongs to both pieces. -/
def Path.drop {j : ℕ} (p : Path G j) (t : Fin (j+1)) : Path G (j-t.val) :=
  p.subpath t.val (j-t.val) (by have := t.isLt; omega)

@[simp] theorem Path.take_start {j : ℕ} (p : Path G j) (t : Fin (j+1)) :
    (p.take t).start = p.start := rfl

@[simp] theorem Path.take_finish {j : ℕ} (p : Path G j) (t : Fin (j+1)) :
    (p.take t).finish = p.val t := by simp [Path.take]

@[simp] theorem Path.drop_start {j : ℕ} (p : Path G j) (t : Fin (j+1)) :
    (p.drop t).start = p.val t := rfl

@[simp] theorem Path.drop_finish {j : ℕ} (p : Path G j) (t : Fin (j+1)) :
    (p.drop t).finish = p.finish := by
  change p.val (Path.subindex t.val (j-t.val) _ (Fin.last _)) = p.val (Fin.last j)
  exact congrArg p.val (Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt)))

/-- Two contiguous pieces on opposite sides of a split determine the whole path. -/
theorem Path.eq_of_take_drop_eq {j : ℕ} (t : Fin (j+1)) {p q : Path G j}
    (h₁ : p.take t = q.take t) (h₂ : p.drop t = q.drop t) : p = q := by
  apply Path.ext
  intro v
  by_cases h : v.val ≤ t.val
  · let k : Fin (t.val+1) := ⟨v.val, by omega⟩
    have he := congrArg (fun r : Path G t.val => r.val k) h₁
    have hk : Path.subindex 0 t.val (by have := t.isLt; omega) k = v :=
      Fin.ext (by simp [k])
    simpa only [Path.take, Path.subpath_apply, hk] using he
  · let k : Fin (j-t.val+1) := ⟨v.val-t.val, by have := v.isLt; omega⟩
    have he := congrArg (fun r : Path G (j-t.val) => r.val k) h₂
    have hk : Path.subindex t.val (j-t.val) (by have := t.isLt; omega) k = v :=
      Fin.ext (by change t.val + (v.val - t.val) = v.val; omega)
    simpa only [Path.drop, Path.subpath_apply, hk] using he

/-- Lightness includes the full window, so it passes to every contiguous subpath. -/
theorem Light.subpath {j : ℕ} {p : Path G j} {A : ℕ → ℕ} (hp : Light G A p)
    (a i : ℕ) (h : a+i ≤ j) : Light G A (p.subpath a i h) := by
  intro u v huv
  simpa only [Path.subindex_val, Nat.add_sub_add_left, Path.subpath_apply] using
    hp (Path.subindex a i h u) (Path.subindex a i h v) (by
      simpa only [Path.subindex_val, Nat.add_sub_add_left] using huv)

theorem Light.not_rich {j : ℕ} {p : Path G j} {A : ℕ → ℕ} (hp : Light G A p)
    (hj : 2 ≤ j) : ¬ Rich G j (A j) p.start p.finish := by
  simpa [Path.start, Path.finish] using hp 0 (Fin.last j) (by simpa using hj)

/-- Negating quantitative avoidance yields a single small set hitting every
    path with the specified ends in a strictly internal vertex. -/
theorem not_rich_iff_exists_hittingSet {j K : ℕ} {x y : V} : ¬ Rich G j K x y ↔
    ∃ S : Finset V, S.card ≤ K ∧ ∀ p : Path G j, p.start = x → p.finish = y →
      ∃ t : Fin (j+1), 0 < t.val ∧ t.val < j ∧ p.val t ∈ S := by
  classical
  unfold Rich Path.Avoids
  push Not
  rfl

section LightCount

variable [Fintype V]

open scoped Classical in
/-- The finite family of light paths with the prescribed ordered ends. -/
noncomputable def lightPaths (G : SimpleGraph V) (A : ℕ → ℕ) (j : ℕ) (x y : V) :
    Finset (Path G j) := univ.filter (fun p => p.start = x ∧ p.finish = y ∧ Light G A p)

@[simp] theorem mem_lightPaths {A : ℕ → ℕ} {j : ℕ} {x y : V} {p : Path G j} :
    p ∈ lightPaths G A j x y ↔ p.start = x ∧ p.finish = y ∧ Light G A p := by
  simp [lightPaths]

open scoped Classical in
/-- With the split vertex fixed, independently counting the two light pieces
    is an upper bound; no claim of disjointness for arbitrary pairs is needed. -/
theorem card_lightPaths_split_le (A : ℕ → ℕ) {j : ℕ} (x y z : V) (t : Fin (j+1)) :
    ((lightPaths G A j x y).filter (fun p => p.val t = z)).card ≤
      (lightPaths G A t.val x z).card * (lightPaths G A (j-t.val) z y).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p : Path G j => (p.take t, p.drop t))
  · intro p hp
    obtain ⟨hp, hz⟩ := mem_filter.mp hp
    obtain ⟨hx, hy, hl⟩ := mem_lightPaths.mp hp
    have ht := t.isLt
    exact mem_product.mpr ⟨mem_lightPaths.mpr ⟨by simpa using hx, by simpa using hz,
      hl.subpath 0 t.val (by omega)⟩, mem_lightPaths.mpr ⟨by simpa using hz, by simpa using hy,
      hl.subpath t.val (j-t.val) (by omega)⟩⟩
  · intro p _ q _ h
    exact Path.eq_of_take_drop_eq t (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- At lengths zero and one the ordered ends determine the entire path. -/
theorem card_lightPaths_le_one (A : ℕ → ℕ) {j : ℕ} (hj : j ≤ 1) (x y : V) :
    (lightPaths G A j x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp₀, hp₁, _⟩ := mem_lightPaths.mp hp
  obtain ⟨hq₀, hq₁, _⟩ := mem_lightPaths.mp hq
  apply Path.ext
  intro t
  by_cases ht : t.val = 0
  · have he : t = 0 := Fin.ext ht
    rw [he]; exact hp₀.trans hq₀.symm
  · have he : t = Fin.last j := Fin.ext (by change t.val = j; have := t.isLt; omega)
    rw [he]; exact hp₁.trans hq₁.symm

private theorem card_le_sum_of_cover {α β : Type*} (P : Finset α) (T : Finset β)
    (B : β → Finset α) (hc : ∀ p ∈ P, ∃ t ∈ T, p ∈ B t) :
    P.card ≤ ∑ t ∈ T, (B t).card := by
  classical
  exact (card_le_card (show P ⊆ T.biUnion B from fun p hp => mem_biUnion.mpr (hc p hp))).trans
    card_biUnion_le

/-- Sum over a hitting vertex and its internal position before applying any
    numerical induction hypothesis. The cover need not be disjoint. -/
theorem card_lightPaths_le_sum_of_hits (A : ℕ → ℕ) (n : ℕ) (x y : V) (S : Finset V)
    (hhit : ∀ p ∈ lightPaths G A (n+2) x y, ∃ t : Fin (n+3),
      0 < t.val ∧ t.val < n+2 ∧ p.val t ∈ S) :
    (lightPaths G A (n+2) x y).card ≤ ∑ k : Fin (n+1), ∑ z ∈ S,
      (lightPaths G A (k.val+1) x z).card * (lightPaths G A (n+2-(k.val+1)) z y).card := by
  classical
  let T := (univ : Finset (Fin (n+1))) ×ˢ S
  let B (u : Fin (n+1) × V) := (lightPaths G A (n+2) x y).filter
    (fun p => p.val u.1.succ.castSucc = u.2)
  calc
    _ ≤ ∑ u ∈ T, (B u).card := card_le_sum_of_cover _ T B (by
      intro p hp
      obtain ⟨t, ht₀, ht₁, htS⟩ := hhit p hp
      let k : Fin (n+1) := ⟨t.val-1, by omega⟩
      have hk : k.succ.castSucc = t := Fin.ext (by change t.val-1+1 = t.val; omega)
      exact ⟨(k, p.val t), mem_product.mpr ⟨mem_univ _, htS⟩,
        mem_filter.mpr ⟨hp, by change p.val k.succ.castSucc = p.val t; rw [hk]⟩⟩)
    _ = ∑ k : Fin (n+1), ∑ z ∈ S, (B (k,z)).card := by
      dsimp only [T]; rw [sum_product]
    _ ≤ _ := sum_le_sum (fun k _ => sum_le_sum (fun z _ =>
      card_lightPaths_split_le A x y z k.succ.castSucc))

end LightCount

/-- Uniform positive bound for the number of light paths on prescribed ends.
    For length `j ≥ 2` the sum is over the internal split positions `1,...,j-1`.
    In particular neither the graph order nor its degree appears in `M`. -/
def M (A : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n+2 => max 1 (A (n+2) * ∑ k : Fin (n+1), M A (k.val+1) * M A (n+2-(k.val+1)))
termination_by j => j
decreasing_by all_goals have := k.isLt; omega

theorem one_le_M (A : ℕ → ℕ) (j : ℕ) : 1 ≤ M A j := by
  rcases j with _ | (_ | n)
  · rw [M]
  · rw [M]
  · rw [M]; exact le_max_left ..

/-- Later choices of thresholds cannot change a bound already obtained at length `j`. -/
theorem M_congr {A B : ℕ → ℕ} (j : ℕ) (h : ∀ i, 2 ≤ i → i ≤ j → A i = B i) :
    M A j = M B j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | (_ | n)
    · simp [M]
    · simp [M]
    conv_lhs => rw [M]
    conv_rhs => rw [M]
    refine congrArg (max 1) (congrArg₂ (· * ·) (h _ (by omega) le_rfl) (sum_congr rfl ?_))
    intro k _
    have hk := k.isLt
    exact congrArg₂ (· * ·) (ih _ (by omega) (fun i h₂ hi => h i h₂ (by omega)))
      (ih _ (by omega) (fun i h₂ hi => h i h₂ (by omega)))

/-- Strong induction on length gives a uniform bound on light paths for each
    ordered pair. At length at least two a nonempty family yields, by non-richness
    of the whole path, a hitting set of size at most `A j`. -/
theorem card_lightPaths_le [Fintype V] (A : ℕ → ℕ) (j : ℕ) (x y : V) :
    (lightPaths G A j x y).card ≤ M A j := by
  classical
  induction j using Nat.strong_induction_on generalizing x y with
  | h j ih =>
    rcases j with _ | (_ | n)
    · rw [M]; exact card_lightPaths_le_one A (by decide) x y
    · rw [M]; exact card_lightPaths_le_one A (by decide) x y
    rcases (lightPaths G A (n+2) x y).eq_empty_or_nonempty with he | ⟨p, hp⟩
    · simp [he]
    obtain ⟨hx, hy, hl⟩ := mem_lightPaths.mp hp
    have hn := hl.not_rich (by omega)
    rw [hx, hy] at hn
    obtain ⟨S, hS, hhit⟩ := not_rich_iff_exists_hittingSet.mp hn
    let U (k : Fin (n+1)) := M A (k.val+1) * M A (n+2-(k.val+1))
    calc
      _ ≤ ∑ k : Fin (n+1), ∑ z ∈ S, (lightPaths G A (k.val+1) x z).card *
          (lightPaths G A (n+2-(k.val+1)) z y).card :=
        card_lightPaths_le_sum_of_hits A n x y S (fun q hq =>
          hhit q (mem_lightPaths.mp hq).1 (mem_lightPaths.mp hq).2.1)
      _ ≤ ∑ k : Fin (n+1), ∑ _z ∈ S, U k := by
        apply sum_le_sum; intro k _
        apply sum_le_sum; intro z _
        have hk := k.isLt
        exact Nat.mul_le_mul (ih _ (by omega) x z) (ih _ (by omega) z y)
      _ = S.card * ∑ k : Fin (n+1), U k := by simp [mul_sum]
      _ ≤ A (n+2) * ∑ k : Fin (n+1), U k := Nat.mul_le_mul_right _ hS
      _ ≤ M A (n+2) := by rw [M]; exact le_max_right ..

/-- The same endpoint bound as a subtype cardinality, needing only `Finite V`. -/
theorem natCard_lightPaths_le [Finite V] (A : ℕ → ℕ) (j : ℕ) (x y : V) :
    Nat.card {p : Path G j // p.start = x ∧ p.finish = y ∧ Light G A p} ≤ M A j := by
  classical
  let := Fintype.ofFinite V
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, lightPaths] using
    (card_lightPaths_le (G := G) A j x y)

/-- Some oriented window of `p` belongs to the specified family `B`. -/
def Path.HasSubpathIn {i j : ℕ} (p : Path G j) (B : Finset (Path G i)) : Prop :=
  ∃ (a : ℕ) (h : a+i ≤ j), p.subpath a i h ∈ B

/-- A rich subpath of length at least two, excluding the full path. This uses
    the same endpoint/length convention as `Light`. -/
def HasRichProperSubpath (G : SimpleGraph V) (A : ℕ → ℕ) {j : ℕ} (p : Path G j) : Prop :=
  ∃ a b : Fin (j+1), 2 ≤ b.val-a.val ∧ b.val-a.val < j ∧
    Rich G (b.val-a.val) (A (b.val-a.val)) (p.val a) (p.val b)

theorem hasRichProperSubpath_iff_window {A : ℕ → ℕ} {j : ℕ} {p : Path G j} :
    HasRichProperSubpath G A p ↔ ∃ i ∈ Ico 2 j, ∃ (a : ℕ) (h : a+i ≤ j),
      Rich G i (A i) (p.subpath a i h).start (p.subpath a i h).finish := by
  constructor
  · rintro ⟨a, b, hab, hb, hr⟩
    have hd : a.val + (b.val-a.val) = b.val := by omega
    have hw : a.val + (b.val-a.val) ≤ j := by have := b.isLt; omega
    refine ⟨_, mem_Ico.mpr ⟨hab, hb⟩, a.val, hw, ?_⟩
    have he : (⟨a.val + (b.val-a.val), by omega⟩ : Fin (j+1)) = b := Fin.ext hd
    simpa only [Path.subpath_start, Path.subpath_finish, he] using hr
  · rintro ⟨i, hi, a, h, hr⟩
    obtain ⟨h₂, hj⟩ := mem_Ico.mp hi
    refine ⟨⟨a, by omega⟩, ⟨a+i, by omega⟩, by simpa using h₂, by simpa using hj, ?_⟩
    simpa only [Nat.add_sub_cancel_left, Path.subpath_start, Path.subpath_finish] using hr

/-- After cleaning out paths with a rich proper subpath, every strict window
    of each remaining path is light (even if the whole path is rich). -/
theorem light_subpath_of_no_rich_proper {j : ℕ} {p : Path G j} {A : ℕ → ℕ}
    (hc : ¬ HasRichProperSubpath G A p) (a i : ℕ) (h : a+i ≤ j) (hi : i < j) :
    Light G A (p.subpath a i h) := by
  intro u v h₂ hr
  apply hc
  refine ⟨Path.subindex a i h u, Path.subindex a i h v, ?_, ?_, ?_⟩
  · simpa only [Path.subindex_val, Nat.add_sub_add_left] using h₂
  · simp only [Path.subindex_val, Nat.add_sub_add_left]
    have := v.isLt; omega
  · simpa only [Path.subpath_apply, Path.subindex_val, Nat.add_sub_add_left] using hr

open scoped Classical in
/-- Rich paths of length `i` at threshold `K`, counted with their orientation. -/
noncomputable def richPaths [Fintype V] (G : SimpleGraph V) (i K : ℕ) : Finset (Path G i) :=
  univ.filter (fun q => Rich G i K q.start q.finish)

@[simp] theorem mem_richPaths [Fintype V] {i K : ℕ} {q : Path G i} :
    q ∈ richPaths G i K ↔ Rich G i K q.start q.finish := by simp [richPaths]

section WindowCount

variable [Fintype V] [DecidableRel G.Adj] {D : ℕ}

open scoped Classical in
/-- Sum the fixed-window extension estimate over a family of possible subpaths. -/
theorem card_subpath_mem_le (hD : G.maxDegree ≤ D) {j : ℕ} (a i : ℕ)
    (h : a+i ≤ j) (B : Finset (Path G i)) :
    (univ.filter (fun p : Path G j => p.subpath a i h ∈ B)).card ≤ B.card * D^(j-i) := by
  let F (q : Path G i) := univ.filter (fun p : Path G j => p.subpath a i h = q)
  apply (card_le_card (t := B.biUnion F) ?_).trans (card_biUnion_le_card_mul B F _
    (fun q _ => card_subpath_extensions_le hD a i h q))
  intro p hp
  exact mem_biUnion.mpr ⟨p.subpath a i h, (mem_filter.mp hp).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

open scoped Classical in
/-- Allow all `j-i+1` offsets for a family of windows of length `i`. -/
theorem card_paths_with_subpath_le (hD : G.maxDegree ≤ D) {i j : ℕ} (hij : i ≤ j)
    (B : Finset (Path G i)) :
    (univ.filter (fun p : Path G j => p.HasSubpathIn B)).card ≤ (j-i+1) * B.card * D^(j-i) := by
  let F (a : Fin (j-i+1)) := univ.filter
    (fun p : Path G j => p.subpath a.val i (by have := a.isLt; omega) ∈ B)
  calc
    _ ≤ ((univ : Finset (Fin (j-i+1))).biUnion F).card := by
      apply card_le_card
      intro p hp
      obtain ⟨a, h, hmem⟩ := (mem_filter.mp hp).2
      exact mem_biUnion.mpr ⟨⟨a, by omega⟩, mem_univ _, mem_filter.mpr ⟨mem_univ _, hmem⟩⟩
    _ ≤ (univ : Finset (Fin (j-i+1))).card * (B.card * D^(j-i)) :=
      card_biUnion_le_card_mul _ F _ (fun a _ => card_subpath_mem_le hD a.val i _ B)
    _ = _ := by simp [Nat.mul_assoc]

open scoped Classical in
/-- Union bound for any specified lengths and any forbidden families for those lengths. -/
theorem card_paths_subpath_union_le (hD : G.maxDegree ≤ D) {j : ℕ} (I : Finset ℕ)
    (hI : ∀ i ∈ I, i ≤ j) (B : (i : ℕ) → Finset (Path G i)) :
    (univ.filter (fun p : Path G j => ∃ i ∈ I, p.HasSubpathIn (B i))).card ≤
      ∑ i ∈ I, (j-i+1) * (B i).card * D^(j-i) := by
  let F (i : ℕ) := univ.filter (fun p : Path G j => p.HasSubpathIn (B i))
  refine (card_le_sum_of_cover _ I F ?_).trans (sum_le_sum (fun i hi =>
    card_paths_with_subpath_le hD (hI i hi) (B i)))
  intro p hp
  obtain ⟨i, hi, h⟩ := (mem_filter.mp hp).2
  exact ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩

open scoped Classical in
/-- Count all paths removed by cleaning for rich proper subpaths. There are
    exactly `j-i+1` candidate positions for the first vertex of an `i`-path. -/
theorem card_paths_with_rich_proper_subpath_le (hD : G.maxDegree ≤ D) (A : ℕ → ℕ) (j : ℕ) :
    (univ.filter (fun p : Path G j => HasRichProperSubpath G A p)).card ≤
      ∑ i ∈ Ico 2 j, (j-i+1) * (richPaths G i (A i)).card * D^(j-i) := by
  simpa only [hasRichProperSubpath_iff_window, Path.HasSubpathIn, mem_richPaths] using
    card_paths_subpath_union_le hD (Ico 2 j) (fun i hi => (mem_Ico.mp hi).2.le)
      (fun i => richPaths G i (A i))

open scoped Classical in
/-- The cleaning estimate for an arbitrary starting family, for example a family
    whose entire paths are rich. It counts losses even if windows overlap. -/
theorem card_family_le_clean_add (hD : G.maxDegree ≤ D) (A : ℕ → ℕ) {j : ℕ}
    (P : Finset (Path G j)) :
    P.card ≤ (P.filter (fun p => ¬ HasRichProperSubpath G A p)).card +
      ∑ i ∈ Ico 2 j, (j-i+1) * (richPaths G i (A i)).card * D^(j-i) := by
  have h := (card_le_card (filter_subset_filter (HasRichProperSubpath G A) (subset_univ P))).trans
    (card_paths_with_rich_proper_subpath_le hD A j)
  have hp := P.card_filter_add_card_filter_not (HasRichProperSubpath G A)
  omega

end WindowCount

end Erdos571.SP
