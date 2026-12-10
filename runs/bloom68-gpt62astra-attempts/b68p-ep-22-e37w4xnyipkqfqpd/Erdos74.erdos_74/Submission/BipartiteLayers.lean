import FormalConjecturesUtil

/-!
# A deletion budget that forces four-colorability

Marking a finite set of vertices means deleting all edges internal to it. Suppose that every
finite set `W` becomes bipartite after marking at most `2 * budget W.card` vertices. We show
that the whole graph is four-colorable, even though `budget` tends to infinity.

* `certificate` bounds the size of a witness to the failure of a marking budget at a single
  scale. This lets `fixed_scale` exchange the quantifiers: one set of marks works for *all*
  sufficiently small vertex sets at that scale.
* `good_grow` proves bipartiteness in a union of balls about finitely many centers. The color of
  each vertex is forced by the colors of the centers, and there are only finitely many center
  colorings to test.
* `four_on_finite` takes expanding unions of balls around the marks from successive scales.
  Their layers are bipartite, and consecutive layers can use disjoint palettes.
-/

namespace Erdos74Counterexample

open Filter

universe u
variable {V : Type u}

/-- Two-coloring a subset (values off the subset do not matter). -/
def Proper (R : V → V → Prop) (U : Set V) (c : V → Fin 2) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, R x y → c x ≠ c y

def Good (R : V → V → Prop) (U : Set V) : Prop := ∃ c, Proper R U c

theorem Proper.small {R : V → V → Prop} {U W : Set V} {c : V → Fin 2}
    (h : Proper R W c) (hs : U ⊆ W) : Proper R U c :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem Good.small {R : V → V → Prop} {U W : Set V} (h : Good R W) (hs : U ⊆ W) : Good R U :=
  h.imp fun _ hc => hc.small hs

/-- Remove just edges internal to the marked set, not the vertices of that set. -/
def Safe (R : V → V → Prop) (D : Finset V) (x y : V) : Prop :=
  R x y ∧ ¬(x ∈ D ∧ y ∈ D)

/- Bounded certificates for the failure of a marking budget -/

def sizeCert (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L * sizeCert L k

/-- If no `k` extra marks eliminate all small obstructions, a bounded set of vertices
 is already an obstruction against all choices of `k` extra marks. -/
theorem certificate (R : V → V → Prop) [DecidableEq V] (L k : ℕ) (A : Finset V)
    (h : ¬ ∃ D : Finset V, D.card ≤ k ∧ ∀ Q : Finset V, Q.card ≤ L → Good (Safe R (A ∪ D)) Q) :
    ∃ U : Finset V, U.card ≤ sizeCert L k ∧
      ∀ D : Finset V, D.card ≤ k → ¬ Good (Safe R (A ∪ D)) U := by
  classical
  have hbad : ∃ Q : Finset V, Q.card ≤ L ∧ ¬ Good (Safe R A) Q := by
    by_contra! hn
    exact h ⟨∅, by simp, by simpa using hn⟩
  induction k generalizing A with
  | zero =>
    obtain ⟨Q, hq, hQ⟩ := hbad
    refine ⟨Q, hq, ?_⟩
    intro D hD
    have : D = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [this] using hQ
  | succ k ih =>
    obtain ⟨Q, hq, hQ⟩ := hbad
    have hx : ∀ x : Q, ∃ U : Finset V, U.card ≤ sizeCert L k ∧
      ∀ D : Finset V, D.card ≤ k → ¬ Good (Safe R ((insert x.val A) ∪ D)) U := by
      intro x
      apply ih
      · rintro ⟨D, hD, hs⟩
        refine h ⟨insert x.val D, (Finset.card_insert_le _ _).trans (by omega), ?_⟩
        simpa [Finset.insert_union, Finset.union_insert] using hs
      · by_contra! hn
        refine h ⟨{x.val}, by simp, ?_⟩
        simpa using hn
    choose U hU badU using hx
    let T : Finset V := Finset.univ.biUnion U
    refine ⟨Q ∪ T, ?_, ?_⟩
    · have ht := Finset.card_biUnion_le_card_mul (Finset.univ : Finset Q) U _ (fun x _ => hU x)
      simp only [Finset.card_univ, Fintype.card_coe] at ht
      exact (Finset.card_union_le _ _).trans <| Nat.add_le_add hq (ht.trans (Nat.mul_le_mul_right _ hq))
    · intro D hD hc
      have hm : ∃ x : Q, x.val ∈ D := by
        by_contra! hn
        obtain ⟨c, hc⟩ := hc
        apply hQ
        refine ⟨c, fun x hx y hy hxy => hc x (Finset.mem_union_left _ hx)
          y (Finset.mem_union_left _ hy) ⟨hxy.1, ?_⟩⟩
        intro hab
        exact hxy.2 ⟨(Finset.mem_union.mp hab.1).resolve_right (hn ⟨x, hx⟩),
          (Finset.mem_union.mp hab.2).resolve_right (hn ⟨y, hy⟩)⟩
      obtain ⟨x, hx⟩ := hm
      have hc' : Good (Safe R (A ∪ D)) (U x) := hc.small fun v hv =>
        Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hv⟩
      have he : insert x.val A ∪ D.erase x.val = A ∪ D := by
        rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hx]
      exact badU x (D.erase x.val) (by have := Finset.card_erase_lt_of_mem hx; omega) (he ▸ hc')

/- Two-coloring unions of balls from color assignments on their centers -/

def Grow (R : V → V → Prop) (B : Set V) : ℕ → Set V
  | 0 => B
  | n + 1 => {y | y ∈ Grow R B n ∨ ∃ x ∈ Grow R B n, R x y}

theorem grow_base {R : V → V → Prop} {B : Set V} (i : ℕ) : B ⊆ Grow R B i := by
  induction i with
  | zero => rfl
  | succ i h => exact fun x hx => Or.inl (h hx)

theorem grow_mono {R : V → V → Prop} {B B' : Set V} (h : B ⊆ B') (i : ℕ) : Grow R B i ⊆ Grow R B' i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rintro y (hy|⟨x, hx, hxy⟩)
    · exact Or.inl (ih hy)
    · exact Or.inr ⟨x, ih hx, hxy⟩

/-- A vertex has a color forced by the center colors, certified on at most `n` vertices. -/
def Forced (R : V → V → Prop) (B : Finset V) (n : ℕ) (x : V) : Prop :=
  ∃ W : Finset V, W.card ≤ n ∧ x ∈ W ∧ ∃ f : (B → Fin 2) → Fin 2,
    ∀ c : V → Fin 2, Proper R W c → c x = f (fun z => c z.val)

theorem forced_center {R : V → V → Prop} {B : Finset V} {x : V} (hx : x ∈ B) {n : ℕ} (hn : 1 ≤ n) :
    Forced R B n x := ⟨{x}, by simpa using hn, by simp, fun a => a ⟨x, hx⟩, by simp⟩

theorem forced_grow (R : V → V → Prop) (A B : Finset V) (hAB : A ⊆ B) (i : ℕ) {y : V}
    (hy : y ∈ Grow R B i) : Forced (Safe R A) B (i + 1) y := by
  classical
  induction i generalizing y with
  | zero => exact forced_center hy (by omega)
  | succ i ih =>
    rcases hy with hy | ⟨x, hx, hxy⟩
    · obtain ⟨W, hW, hm, f, hf⟩ := ih hy
      exact ⟨W, by omega, hm, f, hf⟩
    · by_cases hmem : y ∈ B
      · exact forced_center hmem (by omega)
      · have hsafe : Safe R A x y := ⟨hxy, fun h => hmem (hAB h.2)⟩
        obtain ⟨W, hW, hm, f, hf⟩ := ih hx
        refine ⟨insert y W, (Finset.card_insert_le _ _).trans (by omega), by simp,
                fun a => 1 - f a, ?_⟩
        intro c hc
        have h₁ := hf c (hc.small (by exact_mod_cast Finset.subset_insert y W))
        have h₂ := hc x (Finset.mem_insert_of_mem hm) y (Finset.mem_insert_self ..) hsafe
        change c y = 1 - f (fun z => c z.val)
        rw [← h₁]
        revert h₂
        generalize c x = a
        generalize c y = b
        fin_cases a <;> fin_cases b <;> decide

/-- The union of the balls is bipartite if the residual relation is locally bipartite
 on enough vertices to test all colorings of the centers. -/
theorem good_grow (R : V → V → Prop) (A B : Finset V) (hAB : A ⊆ B) (i L : ℕ)
    (hl : 2 ^ B.card * ((i + 1) + (i + 1)) ≤ L)
    (hg : ∀ W : Finset V, W.card ≤ L → Good (Safe R A) W) :
    Good (Safe R A) (Grow R B i) := by
  classical
  let X := Grow R (↑B) i
  let S := Safe R A
  have forced : ∀ x : X, Forced S B (i + 1) x.val := fun x => forced_grow R A B hAB i x.property
  choose W hW hm f hf using forced
  let pred (a : B → Fin 2) (x : V) : Fin 2 := if h : x ∈ X then f ⟨x, h⟩ a else 0
  by_contra hn
  have hbad : ∀ a : B → Fin 2, ∃ x y : X, S x.val y.val ∧ f x a = f y a := by
    intro a
    by_contra! h
    apply hn
    refine ⟨pred a, ?_⟩
    intro x hx y hy hxy
    simpa [pred, show x ∈ X from hx, show y ∈ X from hy] using h ⟨x, hx⟩ ⟨y, hy⟩ hxy
  -- For each assignment on the centers, collect certificates for one failing edge.
  choose x y hadj heq using hbad
  let Z (a : B → Fin 2) := W (x a) ∪ W (y a)
  let T := Finset.univ.biUnion Z
  have ht := Finset.card_biUnion_le_card_mul Finset.univ Z ((i + 1) + (i + 1)) (fun a _ =>
    (Finset.card_union_le ..).trans (Nat.add_le_add (hW (x a)) (hW (y a))))
  have hT : T.card ≤ L := by
    apply le_trans _ hl
    simpa [T] using ht
  -- A two-coloring of their union rules out the failing edge for its own assignment.
  obtain ⟨c, hc⟩ := hg T hT
  let a : B → Fin 2 := fun z => c z.val
  have hZ : Z a ⊆ T := fun _ hv => Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hv⟩
  have hx : W (x a) ⊆ T := (Finset.subset_union_left (s₂ := W (y a))).trans hZ
  have hy : W (y a) ⊆ T := (Finset.subset_union_right (s₁ := W (x a))).trans hZ
  have h1 := hf (x a) c (hc.small (by exact_mod_cast hx))
  have h2 := hf (y a) c (hc.small (by exact_mod_cast hy))
  exact hc _ (hx (hm _)) _ (hy (hm _)) (hadj a) (h1.trans ((heq a).trans h2.symm))

/- A diverging budget chosen by inverting the certificate bounds -/

/-- A uniform bound on the number of centers used through layer `i`. -/
def centerBound (i : ℕ) := (i + 1) * (2 * i) + i

/-- Allow two chains of at most `i + 2` vertices per assignment of center colors. -/
def scale (i : ℕ) := 2 ^ centerBound (i + 1) * (((i + 1) + 1) + ((i + 1) + 1))

/-- Adding `i` ensures these thresholds are cofinal in the naturals. -/
def threshold (i : ℕ) := i + sizeCert (scale i) (2 * i)

private theorem eventually_enough (n : ℕ) : ∃ i, n ≤ threshold i := ⟨n, Nat.le_add_right ..⟩

/-- The deletion budget at order `n` is the first scale whose threshold reaches `n`. -/
noncomputable def budget (n : ℕ) := Nat.find (eventually_enough n)

theorem budget_small (i n : ℕ) (h : n ≤ sizeCert (scale i) (2 * i)) : budget n ≤ i :=
  Nat.find_min' _ (h.trans (Nat.le_add_left ..))

theorem budget_diverges : Tendsto budget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨(Finset.range b).sup threshold + 1, ?_⟩
  intro n hn
  by_contra! h
  have hle : threshold (budget n) ≤ (Finset.range b).sup threshold := Finset.le_sup (Finset.mem_range.mpr h)
  have hs : n ≤ threshold (budget n) := Nat.find_spec (eventually_enough n)
  omega

theorem fixed_scale (R : V → V → Prop)
    (hg : ∀ W : Finset V, ∃ D : Finset V, D.card ≤ 2 * budget W.card ∧ Good (Safe R D) W)
    (i : ℕ) : ∃ A : Finset V, A.card ≤ 2 * i ∧ ∀ Q : Finset V, Q.card ≤ scale i → Good (Safe R A) Q := by
  classical
  by_contra hn
  obtain ⟨U, hU, hDU⟩ := certificate R (scale i) (2 * i) ∅ (by simpa using hn)
  obtain ⟨D, hD, hd⟩ := hg U
  exact hDU D (hD.trans (Nat.mul_le_mul_left _ (budget_small _ _ hU))) (by simpa using hd)

/- Coloring finite vertex sets by layers, then applying compactness -/

theorem four_on_finite (R : V → V → Prop) (hsym : ∀ {x y}, R x y → R y x)
    (a : ℕ → Finset V) (hsize : ∀ i, (a i).card ≤ 2 * i)
    (hlocal : ∀ i (W : Finset V), W.card ≤ scale i → Good (Safe R (a i)) W)
    (T : Finset V) : ∃ col : T → (Fin 2 × Fin 2), ∀ x y : T, R x.val y.val → col x ≠ col y := by
  classical
  -- Insert the entire target T once the stage is large enough to charge |T| marks.
  let extra (i : ℕ) : Finset V := if T.card ≤ i then T else ∅
  have hex (i : ℕ) : (extra i).card ≤ i := by dsimp [extra]; split <;> simp_all
  have hexmono {i j : ℕ} (h : i ≤ j) : extra i ⊆ extra j := by
    dsimp [extra]; split_ifs with h1 h2 h3 <;> simp_all
    omega
  let B (i : ℕ) := ((Finset.range (i + 1)).biUnion a) ∪ extra i
  have hB (i : ℕ) : (B i).card ≤ centerBound i := by
    have h := Finset.card_biUnion_le_card_mul (Finset.range (i + 1)) a (2 * i) (fun j hj =>
      (hsize j).trans (Nat.mul_le_mul_left _ (Finset.mem_range_succ_iff.mp hj)))
    rw [Finset.card_range] at h
    exact (Finset.card_union_le ..).trans (Nat.add_le_add h (hex i))
  have hBm {i j : ℕ} (h : i ≤ j) : B i ⊆ B j := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range_succ_iff.mpr
        ((Finset.mem_range_succ_iff.mp hk).trans h), hx⟩)
    · exact Finset.mem_union_right _ (hexmono h hx)
  have ha (i : ℕ) : a i ⊆ B i := fun x hx => Finset.mem_union_left _ <|
    Finset.mem_biUnion.mpr ⟨i, Finset.self_mem_range_succ i, hx⟩
  let X (i : ℕ) := Grow R (↑(B i)) i
  have hcol (i : ℕ) : Good (Safe R (a i)) (X (i + 1)) := by
    apply good_grow R (a i) (B (i + 1)) ((ha i).trans (hBm (Nat.le_succ i))) (i + 1) (scale i)
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hB (i + 1)))
    · exact hlocal i
  choose c hc using hcol
  have hnext {i : ℕ} {x y : V} (hx : x ∈ X i) (hr : R x y) : y ∈ X (i + 1) :=
    Or.inr ⟨x, grow_mono (by exact_mod_cast hBm (Nat.le_succ i)) i hx, hr⟩
  have hentry (x : T) : ∃ i, x.val ∈ X (i + 1) := by
    refine ⟨T.card, grow_base _ (Finset.mem_union_right _ ?_)⟩
    simp [extra]
  let level (x : T) := Nat.find (hentry x)
  have hin (x : T) : x.val ∈ X (level x + 1) := Nat.find_spec (hentry x)
  have hprev (x : T) : x.val ∉ X (level x) := by
    intro hx
    cases he : level x with
    | zero =>
      have hempty : B 0 = ∅ := Finset.card_eq_zero.mp (by have h := hB 0; simpa [centerBound] using h)
      rw [he] at hx
      change x.val ∈ B 0 at hx
      simp [hempty] at hx
    | succ j =>
      exact Nat.find_min (hentry x) (m := j) (show j < level x by omega) (he ▸ hx)
  have hclose (x y : T) (hxy : R x.val y.val) : level y ≤ level x + 1 :=
    Nat.find_min' (hentry y) (hnext (hin x) hxy)
  let parity (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨fun x => (parity (level x), c (level x) x.val), ?_⟩
  intro x y hxy heq
  have hp := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) heq
  change level x % 2 = level y % 2 at hp
  have h1 := hclose x y hxy
  have h2 := hclose y x (hsym hxy)
  have hlev : level y = level x := by omega
  have hsafe : Safe R (a (level x)) x.val y.val := by
    refine ⟨hxy, fun h => hprev x ?_⟩
    exact grow_base _ (ha _ h.1)
  have hh := hc (level x) x.val (hin x) y.val (hlev ▸ hin y) hsafe
  have hsame := congrArg Prod.snd heq
  simp only [hlev] at hsame
  exact hh hsame

open SimpleGraph

/-- If every finite vertex set admits the prescribed marking budget, the whole graph can be
colored with four colors. -/
theorem four_colorable_of_approx (G : SimpleGraph V)
    (hg : ∀ W : Finset V, ∃ D : Finset V,
      D.card ≤ 2 * budget W.card ∧ Good (Safe G.Adj D) W) : G.Colorable 4 := by
  classical
  choose a hsize hlocal using fixed_scale G.Adj hg
  have hh : Nonempty (G.Coloring (Fin 2 × Fin 2)) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro A hA
    apply Classical.choice
    let T := hA.toFinset
    obtain ⟨c, hc⟩ := four_on_finite G.Adj (fun hxy => hxy.symm) a hsize hlocal T
    let incl (x : A.verts) : T := ⟨x.val, hA.mem_toFinset.mpr x.property⟩
    exact ⟨Coloring.mk (fun x => c (incl x)) (fun {x y} hxy => hc (incl x) (incl y) (A.adj_sub hxy))⟩
  simpa using hh.some.colorable

end Erdos74Counterexample
