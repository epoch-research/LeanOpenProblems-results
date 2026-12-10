import FormalConjecturesUtil

/-!
# Coarse regularization from two square-count estimates

The graph and all its spanning subgraphs use the same labels and the same
codegree cutoff. Counts are ordered: `mass = 2 * #edges`, `heavySum` is
codegree mass on high distinct pairs, and each low/low square contributes
eight to `lowSquares`. A list is tested at each directed flag (incidence).

`exists_regularized_free` is the edge-asymptotic theorem. `all_host_errors` gives
the underlying mass-loss and dirty-wedge little-o estimates even without a density
hypothesis. For finite use, `exists_trim` accepts independent numerical budgets
for both counts and arbitrary list/degree thresholds.

The main shortcut is to screen out long lists *before* high degrees. A clean
wedge then bounds its endpoint codegree by `K+1`, so the two counts control the
sum of squared degrees. This pays for isolating high-degree vertices directly;
no sampling, smaller-host induction, or monotonicity of low/low squares is used.
-/

noncomputable section
namespace FlagTrim
open SimpleGraph Finset Filter
open scoped Topology

-- Counts use canonical classical decisions, rather than exposing a separate decision
-- procedure for the adjacency of every intermediate spanning graph.
attribute [local instance low] Classical.propDecidable

variable {V : Type*} [Fintype V]

def nb (G : SimpleGraph V) (x : V) : Finset V := G.neighborFinset x
def co (G : SimpleGraph V) (x z : V) : Finset V := nb G x ∩ nb G z
def cd (G : SimpleGraph V) (x z : V) : ℕ := (co G x z).card
def mass (G : SimpleGraph V) : ℕ := ∑ x, (nb G x).card

def hi (G : SimpleGraph V) (L : ℕ) (x z : V) : Prop := x ≠ z ∧ L ≤ cd G x z
def mates (G : SimpleGraph V) (L : ℕ) (x v : V) : Finset V := (nb G v).filter (hi G L x)
def h (G : SimpleGraph V) (L : ℕ) (x v : V) : ℕ := (mates G L x v).card

def heavySum (G : SimpleGraph V) (L : ℕ) : ℕ :=
  ∑ x, ∑ z, if x ≠ z ∧ L ≤ cd G x z then cd G x z else 0

def lowSquares (G : SimpleGraph V) (L : ℕ) : ℕ :=
  ∑ x, ∑ z, if x ≠ z ∧ cd G x z < L then
    ∑ v ∈ co G x z, ((co G x z).filter fun w => w ≠ v ∧ cd G v w < L).card else 0

@[simp] theorem mem_nb (G : SimpleGraph V) (x v : V) : v ∈ nb G x ↔ G.Adj x v := by
  simp [nb]
@[simp] theorem mem_co (G : SimpleGraph V) (v w x : V) :
    x ∈ co G v w ↔ G.Adj v x ∧ G.Adj w x := by simp [co]
@[simp] theorem mem_mates (G : SimpleGraph V) (L : ℕ) (x v z : V) :
    z ∈ mates G L x v ↔ G.Adj v z ∧ z ≠ x ∧ L ≤ cd G x z := by simp [mates, hi, ne_comm (a := x)]

theorem nb_eq_neighborFinset (G : SimpleGraph V) (v : V) : nb G v = G.neighborFinset v := rfl

private theorem nb_eq_filter (G : SimpleGraph V) (x : V) : nb G x = univ.filter (G.Adj x) := by
  ext; simp
@[simp] theorem card_nb (G : SimpleGraph V) (v : V) : (nb G v).card = G.degree v := by
  simp [nb_eq_neighborFinset]

theorem mass_eq_twice_edges (G : SimpleGraph V) : mass G = 2 * G.edgeFinset.card := by
  simp only [mass, card_nb, G.sum_degrees_eq_twice_card_edges]

theorem nb_mono {A G : SimpleGraph V} (hle : A ≤ G) (x : V) : nb A x ⊆ nb G x :=
  fun _ hy => (mem_nb ..).2 (hle ((mem_nb ..).1 hy))
theorem mass_mono {A G : SimpleGraph V} (hle : A ≤ G) : mass A ≤ mass G :=
  sum_le_sum fun v _ => card_le_card (nb_mono hle v)
theorem cd_mono {A G : SimpleGraph V} (hle : A ≤ G) (x z : V) : cd A x z ≤ cd G x z :=
  card_le_card (inter_subset_inter (nb_mono hle x) (nb_mono hle z))
theorem h_mono {A G : SimpleGraph V} (hle : A ≤ G) (L : ℕ) (x v : V) : h A L x v ≤ h G L x v := by
  apply card_le_card
  intro z hz
  obtain ⟨ha, hn, hc⟩ := (mem_mates ..).1 hz
  exact (mem_mates ..).2 ⟨hle ha, hn, hc.trans (cd_mono hle x z)⟩

private theorem sum_nb_flip {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (f : V → V → M) :
    ∑ x, ∑ y ∈ nb G x, f y x = ∑ x, ∑ y ∈ nb G x, f x y := by
  simp only [nb_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro x _; rw [G.adj_comm x y]

/-- Same count written with the named high-pair predicate. This bridge also handles
potentially different `Decidable` arguments to the two indicator expressions. -/
theorem heavySum_eq_hi (G : SimpleGraph V) (L : ℕ) : heavySum G L =
    ∑ x, ∑ z, if hi G L x z then cd G x z else 0 := by
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _
  by_cases hp : hi G L x z
  · rw [if_pos hp, if_pos (show x ≠ z ∧ L ≤ cd G x z from hp)]
  · rw [if_neg hp, if_neg (show ¬ (x ≠ z ∧ L ≤ cd G x z) from hp)]

/-- Double-count high pairs through their supporting flags. -/
theorem heavySum_eq_sum_h (G : SimpleGraph V) (L : ℕ) :
    heavySum G L = ∑ x, ∑ v ∈ nb G x, h G L x v := by
  apply sum_congr rfl; intro x _
  let Z := univ.filter fun z => x ≠ z ∧ L ≤ cd G x z
  have above (z : V) : (nb G x).bipartiteAbove G.Adj z = co G x z := by ext; simp
  have below (v : V) : Z.bipartiteBelow G.Adj v = mates G L x v := by
    ext z; simp [Z, G.adj_comm z v, ne_comm (a := x), and_comm]
  rw [← sum_filter]
  calc
    ∑ z ∈ Z, cd G x z = ∑ z ∈ Z, ((nb G x).bipartiteAbove G.Adj z).card :=
      sum_congr rfl fun z _ => congrArg card (above z).symm
    _ = ∑ v ∈ nb G x, (Z.bipartiteBelow G.Adj v).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = _ := sum_congr rfl fun v _ => congrArg card (below v)

/-- Both ends of an ordered wedge can be equal; their diagonal mass is `mass G`. -/
theorem sum_degree_sq_eq_sum_cd (G : SimpleGraph V) :
    ∑ x, (G.degree x)^2 = ∑ v, ∑ w, cd G v w := by
  have row (v : V) : ∑ w, cd G v w = ∑ x ∈ nb G v, (nb G x).card := by
    have above (w : V) : (nb G v).bipartiteAbove G.Adj w = co G v w := by ext; simp
    have below (x : V) : univ.bipartiteBelow G.Adj x = nb G x := by
      ext w; simp [G.adj_comm w x]
    simpa only [above, below, cd] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := univ) (t := nb G v))
  simp_rw [row, card_nb]
  rw [sum_nb_flip G (fun x _ => G.degree x)]
  simp [sq]

/-- The dirt test for the ordered wedge `v-x-w`, with its incidences and `v ≠ w`
handled by `dirtyAt`. -/
def Dirty (G : SimpleGraph V) (L : ℕ) (v w x : V) : Prop :=
  L ≤ cd G v w ∨ ∃ z ∈ co G v w, z ≠ x ∧ cd G x z < L

def dirtyAt (G : SimpleGraph V) (L : ℕ) (v w : V) : ℕ :=
  if v ≠ w then ((co G v w).filter (Dirty G L v w)).card else 0

def dirtyWedges (G : SimpleGraph V) (L : ℕ) : ℕ := ∑ v, ∑ w, dirtyAt G L v w

/-- Every dirty wedge either has a heavy endpoint pair or extends to an ordered low/low square.
The latter squares are counted in the *current* graph, not inherited from the original graph. -/
theorem dirtyWedges_le (G : SimpleGraph V) (L : ℕ) :
    dirtyWedges G L ≤ heavySum G L + lowSquares G L := by
  unfold dirtyWedges heavySum lowSquares
  rw [← sum_add_distrib]
  apply sum_le_sum; intro v _; rw [← sum_add_distrib]
  apply sum_le_sum; intro w _
  by_cases hvw : v = w
  · simp [dirtyAt, hvw]
  by_cases high : L ≤ cd G v w
  · have ht := card_filter_le (co G v w) (Dirty G L v w)
    change _ ≤ cd G v w at ht
    simpa only [dirtyAt, if_pos hvw, if_pos (And.intro hvw high),
      if_neg (show ¬ (v ≠ w ∧ cd G v w < L) from fun hh => hh.2.not_ge high), add_zero] using ht
  · simp only [dirtyAt, hvw, ne_eq, not_false_eq_true, true_and, ↓reduceIte, high,
      lt_of_not_ge high, zero_add]
    rw [show ((co G v w).filter (Dirty G L v w)).card =
      ∑ x ∈ co G v w, if Dirty G L v w x then 1 else 0 by simp]
    apply sum_le_sum; intro x _
    split_ifs with bad
    · obtain high' | ⟨z, hz, hn, hc⟩ := bad
      · contradiction
      exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hn, hc⟩⟩
    · exact Nat.zero_le _

/-- The sum-of-filter-cardinalities formulation used by the tilted wedge estimate. -/
theorem dirtyWedges_eq_count (G : SimpleGraph V) (L : ℕ) : dirtyWedges G L = ∑ v, ∑ w,
    ((co G v w).filter fun x => v ≠ w ∧ (hi G L v w ∨ ∃ z ∈ co G v w, z ≠ x ∧ cd G x z < L)).card := by
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro w _
  by_cases e : v = w
  · simp [dirtyAt, e]
  · simp only [dirtyAt, if_pos e]
    congr 1; ext x; simp [Dirty, hi, e]

/-- Named version of the same wedge predicate, matching the inverse theorem. -/
def tiltDirty (G : SimpleGraph V) (L : ℕ) (v w x : V) : Prop :=
  v ≠ w ∧ (hi G L v w ∨ ∃ z ∈ co G v w, z ≠ x ∧ cd G x z < L)

theorem dirtyWedges_eq_tiltDirty (G : SimpleGraph V) (L : ℕ) : dirtyWedges G L =
    ∑ v, ∑ w, ((co G v w).filter (tiltDirty G L v w)).card := by
  rw [dirtyWedges_eq_count]
  apply sum_congr rfl; intro v _; apply sum_congr rfl; intro w _
  congr 1; ext x; simp [tiltDirty]

/-- At any endpoint pair admitting even one clean wedge, its codegree is at most `K+1`. -/
theorem cd_le_of_clean (G : SimpleGraph V) (L K : ℕ)
    (lists : ∀ x v, G.Adj x v → h G L x v ≤ K) {v w x : V}
    (hx : x ∈ co G v w) (clean : ¬ Dirty G L v w x) : cd G v w ≤ K + 1 := by
  have sub : co G v w ⊆ insert x (mates G L x v) := by
    intro z hz
    by_cases e : z = x
    · simp [e]
    · refine mem_insert_of_mem ((mem_mates ..).2 ⟨((mem_co ..).1 hz).1, e, ?_⟩)
      exact le_of_not_gt fun low => clean (Or.inr ⟨z, hz, e, low⟩)
  exact (card_le_card sub).trans <| (card_insert_le ..).trans <|
    Nat.add_le_add_right (lists x v ((mem_co ..).1 hx).1.symm) 1

/-- A finite second-moment bound: clean distinct-end wedges cost `K+1` per pair,
all others are charged to the actual dirt, with the diagonal counted separately. -/
theorem sum_degree_sq_le (G : SimpleGraph V) (L K : ℕ)
    (lists : ∀ x v, G.Adj x v → h G L x v ≤ K) :
    ∑ x, (G.degree x)^2 ≤ mass G + Fintype.card V ^ 2 * (K+1) + dirtyWedges G L := by
  rw [sum_degree_sq_eq_sum_cd]
  have pt (v w : V) : cd G v w ≤ (if w = v then (nb G v).card else 0) + (K+1) + dirtyAt G L v w := by
    by_cases e : w = v
    · subst w; simp [cd, co]; omega
    · simp only [if_neg e]
      by_cases ex : ∃ x ∈ co G v w, ¬ Dirty G L v w x
      · obtain ⟨x, hx, hc⟩ := ex
        exact (cd_le_of_clean G L K lists hx hc).trans (by omega)
      · have all : (co G v w).filter (Dirty G L v w) = co G v w :=
          filter_eq_self.mpr fun x hx => not_not.mp fun h => ex ⟨x, hx, h⟩
        simp [dirtyAt, Ne.symm e, all, cd]
  calc
    _ ≤ _ := sum_le_sum fun v _ => sum_le_sum fun w _ => pt v w
    _ = _ := by simp [sum_add_distrib, mass, dirtyWedges, sq, mul_assoc]

/- ## Symmetric deletion at a directed score -/

/-- Discard an edge if the score in **either** orientation exceeds the cutoff. -/
def screen (G : SimpleGraph V) (score : V → V → ℝ) (t : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ score x y ≤ t ∧ score y x ≤ t
  symm := ⟨fun _ _ hxy => ⟨hxy.1.symm, hxy.2.2, hxy.2.1⟩⟩
  loopless := ⟨fun _ hxx => hxx.1.ne rfl⟩

omit [Fintype V] in
theorem screen_le (G : SimpleGraph V) (score : V → V → ℝ) (t : ℝ) : screen G score t ≤ G :=
  fun _ _ hxy => hxy.1

private def flux (G : SimpleGraph V) (f : V → V → ℝ) : ℝ := ∑ x, ∑ y ∈ nb G x, f x y
private theorem flux_eq (G : SimpleGraph V) (f : V → V → ℝ) :
    flux G f = ∑ x, ∑ y, if G.Adj x y then f x y else 0 := by simp [flux, nb_eq_filter, sum_filter]
private theorem flux_const (G : SimpleGraph V) (t : ℝ) :
    flux G (fun _ _ => t) = (mass G : ℝ) * t := by simp [flux, mass, sum_mul]

/-- A directed Markov bound; the factor two pays for the opposite orientation of a deleted flag. -/
theorem screen_loss_mul_le (G : SimpleGraph V) (score : V → V → ℝ) (t : ℝ)
    (hn : ∀ x y, 0 ≤ score x y) :
    ((mass G : ℝ) - mass (screen G score t)) * t ≤ 2 * ∑ x, ∑ y ∈ nb G x, score x y := by
  let B := screen G score t
  have pt (x y : V) : (if G.Adj x y then t else 0) ≤ (if B.Adj x y then t else 0) +
      (if G.Adj x y then score x y else 0) + (if G.Adj x y then score y x else 0) := by
    dsimp only [B, screen]
    by_cases ha : G.Adj x y
    · by_cases hs : score x y ≤ t <;> by_cases hr : score y x ≤ t <;>
        simp [ha, hs, hr] <;> linarith [hn x y, hn y x]
    · simp [ha]
  have agg : flux G (fun _ _ => t) ≤ flux B (fun _ _ => t) + flux G score +
      flux G (fun x y => score y x) := by
    simp only [flux_eq, ← sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => pt x y
  rw [flux_const, flux_const] at agg
  change _ ≤ _ + (∑ x, ∑ y ∈ nb G x, score x y) + (∑ x, ∑ y ∈ nb G x, score y x) at agg
  rw [sum_nb_flip G score] at agg
  dsimp only [B] at agg; linarith

/-- First recompute the lists in the spanning subgraph obtained by flag screening. -/
def listTrim (G : SimpleGraph V) (L : ℕ) (K : ℝ) := screen G (fun x v => h G L x v) K

theorem listTrim_le (G : SimpleGraph V) (L : ℕ) (K : ℝ) : listTrim G L K ≤ G := screen_le ..

theorem listTrim_lists (G : SimpleGraph V) (L : ℕ) (K : ℝ) (x v : V)
    (ha : (listTrim G L K).Adj x v) : (h (listTrim G L K) L x v : ℝ) ≤ K :=
  (Nat.cast_le.mpr (h_mono (listTrim_le G L K) L x v)).trans ha.2.1

theorem listTrim_loss (G : SimpleGraph V) (L : ℕ) (K : ℝ) :
    ((mass G : ℝ) - mass (listTrim G L K)) * K ≤ 2 * heavySum G L := by
  simpa only [heavySum_eq_sum_h, Nat.cast_sum, listTrim] using
    screen_loss_mul_le G (fun x v => h G L x v) K (fun _ _ => Nat.cast_nonneg _)

/-- Isolate all vertices of excessive degree; keep every label. -/
def degreeTrim (G : SimpleGraph V) (D : ℝ) := screen G (fun x _ => G.degree x) D

theorem degreeTrim_le (G : SimpleGraph V) (D : ℝ) : degreeTrim G D ≤ G := screen_le ..

theorem degreeTrim_degree (G : SimpleGraph V) {D : ℝ} (hD : 0 ≤ D) (x : V) :
    ((degreeTrim G D).degree x : ℝ) ≤ D := by
  by_cases hx : (G.degree x : ℝ) ≤ D
  · exact (Nat.cast_le.mpr (degree_le_of_le (degreeTrim_le G D))).trans hx
  · have iso : (degreeTrim G D).degree x = 0 :=
      (degree_eq_zero _ _).mpr fun _ ha => hx ha.2.1
    simpa [iso] using hD

theorem degreeTrim_loss (G : SimpleGraph V) (D : ℝ) :
    ((mass G : ℝ) - mass (degreeTrim G D)) * D ≤ 2 * ∑ x, (G.degree x : ℝ)^2 := by
  simpa [degreeTrim, sq] using
    screen_loss_mul_le G (fun x _ => G.degree x) D (fun _ _ => Nat.cast_nonneg _)

/-- The two operations commute neither with counting low squares nor with changing the cutoff.
We first trim lists, then trim degrees, always at the same order and fixed `L`. -/
def trim (G : SimpleGraph V) (L : ℕ) (K D : ℝ) := degreeTrim (listTrim G L K) D

theorem trim_le (G : SimpleGraph V) (L : ℕ) (K D : ℝ) : trim G L K D ≤ G :=
  (degreeTrim_le ..).trans (listTrim_le ..)

theorem trim_maxDegree (G : SimpleGraph V) (L : ℕ) (K : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    (trim G L K D).maxDegree ≤ ⌊D⌋₊ :=
  (trim G L K D).maxDegree_le_of_forall_degree_le _ fun v => Nat.le_floor (degreeTrim_degree _ hD v)

theorem trim_lists (G : SimpleGraph V) (L : ℕ) (K D : ℝ) (x v : V) (ha : (trim G L K D).Adj x v) :
    h (trim G L K D) L x v ≤ ⌊K⌋₊ := by
  have hb := degreeTrim_le (listTrim G L K) D
  exact (h_mono hb L x v).trans (Nat.le_floor (listTrim_lists G L K x v (hb ha)))

/-- Finite all-host cost. In fact `A` is needed only for the original graph and the list-trimmed
intermediate graph, and `Q` only for the latter. No estimate on smaller orders is required. -/
theorem trim_loss (G : SimpleGraph V) (L : ℕ) {K D A Q : ℝ} (hK : 0 < K) (hD : 0 < D)
    (counts : ∀ B ≤ G, (heavySum B L : ℝ) ≤ A ∧ (lowSquares B L : ℝ) ≤ Q) :
    (mass G : ℝ) - mass (trim G L K D) ≤
      2*A/K + 2*((mass G : ℝ) + (Fintype.card V : ℝ)^2*(K+1) + A + Q)/D := by
  let B := listTrim G L K
  have sub : B ≤ G := listTrim_le ..
  have hl : (mass G : ℝ) - mass B ≤ 2*A/K := (le_div_iff₀ hK).mpr <|
    (listTrim_loss G L K).trans (mul_le_mul_of_nonneg_left (counts G le_rfl).1 (by norm_num))
  have dirty : (dirtyWedges B L : ℝ) ≤ A + Q := calc
    _ ≤ (heavySum B L : ℝ) + lowSquares B L := by exact_mod_cast dirtyWedges_le B L
    _ ≤ _ := add_le_add (counts B sub).1 (counts B sub).2
  have hs := sum_degree_sq_le B L ⌊K⌋₊ (fun x v ha => Nat.le_floor (listTrim_lists G L K x v ha))
  have hs' : ∑ x, (B.degree x : ℝ)^2 ≤
      (mass B : ℝ) + (Fintype.card V : ℝ)^2 * ((⌊K⌋₊ : ℝ)+1) + dirtyWedges B L := by
    exact_mod_cast hs
  have hm : (mass B : ℝ) ≤ mass G := Nat.cast_le.mpr (mass_mono sub)
  have hb : ∑ x, (B.degree x : ℝ)^2 ≤
      (mass G : ℝ) + (Fintype.card V : ℝ)^2 * (K+1) + A + Q := calc
    _ ≤ _ := hs'
    _ ≤ (mass G : ℝ) + (Fintype.card V : ℝ)^2 * (K+1) + (A+Q) := by
      gcongr
      exact Nat.floor_le hK.le
    _ = _ := by ring
  have hd : (mass B : ℝ) - mass (trim G L K D) ≤
      2*((mass G : ℝ) + (Fintype.card V : ℝ)^2 * (K+1) + A + Q)/D :=
    (le_div_iff₀ hD).mpr <| (degreeTrim_loss B D).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  linarith

/-- Generic finite spanning-subgraph interface with separate bounds for the two hereditary counts. -/
theorem exists_trim (G : SimpleGraph V) (L : ℕ) {K D A Q : ℝ} (hK : 0 < K) (hD : 0 < D)
    (counts : ∀ B ≤ G, (heavySum B L : ℝ) ≤ A ∧ (lowSquares B L : ℝ) ≤ Q) :
    ∃ R ≤ G, R.maxDegree ≤ ⌊D⌋₊ ∧ (∀ x v, R.Adj x v → h R L x v ≤ ⌊K⌋₊) ∧
      (dirtyWedges R L : ℝ) ≤ A+Q ∧ (mass G : ℝ) - mass R ≤
        2*A/K + 2*((mass G : ℝ) + (Fintype.card V : ℝ)^2*(K+1) + A + Q)/D := by
  let R := trim G L K D
  have sub : R ≤ G := trim_le ..
  refine ⟨R, sub, trim_maxDegree G L K hD.le, trim_lists G L K D, ?_, trim_loss G L hK hD counts⟩
  exact (show (dirtyWedges R L : ℝ) ≤ (heavySum R L : ℝ) + lowSquares R L by
    exact_mod_cast dirtyWedges_le R L).trans (add_le_add (counts R sub).1 (counts R sub).2)

/- Specialization to the exponents of the flag argument. -/

def cutoff (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1/16 : ℝ)⌉₊
def listCap (n : ℕ) : ℝ := (n : ℝ) ^ (3/1000 : ℝ)
def degreeCap (n : ℕ) : ℝ := (n : ℝ) ^ (1/2 + 5/1000 : ℝ)

/-- The two count inputs at this host's order; using directed mass just rescales `C`. -/
structure Counts (G : SimpleGraph V) (C : ℝ) : Prop where
  heavy : (heavySum G (cutoff (Fintype.card V)) : ℝ) ≤
    C * mass G * (Fintype.card V : ℝ) ^ (1/1000 : ℝ)
  squares : (lowSquares G (cutoff (Fintype.card V)) : ℝ) ≤
    C * mass G * (Fintype.card V : ℝ) ^ (1/4 : ℝ)

/-- The canonical coarse regularization of a host. Defined even on zero vertices. -/
def coarse (G : SimpleGraph V) : SimpleGraph V :=
  trim G (cutoff (Fintype.card V)) (listCap (Fintype.card V)) (degreeCap (Fintype.card V))

theorem coarse_le (G : SimpleGraph V) : coarse G ≤ G := trim_le ..

theorem coarse_free {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} (hf : H.Free G) :
    H.Free (coarse G) := fun h => hf (h.trans (.of_le (coarse_le G)))

theorem coarse_maxDegree (G : SimpleGraph V) : (coarse G).maxDegree ≤ ⌊degreeCap (Fintype.card V)⌋₊ :=
  trim_maxDegree _ _ _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem coarse_lists (G : SimpleGraph V) (x v : V) (ha : (coarse G).Adj x v) :
    h (coarse G) (cutoff (Fintype.card V)) x v ≤ ⌊listCap (Fintype.card V)⌋₊ :=
  trim_lists _ _ _ _ x v ha

/-- Uniform polynomial savings at orders `n ≥ 1`. The two loss bounds are `O(n^1.498)`
and `O(n^1.75)`, respectively. The second component concerns dirt **after** both deletions. -/
theorem coarse_bounds (G : SimpleGraph V) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hn : 1 ≤ Fintype.card V) (hm : (mass G : ℝ) ≤ M*(Fintype.card V : ℝ)^(3/2 : ℝ))
    (counts : ∀ B ≤ G, Counts B C) :
    (mass G : ℝ) - mass (coarse G) ≤
      (2*C*M + 2*(M+2+2*C*M)) * (Fintype.card V : ℝ) ^ (1498/1000 : ℝ) ∧
    (dirtyWedges (coarse G) (cutoff (Fintype.card V)) : ℝ) ≤
      2*C*M * (Fintype.card V : ℝ) ^ (7/4 : ℝ) := by
  let n : ℝ := Fintype.card V
  let L := cutoff (Fintype.card V)
  have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hp : 0 < n := zero_lt_one.trans_le hn1
  have pmono {a b : ℝ} (hab : a ≤ b) : n^a ≤ n^b := Real.rpow_le_rpow_of_exponent_le hn1 hab
  have product (a b : ℝ) : n^a * n^b = n^(a+b) := (Real.rpow_add hp ..).symm
  have prod_num (a b c : ℝ) (he : a+b=c) : n^a * n^b = n^c := he ▸ product a b
  let A := C*M*n^(1501/1000 : ℝ)
  let Q := C*M*n^(7/4 : ℝ)
  have bounds (B : SimpleGraph V) (sub : B ≤ G) : (heavySum B L : ℝ) ≤ A ∧ (lowSquares B L : ℝ) ≤ Q := by
    have hmB : (mass B : ℝ) ≤ M*n^(3/2 : ℝ) := (Nat.cast_le.mpr (mass_mono sub)).trans hm
    constructor
    · calc
        _ ≤ _ := (counts B sub).heavy
        _ ≤ C * (M*n^(3/2 : ℝ)) * n^(1/1000 : ℝ) := by gcongr
        _ = A := by
          dsimp only [A]; rw [mul_assoc C, mul_assoc C, mul_assoc M, prod_num _ _ _ (by norm_num :
            (3/2 : ℝ) + 1/1000 = 1501/1000)]
    · calc
        _ ≤ _ := (counts B sub).squares
        _ ≤ C * (M*n^(3/2 : ℝ)) * n^(1/4 : ℝ) := by gcongr
        _ = Q := by
          dsimp only [Q]; rw [mul_assoc C, mul_assoc C, mul_assoc M, prod_num _ _ _ (by norm_num :
            (3/2 : ℝ) + 1/4 = 7/4)]
  have hAQ : A ≤ Q := mul_le_mul_of_nonneg_left (pmono (by norm_num)) (mul_nonneg hC hM)
  have hAQ' : A+Q ≤ 2*C*M*n^(7/4 : ℝ) := by dsimp only [Q] at *; linarith
  constructor
  · let T := n^(2003/1000 : ℝ)
    have hd : 0 < n^(1/2+5/1000 : ℝ) := Real.rpow_pos_of_pos hp _
    have hk : 0 < n^(3/1000 : ℝ) := Real.rpow_pos_of_pos hp _
    have h1 : 1 ≤ n^(3/1000 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have e1 := prod_num (1498/1000) (3/1000) (1501/1000) (by norm_num)
    have e2 := prod_num (1498/1000) (1/2+5/1000) (2003/1000) (by norm_num)
    have e3 := prod_num 2 (3/1000) (2003/1000) (by norm_num)
    have aTerm : 2*A/n^(3/1000 : ℝ) = (2*C*M)*n^(1498/1000 : ℝ) := by
      apply (div_eq_iff hk.ne').mpr
      rw [mul_assoc (2*C*M), e1]; dsimp only [A]; ring
    have pairTerm : n^2*(n^(3/1000 : ℝ)+1) ≤ 2*T := calc
      _ ≤ n^2*(n^(3/1000 : ℝ)+n^(3/1000 : ℝ)) := by gcongr
      _ = 2*T := by rw [mul_add, ← Real.rpow_two, e3]; dsimp only [T]; ring
    have mTerm : (mass G : ℝ) ≤ M*T := hm.trans (mul_le_mul_of_nonneg_left (pmono (by norm_num)) hM)
    have qTerm : Q ≤ (C*M)*T := mul_le_mul_of_nonneg_left (pmono (by norm_num)) (mul_nonneg hC hM)
    have dTerm : 2*((mass G : ℝ) + n^2*(n^(3/1000 : ℝ)+1) + A + Q)/n^(1/2+5/1000 : ℝ) ≤
        2*(M+2+2*C*M)*n^(1498/1000 : ℝ) := by
      apply (div_le_iff₀ hd).mpr
      rw [mul_assoc (2*_), e2]; change _ ≤ 2*(M+2+2*C*M)*T
      linarith only [pairTerm, mTerm, qTerm, hAQ]
    have loss := trim_loss G L hk hd bounds
    change (mass G : ℝ) - mass (coarse G) ≤ _ at loss
    exact loss.trans (by rw [aTerm, add_mul]; linarith only [dTerm])
  · have hc := bounds (coarse G) (coarse_le G)
    exact (show (dirtyWedges (coarse G) L : ℝ) ≤ (heavySum (coarse G) L : ℝ) + lowSquares (coarse G) L by
      exact_mod_cast dirtyWedges_le (coarse G) L).trans <| (add_le_add hc.1 hc.2).trans hAQ'

/-- Jensen/Cauchy combined with the clean-wedge budget, entirely in natural numbers. -/
theorem mass_sq_le_from_lists (G : SimpleGraph V) (L K : ℕ) (lists : ∀ x v, G.Adj x v → h G L x v ≤ K) :
    (mass G)^2 ≤ Fintype.card V * (mass G + Fintype.card V ^ 2 * (K+1) + heavySum G L + lowSquares G L) := by
  have jensen : (mass G)^2 ≤ Fintype.card V * ∑ x, (G.degree x)^2 := by
    simpa [mass] using sum_mul_sq_le_sq_mul_sq (R := ℕ) univ (fun _ : V => 1) (G.degree ·)
  apply jensen.trans <| Nat.mul_le_mul_left _ ?_
  have h₂ := sum_degree_sq_le G L K lists
  have h₃ := dirtyWedges_le G L
  omega

/-- An unrestricted upper bound obtained from the counts alone, before assuming a density
or even a putative power law. Apply the wedge estimate after a first screening that retains
at least half the mass; solve the resulting quadratic rather than sampling smaller hosts. -/
theorem crude_mass_le (G : SimpleGraph V) {C : ℝ} (hC : 0 ≤ C) (hn : 1 ≤ Fintype.card V)
    (counts : ∀ B ≤ G, Counts B C) :
    (mass G : ℝ) ≤ 10*(C+1)*(Fintype.card V : ℝ)^(1501/1000 : ℝ) := by
  let n : ℝ := Fintype.card V
  let L := cutoff (Fintype.card V)
  let u := n^(1/1000 : ℝ)
  let v := n^(1/4 : ℝ)
  let s := n^(1501/1000 : ℝ)
  let F := C+1
  let t := F*s
  let K := 4*F*u
  let B := listTrim G L K
  let m : ℝ := mass G
  let b : ℝ := mass B
  have n1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have np : 0 < n := zero_lt_one.trans_le n1
  have pmono {a a' : ℝ} (ha : a ≤ a') : n^a ≤ n^a' := Real.rpow_le_rpow_of_exponent_le n1 ha
  have F1 : 1 ≤ F := by dsimp only [F]; linarith
  have u1 : 1 ≤ u := Real.one_le_rpow n1 (by norm_num)
  have Fp := zero_lt_one.trans_le F1
  have up := zero_lt_one.trans_le u1
  have sp : 0 < s := Real.rpow_pos_of_pos np _
  have Kp : 0 < K := by dsimp only [K]; positivity
  have bp : 0 ≤ b := Nat.cast_nonneg _
  have mp : 0 ≤ m := Nat.cast_nonneg _
  have sub : B ≤ G := listTrim_le ..
  have half : m ≤ 2*b := by
    have cost : (m-b)*K ≤ 2*(C*m*u) := (listTrim_loss G L K).trans
      (mul_le_mul_of_nonneg_left (counts G le_rfl).heavy (by norm_num))
    have hmul : ((m-b)*4)*(F*u) ≤ (2*m)*(F*u) := calc
      _ = (m-b)*K := by dsimp only [K]; ring
      _ ≤ 2*(C*m*u) := cost
      _ ≤ 2*(F*m*u) := by gcongr; dsimp only [F]; linarith
      _ = _ := by ring
    linarith only [le_of_mul_le_mul_right hmul (mul_pos Fp up)]
  have sq := mass_sq_le_from_lists B L ⌊K⌋₊ (fun x z ha => Nat.le_floor (listTrim_lists G L K x z ha))
  have sq' : b^2 ≤ n*(b+n^2*((⌊K⌋₊:ℝ)+1) + heavySum B L + lowSquares B L) := by
    dsimp only [b, n]; exact_mod_cast sq
  have heavy : (heavySum B L : ℝ) ≤ C*b*v := (counts B sub).heavy.trans
    (mul_le_mul_of_nonneg_left (pmono (by norm_num)) (mul_nonneg hC bp))
  have low : (lowSquares B L : ℝ) ≤ C*b*v := (counts B sub).squares
  have hb : b^2 ≤ n*(b+n^2*(K+1) + 2*C*b*v) := sq'.trans (by
    apply mul_le_mul_of_nonneg_left _ np.le
    have hpair : n^2*((⌊K⌋₊:ℝ)+1) ≤ n^2*(K+1) := by gcongr; exact Nat.floor_le Kp.le
    linarith only [heavy, low, hpair])
  have ns : n ≤ s := by simpa only [Real.rpow_one] using pmono (show (1:ℝ) ≤ 1501/1000 by norm_num)
  have nvs : n*v ≤ s := calc
    _ = n^(1+1/4 : ℝ) := by rw [Real.rpow_add np, Real.rpow_one]
    _ ≤ _ := pmono (by norm_num)
  have linTerm : n*(1+2*C*v) ≤ 3*t := calc
    _ = n + 2*C*(n*v) := by ring
    _ ≤ s + 2*C*s := add_le_add ns (mul_le_mul_of_nonneg_left nvs (by positivity))
    _ ≤ _ := by dsimp only [t, F]; nlinarith [mul_nonneg hC sp.le]
  have nu : n^3*u ≤ s^2 := calc
    _ = n^((3:ℝ)+1/1000) := by rw [Real.rpow_add np]; norm_num [u]
    _ ≤ n^((1501/1000 : ℝ)+1501/1000) := pmono (by norm_num)
    _ = _ := by rw [Real.rpow_add np, pow_two]
  have ksmall : K+1 ≤ 5*F*u := by
    have hFu : 1 ≤ F*u := one_le_mul_of_one_le_of_one_le F1 u1
    dsimp only [K]; linarith only [hFu]
  have pairTerm : n^3*(K+1) ≤ 5*t^2 := calc
    _ ≤ n^3*(5*F*u) := by gcongr
    _ = 5*F*(n^3*u) := by ring
    _ ≤ 5*F*s^2 := by gcongr
    _ ≤ _ := by
      have hFF : F ≤ F^2 := by nlinarith [mul_nonneg Fp.le (sub_nonneg.mpr F1)]
      dsimp only [t]; rw [mul_pow, ← mul_assoc]; gcongr
  have bound : b^2 ≤ 3*t*b + 5*t^2 := calc
    _ ≤ _ := hb
    _ = (n*(1+2*C*v))*b + n^3*(K+1) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right linTerm bp) pairTerm
  have tp : 0 ≤ t := mul_nonneg Fp.le sp.le
  have b5 : b ≤ 5*t := by
    by_contra! hbad
    nlinarith only [mul_pos (sub_pos.mpr hbad) (show 0 < b + 2*t by linarith), bound, sq_nonneg t]
  change m ≤ 10*F*s
  dsimp only [t] at b5; linarith only [b5, half]

/-- Absolute error estimates without *any* size assumption on the original mass. -/
theorem all_host_bounds (G : SimpleGraph V) {C : ℝ} (hC : 0 ≤ C) (hn : 1 ≤ Fintype.card V)
    (counts : ∀ B ≤ G, Counts B C) :
    let M := 10*(C+1)
    (mass G : ℝ) - mass (coarse G) ≤
      (2*C*M + 2*(M+2+2*C*M)) * (Fintype.card V : ℝ) ^ (1499/1000 : ℝ) ∧
    (dirtyWedges (coarse G) (cutoff (Fintype.card V)) : ℝ) ≤
      2*C*M * (Fintype.card V : ℝ) ^ (1751/1000 : ℝ) := by
  let n : ℝ := Fintype.card V
  let u := n^(1/1000 : ℝ)
  let M := 10*(C+1)
  have n1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hp : 0 < n := zero_lt_one.trans_le n1
  have u1 : 1 ≤ u := Real.one_le_rpow n1 (by norm_num)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have prod (a b : ℝ) (he : 1/1000+a=b) : u*n^a = n^b := he ▸ (Real.rpow_add hp ..).symm
  have hm : (mass G : ℝ) ≤ (M*u)*n^(3/2 : ℝ) := by
    rw [mul_assoc, prod _ _ (by norm_num : (1/1000 : ℝ) + 3/2 = 1501/1000)]
    exact crude_mass_le G hC hn counts
  obtain ⟨hl, hd⟩ := coarse_bounds G hC (mul_nonneg hM (zero_le_one.trans u1)) hn hm counts
  constructor
  · apply hl.trans
    change _ ≤ (2*C*M+2*(M+2+2*C*M))*n^(1499/1000 : ℝ)
    rw [← prod _ _ (by norm_num : (1/1000 : ℝ) + 1498/1000 = 1499/1000), ← mul_assoc (2*C*M+2*(M+2+2*C*M)) u]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hp.le _)
    linarith only [u1]
  · apply hd.trans_eq
    change 2*C*(M*u)*n^(7/4 : ℝ) = 2*C*M*n^(1751/1000 : ℝ)
    rw [← prod _ _ (by norm_num : (1/1000 : ℝ) + 7/4 = 1751/1000)]; ring

/-- Convert hypotheses stated per (unoriented) edge into the `Counts` convention. -/
theorem Counts.of_edges (G : SimpleGraph V) {C : ℝ} (hC : 0 ≤ C)
    (h₁ : (heavySum G (cutoff (Fintype.card V)) : ℝ) ≤
      C * G.edgeFinset.card * (Fintype.card V : ℝ) ^ (1/1000 : ℝ))
    (h₂ : (lowSquares G (cutoff (Fintype.card V)) : ℝ) ≤
      C * G.edgeFinset.card * (Fintype.card V : ℝ) ^ (1/4 : ℝ)) : Counts G C := by
  have he : (G.edgeFinset.card : ℝ) ≤ mass G := by
    rw [mass_eq_twice_edges]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card]
  exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩

open Asymptotics

private theorem littleO_of_power_bound {ι : Type*} {l : Filter ι} {n f : ι → ℝ} {a b M : ℝ}
    (hn : Tendsto n l atTop) (hab : a < b) (hf : ∀ᶠ i in l, 0 ≤ f i ∧ f i ≤ M * n i ^ a) :
    f =o[l] (fun i => n i ^ b) := by
  have hp := hn.eventually_gt_atTop 0
  apply (isLittleO_iff_tendsto' (hp.mono fun i hi h0 => ((Real.rpow_pos_of_pos hi b).ne' h0).elim)).mpr
  have decay : Tendsto (fun i => M * n i ^ (-(b-a))) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp hn).const_mul M
  apply squeeze_zero' _ _ decay
  · filter_upwards [hp, hf] with i hi h
    exact div_nonneg h.1 (Real.rpow_pos_of_pos hi b).le
  · filter_upwards [hp, hf] with i hi h
    calc f i / n i ^ b ≤ (M * n i ^ a) / n i ^ b := div_le_div_of_nonneg_right h.2 (Real.rpow_pos_of_pos hi b).le
         _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hi, neg_sub]

section Families
variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, Fintype (W i)]

/-- Only an eventual *upper* bound for the original masses is needed to make both errors small. -/
theorem coarse_errors (G : ∀ i, SimpleGraph (W i)) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hm : ∀ᶠ i in l, (mass (G i) : ℝ) ≤ M*(Fintype.card (W i) : ℝ)^(3/2 : ℝ))
    (counts : ∀ᶠ i in l, ∀ B ≤ G i, Counts B C) :
    ((fun i => (mass (G i) : ℝ) - mass (coarse (G i))) =o[l]
      (fun i => (Fintype.card (W i) : ℝ)^(3/2 : ℝ))) ∧
    ((fun i => (dirtyWedges (coarse (G i)) (cutoff (Fintype.card (W i))) : ℝ)) =o[l]
      (fun i => (Fintype.card (W i) : ℝ)^2)) := by
  let n (i : ι) : ℝ := Fintype.card (W i)
  have hnr : Tendsto n l atTop := tendsto_natCast_atTop_atTop.comp hn
  have bounds := (hn.eventually_ge_atTop 1).and (hm.and counts)
  constructor
  · apply littleO_of_power_bound (n := n) (M := 2*C*M + 2*(M+2+2*C*M)) hnr (by norm_num : (1498/1000 : ℝ) < 3/2)
    filter_upwards [bounds] with i hi
    exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr (mass_mono (coarse_le _))),
      (coarse_bounds (G i) hC hM hi.1 hi.2.1 hi.2.2).1⟩
  · simp_rw [← Real.rpow_two]
    apply littleO_of_power_bound (n := n) (M := 2*C*M) hnr (by norm_num : (7/4 : ℝ) < 2)
    filter_upwards [bounds] with i hi
    exact ⟨Nat.cast_nonneg _, (coarse_bounds (G i) hC hM hi.1 hi.2.1 hi.2.2).2⟩

/-- Hereditary count bounds alone imply absolute `o(n^{3/2})` mass loss and `o(n²)` dirt on
*every* host sequence. In particular no extremality, pure law, thinning or smaller-host
sampling premise is hidden in the regularization. -/
theorem all_host_errors (G : ∀ i, SimpleGraph (W i)) {C : ℝ} (hC : 0 ≤ C)
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop) (counts : ∀ᶠ i in l, ∀ B ≤ G i, Counts B C) :
    ((fun i => (mass (G i) : ℝ) - mass (coarse (G i))) =o[l]
      (fun i => (Fintype.card (W i) : ℝ)^(3/2 : ℝ))) ∧
    ((fun i => (dirtyWedges (coarse (G i)) (cutoff (Fintype.card (W i))) : ℝ)) =o[l]
      (fun i => (Fintype.card (W i) : ℝ)^2)) := by
  let n (i : ι) : ℝ := Fintype.card (W i)
  have hnr : Tendsto n l atTop := tendsto_natCast_atTop_atTop.comp hn
  let M := 10*(C+1)
  constructor
  · apply littleO_of_power_bound (n := n) (M := 2*C*M+2*(M+2+2*C*M)) hnr (by norm_num : (1499/1000 : ℝ) < 3/2)
    filter_upwards [hn.eventually_ge_atTop 1, counts] with i hi h
    exact ⟨sub_nonneg.mpr (Nat.cast_le.mpr (mass_mono (coarse_le _))), (all_host_bounds (G i) hC hi h).1⟩
  · simp_rw [← Real.rpow_two]
    apply littleO_of_power_bound (n := n) (M := 2*C*M) hnr (by norm_num : (1751/1000 : ℝ) < 2)
    filter_upwards [hn.eventually_ge_atTop 1, counts] with i hi h
    exact ⟨Nat.cast_nonneg _, (all_host_bounds (G i) hC hi h).2⟩

/-- Sequence/filter form for arbitrary finite vertex types. It also works at coefficient zero.
The list and degree bounds for this very subgraph hold pointwise, not merely eventually. -/
theorem coarse_asymptotics (G : ∀ i, SimpleGraph (W i)) {C c : ℝ} (hC : 0 ≤ C)
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hm : Tendsto (fun i => (mass (G i) : ℝ) / (Fintype.card (W i) : ℝ)^(3/2 : ℝ)) l (𝓝 c))
    (counts : ∀ᶠ i in l, ∀ B ≤ G i, Counts B C) :
    Tendsto (fun i => (mass (coarse (G i)) : ℝ) / (Fintype.card (W i) : ℝ)^(3/2 : ℝ)) l (𝓝 c) ∧
    ((fun i => (dirtyWedges (coarse (G i)) (cutoff (Fintype.card (W i))) : ℝ)) =o[l]
      (fun i => (Fintype.card (W i) : ℝ)^2)) := by
  obtain ⟨lost, dirt⟩ := all_host_errors G hC hn counts
  exact ⟨by simpa only [sub_div, sub_sub_cancel, sub_zero] using hm.sub lost.tendsto_div_nhds_zero, dirt⟩

/-- All-host coarse regularization in the original edge-count convention. The moment
hypothesis is only eventual in the order and is used only for `H`-free graphs.
The output graphs are spanning subgraphs on the *original* vertex types, are `H`-free,
have the same edge asymptotic, and have `o(n²)` dirty ordered wedges. -/
theorem exists_regularized_free {F : Type*} (H : SimpleGraph F) (G : ∀ i, SimpleGraph (W i))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (free : ∀ i, H.Free (G i)) (counts : ∀ᶠ i in l, ∀ B : SimpleGraph (W i), H.Free B → Counts B C)
    (edges : (fun i => ((G i).edgeFinset.card : ℝ)) ~[l]
      (fun i => c * (Fintype.card (W i) : ℝ)^(3/2 : ℝ))) :
    ∃ R : ∀ i, SimpleGraph (W i),
      (∀ i, R i ≤ G i ∧ H.Free (R i) ∧ (R i).maxDegree ≤ ⌊degreeCap (Fintype.card (W i))⌋₊ ∧
        ∀ x v, (R i).Adj x v → h (R i) (cutoff (Fintype.card (W i))) x v ≤ ⌊listCap (Fintype.card (W i))⌋₊) ∧
      ((fun i => ((R i).edgeFinset.card : ℝ)) ~[l] (fun i => c * (Fintype.card (W i) : ℝ)^(3/2 : ℝ))) ∧
      ((fun i => (dirtyWedges (R i) (cutoff (Fintype.card (W i))) : ℝ)) =o[l] (fun i => (Fintype.card (W i) : ℝ)^2)) := by
  let s (i : ι) : ℝ := (Fintype.card (W i) : ℝ)^(3/2 : ℝ)
  have hp : ∀ᶠ i in l, 0 < s i := (hn.eventually_gt_atTop 0).mono fun i hi =>
    Real.rpow_pos_of_pos (by exact_mod_cast hi) _
  have rat : Tendsto (fun i => ((G i).edgeFinset.card : ℝ) / (c*s i)) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hp.mono fun i hi => (mul_pos hc hi).ne')).mp edges
  have massLim : Tendsto (fun i => (mass (G i) : ℝ)/s i) l (𝓝 (2*c)) := by
    have aux := rat.const_mul (2*c)
    rw [mul_one] at aux
    refine aux.congr' (hp.mono fun i hi => ?_)
    change 2*c*((G i).edgeFinset.card/(c*s i)) = (mass (G i) : ℝ)/s i
    rw [mass_eq_twice_edges, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hc.ne', hi.ne']
  have inherited : ∀ᶠ i in l, ∀ B ≤ G i, Counts B C :=
    counts.mono fun i hi B hB => hi B (fun hf => free i (hf.trans (.of_le hB)))
  obtain ⟨limR, dirt⟩ := coarse_asymptotics G hC hn massLim inherited
  refine ⟨fun i => coarse (G i), fun i => ⟨coarse_le _, coarse_free (free i), coarse_maxDegree _, coarse_lists _⟩, ?_, dirt⟩
  apply isEquivalent_of_tendsto_one
  have aux := limR.div_const (2*c)
  rw [div_self (mul_pos (by norm_num) hc).ne'] at aux
  refine aux.congr' (hp.mono fun i hi => ?_)
  change (mass (coarse (G i)) : ℝ)/s i/(2*c) = ((coarse (G i)).edgeFinset.card : ℝ)/(c*s i)
  rw [mass_eq_twice_edges, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hc.ne', hi.ne']

end Families
end FlagTrim
