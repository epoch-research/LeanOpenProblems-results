import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Comparable degree cores at separated scales

On a finite set `S` in an arbitrary ambient simple graph, `core G n q S` is the
largest induced subgraph of minimum degree at least `n/q` (the condition is
written without division). Deleting low-degree vertices bounds the edge loss.
The ladder uses `Nat.log 2 n`, and the density hypothesis counts **unoriented**
edges of the induced graph.
-/

namespace EG.CoreLadder

universe u

section Graph
variable {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of neighbors of `v` in a finite vertex set, whether or not `v ∈ S`. -/
def degreeInto (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

lemma degreeInto_mono {S T : Finset V} (h : S ⊆ T) (v : V) :
    degreeInto G S v ≤ degreeInto G T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma degreeInto_le_card (S : Finset V) (v : V) : degreeInto G S v ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset ..)

/-- Number of unoriented edges with both ends in `S`. -/
def edgeCount (S : Finset V) : ℕ := (G.induce (↑S : Set V)).edgeFinset.card

/-- The same edges as an actual finset of pairs of *ambient* vertices. -/
def inducedEdges (S : Finset V) : Finset (Sym2 V) := S.sym2.filter (· ∈ G.edgeSet)

lemma map_induce_edgeFinset (S : Finset V) :
    (G.induce (↑S : Set V)).edgeFinset.map (Function.Embedding.subtype (· ∈ (↑S : Set V))).sym2Map =
      inducedEdges G S := by
  aesop (add simp [inducedEdges, Finset.ext_iff, Sym2.exists, Sym2.forall, SimpleGraph.adj_comm])

lemma edgeCount_eq_card_inducedEdges (S : Finset V) : edgeCount G S = (inducedEdges G S).card :=
  (Finset.card_map _).symm.trans (congrArg Finset.card (map_induce_edgeFinset G S))

lemma inducedEdges_mono {D S : Finset V} (hs : D ⊆ S) : inducedEdges G D ⊆ inducedEdges G S :=
  Finset.filter_subset_filter _ (Finset.sym2_mono hs)

lemma edgeCount_mono {D S : Finset V} (hs : D ⊆ S) : edgeCount G D ≤ edgeCount G S := by
  simpa only [edgeCount_eq_card_inducedEdges] using Finset.card_le_card (inducedEdges_mono G hs)

lemma degree_induce (S : Finset V) (v : (↑S : Set V)) :
    (G.induce (↑S : Set V)).degree v = degreeInto G S v := by
  let f : (↑S : Set V) ↪ V := Function.Embedding.subtype _
  have h : ((G.induce (↑S : Set V)).neighborFinset v).map f = S.filter (G.Adj v) := by
    ext y
    simp [f, and_comm]
  exact (Finset.card_map f).symm.trans (congrArg Finset.card h)

lemma two_mul_edgeCount (S : Finset V) :
    2 * edgeCount G S = ∑ v ∈ S, degreeInto G S v := by
  rw [edgeCount, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [degree_induce]
  exact S.sum_attach _

lemma two_mul_edgeCount_le (S : Finset V) : 2 * edgeCount G S ≤ S.card ^ 2 := by
  rw [two_mul_edgeCount]
  calc
    _ ≤ ∑ _v ∈ S, S.card := Finset.sum_le_sum fun v _ ↦ degreeInto_le_card G S v
    _ = _ := by simp [pow_two]

variable [DecidableEq V]

/-- Subtracting the induced counts really does count the ambient set of edges
outside `D`, without any finiteness assumption on the ambient graph. -/
lemma card_edgesOutside {D S : Finset V} (hs : D ⊆ S) :
    (inducedEdges G S \ inducedEdges G D).card = edgeCount G S - edgeCount G D := by
  simpa only [edgeCount_eq_card_inducedEdges] using Finset.card_sdiff_of_subset (inducedEdges_mono G hs)

/-- In the finite-edge representation this hypothesis is definitionally `EG.On S E`. -/
lemma inducedEdges_fromEdgeSet (S : Finset V) (E : Finset (Sym2 V))
    (hOn : ∀ e ∈ E, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ S) :
    inducedEdges (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 V))) S = E := by
  ext e
  simp only [inducedEdges, Finset.mem_filter, Finset.mem_sym2_iff, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨fun h ↦ h.2.1, fun he ↦ ⟨(hOn _ he).2, he, (hOn _ he).1⟩⟩

lemma edgeCount_fromEdgeSet (S : Finset V) (E : Finset (Sym2 V))
    (hOn : ∀ e ∈ E, ¬e.IsDiag ∧ ∀ v ∈ e, v ∈ S) :
    edgeCount (SimpleGraph.fromEdgeSet (↑E : Set (Sym2 V))) S = E.card := by
  rw [edgeCount_eq_card_inducedEdges, inducedEdges_fromEdgeSet S E hOn]

lemma degreeInto_insert {S : Finset V} {x : V} (hx : x ∉ S) (v : V) :
    degreeInto G (insert x S) v = degreeInto G S v + if G.Adj x v then 1 else 0 := by
  by_cases h : G.Adj x v
  · have hx' : x ∉ S.filter (G.Adj v) := by simp [hx]
    simp [degreeInto, Finset.filter_insert, h, h.symm, Finset.card_insert_of_notMem hx']
  · have h' : ¬G.Adj v x := fun e ↦ h e.symm
    simp [degreeInto, Finset.filter_insert, h, h']

lemma edgeCount_insert {S : Finset V} {x : V} (hx : x ∉ S) :
    edgeCount G (insert x S) = edgeCount G S + degreeInto G S x := by
  have h := two_mul_edgeCount G (insert x S)
  rw [Finset.sum_insert hx] at h
  simp_rw [degreeInto_insert G hx] at h
  rw [Finset.sum_add_distrib, ← two_mul_edgeCount G S] at h
  simp only [SimpleGraph.irrefl, if_false, add_zero, Finset.sum_boole, Nat.cast_id] at h
  change 2 * _ = degreeInto G S x + (2 * edgeCount G S + degreeInto G S x) at h
  omega

/-- Every vertex of `T` has degree at least `n/q` in `T` (division-free). -/
def Thick (n q : ℕ) (T : Finset V) : Prop := ∀ v ∈ T, n ≤ q * degreeInto G T v

/-- The union of all thick subsets of `S`, keeping the ambient vertex type. -/
noncomputable def core (n q : ℕ) (S : Finset V) : Finset V := by
  classical
  exact S.filter fun v ↦ ∃ T ⊆ S, v ∈ T ∧ Thick G n q T

lemma core_subset (n q : ℕ) (S : Finset V) : core G n q S ⊆ S := by
  classical
  exact Finset.filter_subset ..

lemma subset_core {n q : ℕ} {S T : Finset V} (hT : T ⊆ S) (ht : Thick G n q T) :
    T ⊆ core G n q S := by
  classical
  intro v hv
  exact Finset.mem_filter.mpr ⟨hT hv, T, hT, hv, ht⟩

lemma core_thick (n q : ℕ) (S : Finset V) : Thick G n q (core G n q S) := by
  classical
  intro v hv
  obtain ⟨T, hT, hvT, ht⟩ := (Finset.mem_filter.mp hv).2
  exact (ht v hvT).trans <| Nat.mul_le_mul_left _ (degreeInto_mono G (subset_core G hT ht) v)

lemma core_mono_set {S T : Finset V} (n q : ℕ) (h : S ⊆ T) :
    core G n q S ⊆ core G n q T :=
  subset_core G ((core_subset G n q S).trans h) (core_thick G n q S)

lemma core_mono_scale (S : Finset V) (n : ℕ) {q r : ℕ} (h : q ≤ r) :
    core G n q S ⊆ core G n r S := by
  apply subset_core G (core_subset G n q S)
  exact fun v hv ↦ (core_thick G n q S v hv).trans (Nat.mul_le_mul_right _ h)

/-- A vertex omitted by the largest core has strictly too few neighbors even
  to be added to the *final* core. -/
lemma outside_core {n q : ℕ} {S : Finset V} {y : V} (hy : y ∈ S) (ho : y ∉ core G n q S) :
    q * degreeInto G (core G n q S) y < n := by
  by_contra! h
  let C := core G n q S
  have hs : insert y C ⊆ S := Finset.insert_subset hy (core_subset G n q S)
  have hC : Thick G n q (insert y C) := by
    intro v hv
    have hm := Nat.mul_le_mul_left q (degreeInto_mono G (Finset.subset_insert y C) v)
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact h.trans hm
    · exact (core_thick G n q S v hmem).trans hm
  exact ho (subset_core G hs hC (Finset.mem_insert_self ..))

/-- Peeling estimate: every deleted vertex costs strictly less than `n/q`
  edges at the time of its deletion. The addition form avoids truncated
  differences of naturals and records the number of deleted vertices. -/
theorem peel_bound (n q : ℕ) (S : Finset V) :
    q * edgeCount G S + n * (core G n q S).card ≤
      q * edgeCount G (core G n q S) + n * S.card := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih
  by_cases h : Thick G n q S
  · have heq := Finset.Subset.antisymm (core_subset G n q S) (subset_core G (Finset.Subset.refl S) h)
    rw [heq]
  · obtain ⟨v, hv, hlow⟩ : ∃ v ∈ S, q * degreeInto G S v < n := by
      simpa only [Thick, not_forall, not_le, exists_prop] using h
    let T := S.erase v
    have hTS : T ⊆ S := Finset.erase_subset ..
    have hC : core G n q T = core G n q S := by
      apply Finset.Subset.antisymm (core_mono_set G n q hTS)
      apply subset_core G _ (core_thick G n q S)
      apply Finset.subset_erase.mpr ⟨core_subset G n q S, ?_⟩
      intro hvC
      exact hlow.not_ge <| (core_thick G n q S v hvC).trans
        (Nat.mul_le_mul_left q (degreeInto_mono G (core_subset G n q S) v))
    have hed : edgeCount G S = edgeCount G T + degreeInto G T v := by
      simpa only [Finset.insert_erase hv] using edgeCount_insert G (Finset.notMem_erase v S)
    have hdeg := (Nat.mul_le_mul_left q (degreeInto_mono G hTS v)).trans hlow.le
    calc
      _ = (q * edgeCount G T + n * (core G n q T).card) + q * degreeInto G T v := by
        rw [hed, hC]; ring
      _ ≤ (q * edgeCount G (core G n q T) + n * T.card) + n :=
        Nat.add_le_add (ih T (Finset.erase_ssubset hv)) hdeg
      _ = _ := by rw [hC, ← Finset.card_erase_add_one hv]; dsimp [T]; ring

/-- The simpler bound that does not need the size of the core. -/
theorem outside_edge_bound (n q : ℕ) (S : Finset V) :
    q * (edgeCount G S - edgeCount G (core G n q S)) ≤ n * S.card := by
  have h := peel_bound G n q S
  rw [Nat.mul_sub]
  omega

private lemma size_sq_of_peeling {n m e c b : ℕ} (hb : 2 ≤ b)
    (hd : n ^ 2 < b * m) (hp : b ^ 2 * m ≤ b ^ 2 * e + n * n)
    (hc : 2 * e ≤ c ^ 2) : n ^ 2 ≤ b * c ^ 2 := by
  by_contra! h
  have hb' : 0 < b := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left hd hb'
  have h₂ := Nat.mul_le_mul_left (b ^ 2) hc
  have h₃ := Nat.mul_le_mul_right (n ^ 2) hb
  have h₄ := Nat.mul_lt_mul_of_pos_left h hb'
  nlinarith only [h₁, h₂, h₃, h₄, hp]

/-- At density above `1/L^16` the first core already has size at least `n/L^8`. -/
theorem initial_core_size (S : Finset V) {L : ℕ} (hL : 2 ≤ L)
    (hd : S.card ^ 2 < L ^ 16 * edgeCount G S) :
    S.card ≤ L ^ 8 * (core G S.card (L ^ 32) S).card := by
  let C := core G S.card (L ^ 32) S
  have hp := peel_bound G S.card (L ^ 32) S
  have hp' : (L ^ 16) ^ 2 * edgeCount G S ≤ (L ^ 16) ^ 2 * edgeCount G C + S.card * S.card := by
    rw [← pow_mul]
    exact (Nat.le_add_right ..).trans hp
  have hb : 2 ≤ L ^ 16 := hL.trans (Nat.le_pow (by decide : 0 < 16))
  have h := size_sq_of_peeling hb hd hp' (two_mul_edgeCount_le G C)
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  simpa only [mul_pow, ← pow_mul] using h

end Graph

/-! ## The numerical ladder -/

/-- The base for counting the steps of the ladder, twice as large on the log scale
as the exponent `200` used to move one step. -/
def ladderBase : ℕ := 200 ^ 2

/-- A single absolute comparison constant: `(200^2)^8 = 200^16`. -/
def comparisonConstant : ℕ := ladderBase ^ 8

/-- An explicit (deliberately very large) uniform cutoff. -/
def threshold (H : ℕ) : ℕ := 2 ^ (ladderBase ^ (102400 * H + 1))

/-- The denominator of the minimum-degree threshold at level `i`. -/
def scale (L i : ℕ) : ℕ := (L ^ 32) ^ (200 ^ i)

@[simp] lemma scale_zero (L : ℕ) : scale L 0 = L ^ 32 := by simp [scale]

lemma scale_succ (L i : ℕ) : scale L (i+1) = scale L i ^ 200 := by
  rw [scale, scale, pow_succ 200, pow_mul]

lemma scale_ge_initial (L i : ℕ) : L ^ 32 ≤ scale L i :=
  Nat.le_pow (Nat.pow_pos (by decide : 0 < 200))

private lemma square_le_exp (r : ℕ) : (r + 1) ^ 2 ≤ 200 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ 200]
    calc
      _ ≤ ((r + 1) * 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = (r + 1) ^ 2 * 4 := by norm_num [mul_pow]
      _ ≤ (r + 1) ^ 2 * 200 := Nat.mul_le_mul_left _ (by decide)
      _ ≤ _ := Nat.mul_le_mul_right _ ih

private lemma exponent_budget {H r : ℕ} (hr : 102400 * H ≤ r + 1) :
    16 * (r + 1) * 32 * (200 ^ r) * (200 * H) ≤ ladderBase ^ r := by
  have h : 102400 * H * (r + 1) ≤ 200 ^ r := calc
    _ ≤ (r + 1) * (r + 1) := Nat.mul_le_mul_right _ hr
    _ = (r + 1) ^ 2 := (pow_two _).symm
    _ ≤ _ := square_le_exp r
  calc
    _ = (102400 * H * (r + 1)) * 200 ^ r := by ring
    _ ≤ 200 ^ r * 200 ^ r := Nat.mul_le_mul_right _ h
    _ = _ := by rw [ladderBase, pow_two, mul_pow]

lemma three_le_log {H n : ℕ} (hn : threshold H ≤ n) : 3 ≤ Nat.log 2 n := by
  have h : ladderBase ^ (102400 * H + 1) ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact (show 3 ≤ ladderBase by decide).trans ((Nat.le_pow (Nat.succ_pos _)).trans h)

private lemma log_bounds {H n : ℕ} (hn : threshold H ≤ n) :
    2 ≤ Nat.log 2 n ∧ 102400 * H ≤ Nat.log ladderBase (Nat.log 2 n) := by
  have h : ladderBase ^ (102400 * H + 1) ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact ⟨(by decide : 2 ≤ 3).trans (three_le_log hn),
    (Nat.le_succ _).trans (Nat.le_log_of_pow_le (by decide : 1 < ladderBase) h)⟩

/-- The number `r+1` of steps suffices to absorb even the worst possible growth
from the initial `n/L^8` vertices up to all `n` vertices. -/
lemma growth_budget (L : ℕ) : L ^ 8 ≤ comparisonConstant ^ (Nat.log ladderBase L + 1) := by
  let r := Nat.log ladderBase L
  have h : L ≤ ladderBase ^ (r + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < ladderBase) L).le
  calc
    _ ≤ (ladderBase ^ (r+1)) ^ 8 := Nat.pow_le_pow_left h _
    _ = _ := by rw [comparisonConstant, ← pow_mul, ← pow_mul, Nat.mul_comm (r+1) 8]

/-- All starting scales of the `r+1` pairs meet the upper power cutoff.  The
proof uses only integer logarithms, monotonicity of powers, and `(r+1)^2 ≤ 200^r`. -/
lemma scale_budget {H n : ℕ} (hn : threshold H ≤ n) {i : ℕ}
    (hi : i ≤ Nat.log ladderBase (Nat.log 2 n)) :
    scale (Nat.log 2 n) i ^ (200 * H) ≤ n := by
  let L := Nat.log 2 n
  let r := Nat.log ladderBase L
  obtain ⟨hL, hr⟩ := log_bounds hn
  have hn' : n ≠ 0 := by rintro rfl; simp at hL
  have hL' : L ≠ 0 := by dsimp [L]; omega
  have upper : L ≤ 2 ^ (16 * (r + 1)) := calc
    _ ≤ ladderBase ^ (r + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < ladderBase) L).le
    _ ≤ (2 ^ 16) ^ (r + 1) := Nat.pow_le_pow_left (by decide : ladderBase ≤ 2 ^ 16) _
    _ = _ := (pow_mul ..).symm
  have hexp := (exponent_budget (r := r) (hr.trans (Nat.le_succ _))).trans
    (Nat.pow_log_le_self ladderBase hL')
  calc
    scale L i ^ (200 * H) ≤ scale L r ^ (200 * H) := Nat.pow_le_pow_left
      (Nat.pow_le_pow_right (pow_pos (by dsimp [L]; omega) _) (Nat.pow_le_pow_right (by decide) hi)) _
    _ ≤ (((2 ^ (16 * (r + 1))) ^ 32) ^ (200 ^ r)) ^ (200 * H) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left upper _) _) _
    _ = 2 ^ (16 * (r + 1) * 32 * 200 ^ r * (200 * H)) := by simp only [← pow_mul]
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ n := Nat.pow_log_le_self 2 hn'

/-- Multiplicative pigeonhole: not every successive entry can grow by more
than `K` when the product of these worst growth factors reaches the endpoint. -/
lemma comparable_step (a : ℕ → ℕ) (K r : ℕ)
    (hbound : a (r + 1) ≤ K ^ (r + 1) * a 0) : ∃ i ≤ r, a (i+1) ≤ K * a i := by
  by_contra! h
  have lower (j : ℕ) (hj : j ≤ r) : K ^ j * a 0 ≤ a j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = K * (K ^ j * a 0) := by rw [pow_succ]; ring
        _ ≤ K * a j := Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ a (j+1) := (h j (by omega)).le
  have hlast : K ^ (r+1) * a 0 < a (r+1) := calc
    _ = K * (K ^ r * a 0) := by rw [pow_succ]; ring
    _ ≤ K * a r := Nat.mul_le_mul_left _ (lower r le_rfl)
    _ < _ := h r le_rfl
  exact hlast.not_ge hbound

/-- Above the cutoff for the ladder, even the *floor* base-two logarithm
is at least the real natural logarithm. -/
lemma real_log_le_natLog {n : ℕ} (hl : 3 ≤ Nat.log 2 n) : Real.log n ≤ (Nat.log 2 n : ℝ) := by
  have hn : 0 < n := by
    have h := Nat.log_le_self 2 n
    omega
  have hu : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hx := Real.log_lt_log (Nat.cast_pos.mpr hn) hu
  rw [Real.log_pow, Nat.cast_add_one] at hx
  have hb : Real.log 2 ≤ 3 / 4 := by linarith only [Real.log_two_lt_d9]
  have h3 : 3 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hl
  calc
    _ ≤ _ := hx.le
    _ ≤ ((Nat.log 2 n : ℝ) + 1) * (3/4) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ _ := by linarith only [h3]

/-! ## The ambient core ladder -/

section Ladder
variable {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Witness at two consecutive scales. Here `H` is the prescribed power cutoff,
`K` compares the core orders, and `z` is the denominator at the lower level. -/
structure Ladder (S : Finset V) (H K z : ℕ) (X D : Finset V) : Prop where
  inner_core : X = core G S.card z S
  outer_core : D = core G S.card (z ^ 200) S
  inner_subset : X ⊆ D
  outer_subset : D ⊆ S
  two_le_z : 2 ≤ z
  scale_lower : (Nat.log 2 S.card) ^ 32 ≤ z
  scale_upper : z ^ (200 * H) ≤ S.card
  comparable : D.card ≤ K * X.card
  log_size : S.card ≤ (Nat.log 2 S.card) ^ 8 * X.card
  scale_size : S.card ≤ z * X.card
  inner_degree : Thick G S.card z X
  outer_degree : Thick G S.card (z ^ 200) D
  outside_edges : z ^ 200 * (edgeCount G S - edgeCount G D) ≤ S.card ^ 2
  outside_degree : ∀ y ∈ S, y ∉ D → z ^ 200 * degreeInto G D y < S.card

/-- **Core ladder lemma**, with an explicit cutoff and comparison constant.
Neither depends on the graph, the vertex set, or its ambient type. -/
theorem ladder_at (S : Finset V) {H : ℕ} (hn : threshold H ≤ S.card)
    (hd : S.card ^ 2 < (Nat.log 2 S.card) ^ 16 * edgeCount G S) :
    ∃ (z : ℕ) (X D : Finset V), Ladder G S H comparisonConstant z X D := by
  let n := S.card
  let L := Nat.log 2 n
  let r := Nat.log ladderBase L
  let C := fun i ↦ core G n (scale L i) S
  have hL : 2 ≤ L := (log_bounds hn).1
  have hC₀ : n ≤ L ^ 8 * (C 0).card := by
    simpa only [C, scale_zero] using initial_core_size G S hL hd
  have hbound : (C (r+1)).card ≤ comparisonConstant ^ (r+1) * (C 0).card :=
    ((Finset.card_le_card (core_subset G n _ S)).trans hC₀).trans
      (Nat.mul_le_mul_right _ (growth_budget L))
  obtain ⟨i, hi, hstep⟩ := comparable_step (fun j ↦ (C j).card) _ _ hbound
  let z := scale L i
  let X := C i
  let D := core G n (z ^ 200) S
  have hD : D = C (i+1) := by simp only [D, C, z, scale_succ]
  have hbase : L ^ 32 ≤ z := scale_ge_initial L i
  have hinit : C 0 ⊆ X :=
    core_mono_scale G S n (le_trans (scale_zero L).le hbase)
  have hX : n ≤ L ^ 8 * X.card := hC₀.trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card hinit))
  refine ⟨z, X, D, {
    inner_core := rfl
    outer_core := rfl
    inner_subset := core_mono_scale G S n (Nat.le_pow (by decide : 0 < 200))
    outer_subset := core_subset G n _ S
    two_le_z := hL.trans ((Nat.le_pow (by decide : 0 < 32)).trans hbase)
    scale_lower := hbase
    scale_upper := scale_budget hn hi
    comparable := by simpa only [hD] using hstep
    log_size := hX
    scale_size := hX.trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 8 ≤ 32)).trans hbase))
    inner_degree := core_thick G n _ S
    outer_degree := core_thick G n _ S
    outside_edges := ?_
    outside_degree := fun _ hy ho ↦ outside_core G hy ho }⟩
  simpa only [pow_two] using outside_edge_bound G n (z ^ 200) S

/-- The same result with ordinary natural-number division in the density test. -/
theorem ladder_at_of_div_lt (S : Finset V) {H : ℕ} (hn : threshold H ≤ S.card)
    (hd : S.card ^ 2 / (Nat.log 2 S.card) ^ 16 < edgeCount G S) :
    ∃ (z : ℕ) (X D : Finset V), Ladder G S H comparisonConstant z X D := by
  have hL : 0 < Nat.log 2 S.card := Nat.lt_of_lt_of_le (by decide) (log_bounds hn).1
  apply ladder_at G S hn
  simpa only [Nat.mul_comm (edgeCount G S)] using (Nat.div_lt_iff_lt_mul (pow_pos hL 16)).mp hd

/-- Density input with the real natural logarithm, for a sparse/dense split
formulated using real division. -/
theorem ladder_at_of_real_log (S : Finset V) {H : ℕ} (hn : threshold H ≤ S.card)
    (hd : (S.card : ℝ) ^ 2 / (Real.log S.card) ^ 16 < (edgeCount G S : ℝ)) :
    ∃ (z : ℕ) (X D : Finset V), Ladder G S H comparisonConstant z X D := by
  have hL := three_le_log hn
  have hn' : 1 < (S.card : ℝ) := by
    exact_mod_cast (by have h := Nat.log_le_self 2 S.card; omega : 1 < S.card)
  have hlog := Real.log_pos hn'
  have hpow := pow_le_pow_left₀ hlog.le (real_log_le_natLog hL) 16
  have he := (div_lt_iff₀ (pow_pos hlog 16)).mp hd
  have hr : (S.card : ℝ) ^ 2 < (Nat.log 2 S.card : ℝ) ^ 16 * edgeCount G S := calc
    _ < _ := he
    _ ≤ (edgeCount G S : ℝ) * (Nat.log 2 S.card : ℝ) ^ 16 :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = _ := mul_comm ..
  apply ladder_at G S hn
  exact_mod_cast hr

end Ladder

/-- Uniform constants formulation; in fact `K = 200^16` works for every `H`,
and only the large-order cutoff needs to be chosen after `H` is known. -/
theorem exists_ladder (H : ℕ) :
    ∃ K N₀ : ℕ, ∀ {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (S : Finset V), N₀ ≤ S.card → S.card ^ 2 < (Nat.log 2 S.card) ^ 16 * edgeCount G S →
      ∃ (z : ℕ) (X D : Finset V), Ladder G S H K z X D := by
  refine ⟨comparisonConstant, threshold H, ?_⟩
  intro V _ G _ S hn hd
  exact ladder_at G S hn hd

namespace Ladder
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S X D : Finset V}
  {H K z : ℕ} (h : Ladder G S H K z X D)
include h

lemma z_pos : 0 < z := (by decide : 0 < 2).trans_le h.two_le_z

lemma order_pos : 0 < S.card := (pow_pos h.z_pos _).trans_le h.scale_upper

lemma inner_nonempty : X.Nonempty :=
  Finset.card_pos.mp (Nat.pos_of_mul_pos_left (h.order_pos.trans_le h.scale_size))

lemma outer_nonempty : D.Nonempty := h.inner_nonempty.mono h.inner_subset

/-- The lower bound on the selected scale also holds with the real natural logarithm. -/
lemma scale_lower_real (hl : 3 ≤ Nat.log 2 S.card) : (Real.log S.card) ^ 32 ≤ (z : ℝ) := by
  have hn : 1 ≤ (S.card : ℝ) := by exact_mod_cast h.order_pos
  exact (pow_le_pow_left₀ (Real.log_nonneg hn) (real_log_le_natLog hl) 32).trans
    (by exact_mod_cast h.scale_lower)

/-- Edge loss bound with natural-number division. -/
lemma outside_edges_le_div : edgeCount G S - edgeCount G D ≤ S.card ^ 2 / z ^ 200 :=
  (Nat.le_div_iff_mul_le (pow_pos h.z_pos _)).mpr <| (Nat.mul_comm ..) ▸ h.outside_edges

/-- No omitted vertex has enough neighbors to join the outer core. -/
lemma outside_degree_lt_ceilDiv {y : V} (hy : y ∈ S) (ho : y ∉ D) :
    degreeInto G D y < S.card ⌈/⌉ z ^ 200 :=
  lt_of_not_ge fun hbad ↦ (h.outside_degree y hy ho).not_ge
    ((ceilDiv_le_iff_le_mul (pow_pos h.z_pos _)).mp hbad)

end Ladder

/-- For a nonempty witness set the pointwise degree bound is a genuine bound
on Mathlib's minimum degree of the induced graph. -/
lemma Thick.le_mul_minDegree {V : Type u} {G : SimpleGraph V} [DecidableRel G.Adj]
    {n q : ℕ} {T : Finset V} (ht : Thick G n q T) (hne : T.Nonempty) :
    n ≤ q * (G.induce (↑T : Set V)).minDegree := by
  have : Nonempty (↑T : Set V) := hne.coe_sort
  obtain ⟨v, hv⟩ := (G.induce (↑T : Set V)).exists_minimal_degree_vertex
  rw [hv, degree_induce]
  exact ht v v.property

namespace Ladder
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {S X D : Finset V}
  {H K z : ℕ} (h : Ladder G S H K z X D)
include h

lemma inner_minDegree : S.card ≤ z * (G.induce (↑X : Set V)).minDegree :=
  h.inner_degree.le_mul_minDegree h.inner_nonempty

lemma outer_minDegree : S.card ≤ z ^ 200 * (G.induce (↑D : Set V)).minDegree :=
  h.outer_degree.le_mul_minDegree h.outer_nonempty

end Ladder

end EG.CoreLadder
