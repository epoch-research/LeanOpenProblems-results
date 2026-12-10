import FormalConjecturesUtil

/-! # Total cross-arm palette collisions on five-walks

A bag `bag A a` is any subset of the common neighbors of `A` and `a`.
A palette `F a x` is read only on darts of `J`; opposite darts may have
unrelated palettes. All counts are ordered and allow repeated vertices.
-/

namespace Erdos713.Rich

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Number of ordered walks `A-x-a-b-y-B` with a cross-arm collision. A walk
with several common labels is counted just once. -/
def crossJ (bag F : V → V → Finset V) (A B : V) : ℕ :=
  ∑ a, ∑ b, if J.Adj a b then
    ((bag A a ×ˢ bag B b).filter fun z => ¬Disjoint (F a z.1) (F b z.2)).card else 0

/-- Number of valid oriented darts carrying `w`. -/
def dartFlagLoad (F : V → V → Finset V) (w : V) : ℕ :=
  ∑ a, ∑ x ∈ J.neighborFinset a, if w ∈ F a x then 1 else 0

/-- Sum of intersection sizes over ordered dart pairs, in neighbor notation. -/
def dartInterSum (F : V → V → Finset V) : ℕ :=
  ∑ a, ∑ x ∈ J.neighborFinset a, ∑ b, ∑ y ∈ J.neighborFinset b,
    (F a x ∩ F b y).card

omit [Fintype V] in
private lemma collision_card_le (s t : Finset V) (p q : V → Finset V) :
    ((s ×ˢ t).filter fun z => ¬Disjoint (p z.1) (q z.2)).card ≤
      ∑ x ∈ s, ∑ y ∈ t, (p x ∩ q y).card := by
  rw [Finset.card_filter, sum_product]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  dsimp only
  split_ifs with h
  · exact Nat.zero_le _
  · exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp h)

omit [DecidableEq V] in
/-- Sum out the endpoint of one arm. Each valid dart `(a,x)` can occur
for at most `degree x` endpoints. -/
private lemma bag_sum_le (bag : V → V → Finset V)
    (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)
    {Δ : ℕ} (hdeg : ∀ v, J.degree v ≤ Δ) (f : V → V → ℕ) :
    (∑ A, ∑ a, ∑ x ∈ bag A a, f a x) ≤ Δ * ∑ a, ∑ x ∈ J.neighborFinset a, f a x := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ A, ∑ x ∈ J.neighborFinset a, if J.Adj x A then f a x else 0 := by
      refine sum_le_sum fun A _ => ?_
      calc
        _ = ∑ x ∈ bag A a, if J.Adj x A then f a x else 0 :=
          sum_congr rfl fun x hx => (if_pos (hbag A a x hx).1.symm).symm
        _ ≤ _ := sum_le_sum_of_subset
          (fun x hx => (J.mem_neighborFinset a x).mpr (hbag A a x hx).2)
    _ = ∑ x ∈ J.neighborFinset a, J.degree x * f a x := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, ← J.neighborFinset_eq_filter]
      simp
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hdeg x)

private lemma crossJ_le_bag_sum (bag F : V → V → Finset V) (A B : V) :
    crossJ J bag F A B ≤ ∑ a, ∑ x ∈ bag A a, ∑ b, ∑ y ∈ bag B b,
      (F a x ∩ F b y).card := by
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm (s := bag A a)]
  refine sum_le_sum fun b _ => ?_
  split_ifs
  · exact collision_card_le (bag A a) (bag B b) (F a) (F b)
  · exact Nat.zero_le _

/-- Every colliding ordered dart pair allows at most `Δ²` ordered endpoint
pairs. Keeping label multiplicity on the right is safe. -/
theorem sum_crossJ_le_dartInterSum (bag F : V → V → Finset V)
    (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)
    {Δ : ℕ} (hdeg : ∀ v, J.degree v ≤ Δ) :
    (∑ A, ∑ B, crossJ J bag F A B) ≤ Δ^2 * dartInterSum J F := by
  let g (a x : V) := ∑ b, ∑ y ∈ J.neighborFinset b, (F a x ∩ F b y).card
  calc
    _ ≤ ∑ A, ∑ a, ∑ x ∈ bag A a, Δ * g a x := by
      refine sum_le_sum fun A _ => ?_
      calc
        _ ≤ ∑ B, ∑ a, ∑ x ∈ bag A a, ∑ b, ∑ y ∈ bag B b, (F a x ∩ F b y).card :=
          sum_le_sum fun B _ => crossJ_le_bag_sum J bag F A B
        _ = ∑ a, ∑ x ∈ bag A a, ∑ B, ∑ b, ∑ y ∈ bag B b, (F a x ∩ F b y).card := by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
        _ ≤ _ := sum_le_sum fun a _ => sum_le_sum fun x _ =>
          bag_sum_le J bag hbag hdeg (fun b y => (F a x ∩ F b y).card)
    _ ≤ Δ * ∑ a, ∑ x ∈ J.neighborFinset a, Δ * g a x :=
      bag_sum_le J bag hbag hdeg _
    _ = _ := by simp only [dartInterSum, g, ← mul_sum, sq, mul_assoc]

/-- For one fixed palette `s`, count intersections with label multiplicity
by first fixing the label. -/
theorem sum_dart_inter_eq_sum_load (F : V → V → Finset V) (s : Finset V) :
    (∑ b, ∑ y ∈ J.neighborFinset b, (s ∩ F b y).card) =
      ∑ w ∈ s, dartFlagLoad J F w := by
  simp only [dartFlagLoad, ← filter_mem_eq_inter, card_filter]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A size cap per valid dart and a load cap per label bound all flagged
ordered dart pairs, including equal or reversed darts. -/
theorem dartInterSum_le (F : V → V → Finset V) {K L : ℕ}
    (hsize : ∀ a x, J.Adj a x → (F a x).card ≤ K)
    (hload : ∀ w, dartFlagLoad J F w ≤ L) :
    dartInterSum J F ≤ (2 * J.edgeFinset.card) * K * L := by
  calc
    _ ≤ ∑ a, ∑ _x ∈ J.neighborFinset a, K * L := by
      refine sum_le_sum fun a _ => sum_le_sum fun x hx => ?_
      rw [sum_dart_inter_eq_sum_load]
      calc
        _ ≤ ∑ _w ∈ F a x, L := sum_le_sum fun w _ => hload w
        _ = (F a x).card * L := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hsize a x ((J.mem_neighborFinset a x).mp hx))
    _ = (∑ a, J.degree a) * (K * L) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by simp
    _ = _ := by rw [J.sum_degrees_eq_twice_card_edges, mul_assoc (2 * _)]

/-- Global cross-arm bound for oriented load `L`. For unoriented edge load `B`,
take `L = 2*B`; for an `m`-page footprint take `K = 2*m+2`. -/
theorem sum_crossJ_le (bag F : V → V → Finset V)
    (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)
    {Δ K L : ℕ} (hdeg : ∀ v, J.degree v ≤ Δ)
    (hsize : ∀ a x, J.Adj a x → (F a x).card ≤ K)
    (hload : ∀ w, dartFlagLoad J F w ≤ L) :
    (∑ A, ∑ B, crossJ J bag F A B) ≤ Δ^2 * (2 * J.edgeFinset.card) * K * L := by
  simpa only [mul_assoc] using (sum_crossJ_le_dartInterSum J bag F hbag hdeg).trans
    (Nat.mul_le_mul_left (Δ^2) (dartInterSum_le J F hsize hload))

omit [DecidableEq V] in
/-- Pass between the actual dart type and the iterated neighbor sum. -/
theorem sum_dart_ends {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    (∑ e : J.Dart, f e.fst e.snd) = ∑ a, ∑ x ∈ J.neighborFinset a, f a x := by
  let e : J.Dart ≃ (Σ a, ↑(J.neighborFinset a)) :=
    { toFun d := ⟨d.fst, d.snd, (J.mem_neighborFinset _ _).mpr d.adj⟩
      invFun z := ⟨(z.1, z.2), (J.mem_neighborFinset _ _).mp z.2.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  calc
    _ = ∑ z : Σ a, ↑(J.neighborFinset a), f z.1 z.2 := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = _ := by rw [Fintype.sum_sigma]; exact sum_congr rfl fun a _ => sum_coe_sort (J.neighborFinset a) (f a)

/-- Darts index exactly the pivot pairs retained by the outer `if` in `crossJ`. -/
theorem crossJ_eq_sum_darts (bag F : V → V → Finset V) (A B : V) :
    crossJ J bag F A B = ∑ d : J.Dart,
      ((bag A d.fst ×ˢ bag B d.snd).filter fun z =>
        ¬Disjoint (F d.fst z.1) (F d.snd z.2)).card := by
  rw [sum_dart_ends J (fun a b => ((bag A a ×ˢ bag B b).filter fun z =>
    ¬Disjoint (F a z.1) (F b z.2)).card)]
  simp only [crossJ, neighborFinset_eq_filter, sum_filter]

/-- `dartFlagLoad` agrees with the filtered dart count, with no assumption on
nonedges or reversal of orientations. -/
theorem dartFlagLoad_eq_card_filter (F : V → V → Finset V) (w : V) :
  dartFlagLoad J F w = (univ.filter fun e : J.Dart => w ∈ F e.fst e.snd).card := by
  rw [card_filter, dartFlagLoad]
  exact (sum_dart_ends J (fun a x => if w ∈ F a x then 1 else 0)).symm

/-- If all the darts bearing a label lie above a set `S` of unoriented edges,
their load is at most `2 * S.card`. Opposite flags need not agree. -/
theorem dartFlagLoad_le_two_mul_edge_cover (F : V → V → Finset V) (w : V) (S : Finset J.edgeSet)
    (h : ∀ d : J.Dart, w ∈ F d.fst d.snd → ⟨d.edge, d.edge_mem⟩ ∈ S) :
    dartFlagLoad J F w ≤ 2 * S.card := by
  classical
  let D := univ.filter fun d : J.Dart => w ∈ F d.fst d.snd
  let edge (d : J.Dart) : J.edgeSet := ⟨d.edge, d.edge_mem⟩
  have hD : Set.MapsTo edge (↑D) (↑S) := fun _ hd => h _ (mem_filter.mp hd).2
  rw [dartFlagLoad_eq_card_filter]
  change D.card ≤ _
  calc
    _ = ∑ e ∈ S, (D.filter fun d => edge d = e).card := card_eq_sum_card_fiberwise hD
    _ ≤ ∑ _e ∈ S, 2 := by
      refine sum_le_sum fun e _ => ?_
      rw [← J.dart_edge_fiber_card e e.property]
      refine card_le_card fun d hd => mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact congrArg Subtype.val (mem_filter.mp hd).2
    _ = _ := by simp [Nat.mul_comm]

/-- Neighbor-filter version of the same load for packed-palette interfaces. -/
theorem dartFlagLoad_eq_neighbor_filter (F : V → V → Finset V) (w : V) :
    dartFlagLoad J F w = ∑ a, ((J.neighborFinset a).filter fun x => w ∈ F a x).card := by
  simp only [dartFlagLoad, card_filter]

/-- Actual `J.Dart` version of the intersection mass. -/
theorem dartInterSum_eq_sum_darts (F : V → V → Finset V) :
    dartInterSum J F = ∑ e : J.Dart, ∑ f : J.Dart, (F e.fst e.snd ∩ F f.fst f.snd).card := by
  unfold dartInterSum
  calc
    _ = ∑ e : J.Dart, ∑ b, ∑ y ∈ J.neighborFinset b, (F e.fst e.snd ∩ F b y).card :=
      (sum_dart_ends J (fun a x => ∑ b, ∑ y ∈ J.neighborFinset b, (F a x ∩ F b y).card)).symm
    _ = _ := sum_congr rfl fun e _ =>
      (sum_dart_ends J (fun b y => (F e.fst e.snd ∩ F b y).card)).symm

/-- Double counting `(e,f,w)` by their common label `w` instead of the darts. -/
theorem dartInterSum_eq_sum_load_sq (F : V → V → Finset V) :
    dartInterSum J F = ∑ w, (dartFlagLoad J F w)^2 := by
  calc
    _ = ∑ a, ∑ x ∈ J.neighborFinset a, ∑ w,
          (if w ∈ F a x then 1 else 0) * dartFlagLoad J F w := by
      unfold dartInterSum
      refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
      rw [sum_dart_inter_eq_sum_load]
      simp [ite_mul]
    _ = ∑ w, ∑ a, ∑ x ∈ J.neighborFinset a,
          (if w ∈ F a x then 1 else 0) * dartFlagLoad J F w := by
      rw [sum_comm (f := fun w a => ∑ x ∈ J.neighborFinset a,
        (if w ∈ F a x then 1 else 0) * dartFlagLoad J F w)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [← sum_mul, dartFlagLoad, sq]

/-- Cast form of the finite edge/size/load bound. -/
theorem sum_crossJ_le_real (bag F : V → V → Finset V)
    (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)
    {Δ K L : ℕ} (hdeg : ∀ v, J.degree v ≤ Δ)
    (hsize : ∀ a x, J.Adj a x → (F a x).card ≤ K)
    (hload : ∀ w, dartFlagLoad J F w ≤ L) :
    (∑ A, ∑ B, (crossJ J bag F A B : ℝ)) ≤ (Δ : ℝ)^2 * (2 * (J.edgeFinset.card : ℝ)) * K * L := by
  exact_mod_cast sum_crossJ_le J bag F hbag hdeg hsize hload

/-- Explicit cubic estimate, uniform in the graph and bags. Since labels are
vertices, there are at most `n` terms in the sum of squared loads. Thus this
real corollary does not even need the per-dart palette size bound. -/
theorem sum_crossJ_le_cubic {n : ℕ} (hn : Fintype.card V ≤ n)
    (bag F : V → V → Finset V) (hbag : ∀ A a x, x ∈ bag A a → J.Adj A x ∧ J.Adj a x)
    {A C : ℝ} (hdeg : (J.maxDegree : ℝ) ≤ A * Real.sqrt n)
    (hload : ∀ w, (dartFlagLoad J F w : ℝ) ≤ C * Real.sqrt n) :
    (∑ u, ∑ v, (crossJ J bag F u v : ℝ)) ≤ A^2 * C^2 * (n : ℝ)^3 := by
  have h := sum_crossJ_le_dartInterSum J bag F hbag J.degree_le_maxDegree
  rw [dartInterSum_eq_sum_load_sq] at h
  have hn' : (Fintype.card V : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (J.maxDegree : ℝ)^2 * ∑ w, (dartFlagLoad J F w : ℝ)^2 := by exact_mod_cast h
    _ ≤ (A * Real.sqrt n)^2 * ∑ _w : V, (C * Real.sqrt n)^2 := by gcongr; apply hload
    _ = (A * Real.sqrt n)^2 * ((Fintype.card V : ℝ) * (C * Real.sqrt n)^2) := by simp
    _ ≤ (A * Real.sqrt n)^2 * ((n : ℝ) * (C * Real.sqrt n)^2) := by gcongr
    _ = A^2 * C^2 * n * ((Real.sqrt n)^2)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- Uniformly over all finite hosts of order at most `n`, the cross-arm count
is negligible on the `n³√n` path scale. The threshold depends only on `A,C,ε`. -/
theorem eventually_sum_crossJ_le (A C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {W : Type*} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (bag F : W → W → Finset W),
      Fintype.card W ≤ n → (∀ u a x, x ∈ bag u a → G.Adj u x ∧ G.Adj a x) →
      (G.maxDegree : ℝ) ≤ A * Real.sqrt n →
      (∀ w, (dartFlagLoad G F w : ℝ) ≤ C * Real.sqrt n) →
      (∑ u, ∑ v, (crossJ G bag F u v : ℝ)) ≤ ε * (n : ℝ)^3 * Real.sqrt n := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop, A^2 * C^2 / ε ≤ Real.sqrt n :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hev] with n hn
  intro W _ _ G _ bag F hcard hbag hdeg hload
  calc
    _ ≤ A^2 * C^2 * (n : ℝ)^3 := sum_crossJ_le_cubic G hcard bag F hbag hdeg hload
    _ ≤ (Real.sqrt n * ε) * (n : ℝ)^3 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hn) (by positivity)
    _ = _ := by ring

end Erdos713.Rich
