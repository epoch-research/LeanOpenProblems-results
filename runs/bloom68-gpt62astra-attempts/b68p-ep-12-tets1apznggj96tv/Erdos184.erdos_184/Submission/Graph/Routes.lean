import Submission.Graph.Basic
import Submission.Graph.RoutesLevels

/-!
# Short fresh paths in an edge-expanding part

`full_route` uses the entire allowed part. Until a fresh-edge ball contains more
than half the original part, the expansion lower bound and the deletion budget
force the ball to gain at least `s/2` vertices per step. Two such balls meet.

`bank_route_witnesses` gives a fixed family of at most `|Q|²` subsets, before
the bank, forbidden vertices, used edges, or terminals are specified. Each
path has at most `⌈4*n²/s²⌉ + 2` edges, and can use even forbidden terminals.
-/

namespace CyclePartition.Routes

open Finset

private noncomputable def ball (U : Vertices) (E : Edges) (r i : ℕ) :=
  open scoped Classical in U.filter fun v => Reaches E U r v i

private theorem full_ball_large {Q U Z : Vertices} {R F : Edges} {s : ℝ} {K T r : ℕ}
    (hex : Expands Q R s) (hF : DegreeLE Q F T) (hZ : Z.card ≤ K)
    (hd : (T : ℝ) + K < s/2) (hu : U ⊆ Q) (ha : Q \ Z ⊆ U) (hr : r ∈ U) :
    Q.card < 2 * (ball U (R \ F) r ⌈(Q.card : ℝ) / s⌉₊).card := by
  classical
  let A := ball U (R \ F) r
  have memA {v i} : v ∈ A i ↔ v ∈ U ∧ Reaches (R \ F) U r v i := mem_filter
  have sub (i : ℕ) : A i ⊆ Q := fun _ h => hu (memA.mp h).1
  have nested (i : ℕ) : A i ⊆ A (i+1) := fun _ h => memA.mpr
    ⟨(memA.mp h).1, (memA.mp h).2.weaken (Nat.le_succ _)⟩
  have pos (i : ℕ) : 0 < ((A i).card : ℝ) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨r, memA.mpr ⟨hr, Reaches.refl hr⟩⟩)
  let small := fun i => 2*(A i).card ≤ Q.card
  have down (i) (h : small (i+1)) : small i :=
    (Nat.mul_le_mul_left 2 (card_le_card (nested i))).trans h
  have grow (i : ℕ) (hi : small (i+1)) : ((A i).card : ℝ) + s/2 ≤ (A (i+1)).card := by
    let B := A (i+1) \ A i
    have cost (a : ℕ) (hava : a ∈ A i) :
        (neighbors (Q \ A i) R a).card ≤ T + K + B.card := by
      have h : neighbors (Q \ A i) R a ⊆ (neighbors Q F a ∪ Z) ∪ B := by
        intro b hb
        obtain ⟨hbout, he⟩ := mem_neighbors.mp hb
        obtain ⟨hbQ, hba⟩ := mem_sdiff.mp hbout
        by_cases hz : b ∈ Z
        · exact mem_union_left _ (mem_union_right _ hz)
        by_cases hf : s(a,b) ∈ F
        · exact mem_union_left _ (mem_union_left _ (mem_neighbors.mpr ⟨hbQ, he.1, hf⟩))
        have hbu := ha (mem_sdiff.mpr ⟨hbQ, hz⟩)
        exact mem_union_right _ (mem_sdiff.mpr ⟨memA.mpr ⟨hbu,
          (memA.mp hava).2.snoc ⟨he.1, mem_sdiff.mpr ⟨he.2, hf⟩⟩ hbu⟩, hba⟩)
      calc _ ≤ ((neighbors Q F a ∪ Z) ∪ B).card := card_le_card h
        _ ≤ (neighbors Q F a ∪ Z).card + B.card := card_union_le ..
        _ ≤ T + K + B.card := Nat.add_le_add_right
          ((card_union_le ..).trans (Nat.add_le_add (hF _ (sub i hava)) hZ)) _
    have hcut : (cross (A i) (Q \ A i) R).card ≤ (A i).card * (T + K + B.card) :=
      (card_cross_le_sum disjoint_sdiff R).trans ((A i).sum_le_card_nsmul _ _ cost)
    have hsmall := down i hi
    change 2*(A i).card ≤ Q.card at hsmall
    have hsum := card_sdiff_add_card_eq_card (sub i)
    have hhalf : ((A i).card : ℝ) ≤ (Q \ A i).card := by exact_mod_cast
      (show (A i).card ≤ (Q \ A i).card by omega)
    have he := hex (A i) (sub i)
    rw [min_eq_left hhalf, mul_comm] at he
    have hcut' : ((cross (A i) (Q \ A i) R).card : ℝ) ≤ (A i).card * ((T : ℝ) + K + B.card) :=
      by exact_mod_cast hcut
    have hdeg := (mul_le_mul_iff_right₀ (pos i)).mp (he.trans hcut')
    have hcard : (B.card : ℝ) + (A i).card = (A (i+1)).card := by
      exact_mod_cast card_sdiff_add_card_eq_card (nested i)
    linarith only [hdeg, hcard, hd]
  let k := ⌈(Q.card : ℝ) / s⌉₊
  change Q.card < 2 * (A k).card
  by_contra! hk
  have h := grow_until (a := fun i => ((A i).card : ℝ)) down grow k hk
  have hs : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) K]
  have hceil : (Q.card : ℝ) ≤ k * s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hsmall : 2 * ((A k).card : ℝ) ≤ Q.card := by exact_mod_cast hk
  linarith only [h, pos 0, hceil, hsmall]

/-- The two full balls give a bounded walk in any intermediate allowed set
`Q \ Z ⊆ U ⊆ Q`, including when the terminals agree. -/
theorem full_reaches {Q U Z : Vertices} {R F : Edges} {s : ℝ} {K T x y : ℕ}
    (hex : Expands Q R s) (hF : DegreeLE Q F T) (hZ : Z.card ≤ K)
    (hd : (T : ℝ) + K < s/2) (hu : U ⊆ Q) (ha : Q \ Z ⊆ U) (hxU : x ∈ U) (hyU : y ∈ U) :
    Reaches (R \ F) U x y (2 * ⌈(Q.card : ℝ) / s⌉₊) := by
  classical
  let k := ⌈(Q.card : ℝ) / s⌉₊
  let B := fun r => ball U (R \ F) r k
  have big (r) (hr : r ∈ U) : Q.card < 2*(B r).card := full_ball_large hex hF hZ hd hu ha hr
  have sub (r) : B r ⊆ Q := fun _ h => hu (mem_filter.mp h).1
  have meet : ¬ Disjoint (B x) (B y) := by
    intro h
    have hsum := card_le_card (union_subset (sub x) (sub y))
    rw [card_union_of_disjoint h] at hsum
    have h₁ := big x hxU
    have h₂ := big y hyU
    omega
  obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.mp meet
  have h₁ : Reaches (R \ F) U x z k := (mem_filter.mp hzx).2
  have h₂ : Reaches (R \ F) U y z k := (mem_filter.mp hzy).2
  simpa only [two_mul, k] using h₁.meet h₂

/-- The actual graph on the subtype of allowed vertices. -/
abbrev residual (Q Z : Vertices) (R F : Edges) : SimpleGraph ↥(Q \ Z) :=
  (graph (R \ F)).induce (↑(Q \ Z) : Set ℕ)

/-- Extended diameter is finite and bounded even without a nonemptiness
hypothesis (the ediameter of an empty graph is zero). -/
theorem full_ediam {Q Z : Vertices} {R F : Edges} {s : ℝ} {K T : ℕ}
    (hex : Expands Q R s) (hF : DegreeLE Q F T) (hZ : Z.card ≤ K)
    (hd : (T : ℝ) + K < s/2) :
    (residual Q Z R F).ediam ≤ ((2 * ⌈(Q.card : ℝ) / s⌉₊ : ℕ) : ℕ∞) := by
  apply SimpleGraph.ediam_le_iff.mpr
  intro x y
  obtain ⟨p, hp, hs⟩ := full_reaches hex hF hZ hd sdiff_subset Subset.rfl x.property y.property
  let q : (residual Q Z R F).Walk x y := p.induce (↑(Q \ Z) : Set ℕ) hs
  have hq : q.length = p.length := by
    have h := q.length_support
    change (p.induce (↑(Q \ Z) : Set ℕ) hs).support.length = q.length + 1 at h
    rw [SimpleGraph.Walk.support_induce, List.length_attachWith, p.length_support] at h
    omega
  exact (SimpleGraph.edist_le q).trans (by exact_mod_cast hq.trans_le hp)

/-- In particular, the residual graph is connected whenever its vertex type
is nonempty (as required by mathlib's `SimpleGraph.Connected`). -/
theorem full_connected_diam {Q Z : Vertices} {R F : Edges} {s : ℝ} {K T : ℕ}
    (hex : Expands Q R s) (hF : DegreeLE Q F T) (hZ : Z.card ≤ K)
    (hd : (T : ℝ) + K < s/2) (hn : (Q \ Z).Nonempty) :
    (residual Q Z R F).Connected ∧ (residual Q Z R F).diam ≤ 2 * ⌈(Q.card : ℝ) / s⌉₊ := by
  have h := full_ediam hex hF hZ hd
  have := hn.to_subtype
  exact ⟨SimpleGraph.connected_of_ediam_ne_top (h.trans_lt (ENat.natCast_lt_top _)).ne,
    ENat.toNat_le_of_le_natCast h⟩

/-- Integer diameter bound, with forbidden *internals* only: even `x` and `y`
themselves may belong to `Z`. All edges are fresh. -/
theorem full_route_ceiling {Q Z : Vertices} {R F : Edges} {s : ℝ} {K T x y : ℕ}
    (hex : Expands Q R s) (hF : DegreeLE Q F T) (hZ : Z.card ≤ K)
    (hd : (T : ℝ) + K < s/2) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) :
    ∃ m, IsRoute (R \ F) (Q \ Z) x y m ∧ m.length + 1 ≤ 2 * ⌈(Q.card : ℝ) / s⌉₊ := by
  classical
  let U := insert x (insert y (Q \ Z))
  have hu : U ⊆ Q := insert_subset hx (insert_subset hy sdiff_subset)
  have ha : Q \ Z ⊆ U := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have hxU : x ∈ U := mem_insert_self ..
  have hyU : y ∈ U := mem_insert_of_mem (mem_insert_self ..)
  exact (full_reaches hex hF hZ hd hu ha hxU hyU).route hne

/-- Full-expander router, in real units: the edge length is at most `4*|Q|/s`.
In particular the residual on `Q \\ Z` is connected on its allowed vertices. -/
theorem full_route {Q Z : Vertices} {R F : Edges} {s : ℝ} {K T x y : ℕ}
    (hex : Expands Q R s) (hF : DegreeLE Q F T) (hZ : Z.card ≤ K)
    (hd : (T : ℝ) + K < s/2) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) :
    ∃ m, IsRoute (R \ F) (Q \ Z) x y m ∧ (m.length : ℝ) + 1 ≤ 4 * Q.card / s := by
  obtain ⟨m, hm, hl⟩ := full_route_ceiling hex hF hZ hd hx hy hne
  have hs : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) K]
  have hQ := (one_lt_card.mpr ⟨x, hx, y, hy, hne⟩ : 1 < Q.card)
  have hsn := (min_degree hex hQ hx).trans (Nat.cast_le.mpr (card_le_card (neighbors_subset Q R x)))
  have hr : 1 ≤ (Q.card : ℝ) / s := (le_div_iff₀ hs).mpr (by simpa using hsn)
  have hceil := Nat.ceil_lt_add_one (a := (Q.card : ℝ) / s) (by positivity)
  have hl' : (m.length : ℝ) + 1 ≤ 2 * (⌈(Q.card : ℝ) / s⌉₊ : ℝ) := by exact_mod_cast hl
  refine ⟨m, hm, ?_⟩
  rw [mul_div_assoc]
  linarith

/-- A bank meets every member of the fixed witness family to depth `D`. -/
def Hits (W : Finset Vertices) (B : Vertices) (D : ℝ) : Prop :=
  ∀ A ∈ W, D ≤ ((A ∩ B).card : ℝ)

private theorem clean_choice {Q A B Z : Vertices} {F : Edges} {T x z : ℕ} {D : ℝ}
    (hA : A ⊆ Q) (hHit : D ≤ ((A ∩ B).card : ℝ)) (hF : DegreeLE Q F T)
    (hd : 2 * (T:ℝ) + Z.card < D) (hx : x ∈ Q) (hz : z ∈ Q) :
    ∃ w ∈ A, w ∈ (Q ∩ B) \ Z ∧ w ∉ neighbors Q F x ∧ w ∉ neighbors Q F z := by
  let bad := (neighbors Q F x ∪ neighbors Q F z) ∪ Z
  have hb : bad.card ≤ 2*T + Z.card := by
    have h₁ := card_union_le (neighbors Q F x) (neighbors Q F z)
    have h₂ := card_union_le (neighbors Q F x ∪ neighbors Q F z) Z
    have h₃ := hF x hx
    have h₄ := hF z hz
    dsimp only [bad]
    omega
  have hb' : (bad.card : ℝ) ≤ 2*(T:ℝ) + Z.card := by exact_mod_cast hb
  obtain ⟨w, hw, hwbad⟩ := exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (hb'.trans_lt (hd.trans_le hHit)))
  obtain ⟨hwA, hwB⟩ := mem_inter.mp hw
  simp only [bad, mem_union, not_or] at hwbad
  exact ⟨w, hwA, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hA hwA, hwB⟩, hwbad.2⟩, hwbad.1⟩

private theorem fresh_adj {Q : Vertices} {R F : Edges} {v w : ℕ} (hw : w ∈ Q)
    (he : (graph R).Adj v w) (hf : w ∉ neighbors Q F v) : (graph (R \ F)).Adj v w :=
  ⟨he.1, mem_sdiff.mpr ⟨he.2, fun h => hf (mem_neighbors.mpr ⟨hw, he.1, h⟩)⟩⟩

/-- Descend fixed levels at `x`, also using the neighbourhood of `y` for the
last edge. Charging used neighbours at both `x` and the current vertex allows
for the case of a spent edge `xy`. The terminals need not be in the bank. -/
theorem RootLevels.route {Q B Z : Vertices} {R F : Edges} {x y k T : ℕ} {d D : ℝ}
    (L : RootLevels Q R x k d) (hits : ∀ z ∈ Q, D ≤ ((L.lower z ∩ B).card : ℝ))
    (hitY : D ≤ ((neighbors Q R y ∩ B).card : ℝ)) (hF : DegreeLE Q F T)
    (hd : 2*(T:ℝ) + Z.card < D) (hx : x ∈ Q) (hy : y ∈ Q) (hne : x ≠ y) :
    ∃ m, IsRoute (R \ F) ((Q ∩ B) \ Z) x y m ∧ m.length + 1 ≤ k + 2 := by
  let I := (Q ∩ B) \ Z
  let U := insert x (insert y I)
  have subQ : I ⊆ Q := sdiff_subset.trans inter_subset_left
  have subU : I ⊆ U := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have hxU : x ∈ U := mem_insert_self ..
  have hyU : y ∈ U := mem_insert_of_mem (mem_insert_self ..)
  have base (z) (hz : z ∈ I) (hr : L.rank z = 0) (hf : z ∉ neighbors Q F x) :
      Reaches (R \ F) U x z 1 := by
    rcases L.base z (subQ hz) hr with rfl | he
    · exact Reaches.refl hxU
    · exact (Reaches.refl (k := 0) hxU).snoc (fresh_adj (subQ hz) he hf) (subU hz)
  have reach (i : ℕ) : ∀ z ∈ I, L.rank z ≤ i → z ∉ neighbors Q F x →
      Reaches (R \ F) U x z (i+1) := by
    induction i with
    | zero => exact fun z hz hr hf => base z hz (Nat.le_zero.mp hr) hf
    | succ i ih =>
      intro z hz hr hf
      by_cases hzero : L.rank z = 0
      · exact (base z hz hzero hf).weaken (by omega)
      have hzQ := subQ hz
      obtain ⟨w, hw, hwI, hwx, hwz⟩ := clean_choice (L.sub z hzQ) (hits z hzQ) hF hd hx hzQ
      obtain ⟨he, hlt⟩ := L.descent z hzQ hzero w hw
      exact (ih w hwI (by omega) hwx).snoc (fresh_adj (subQ hwI) he hwz).symm (subU hz)
  obtain ⟨w, hw, hwI, hwx, hwy⟩ := clean_choice (neighbors_subset Q R y) hitY hF hd hx hy
  have h := reach k w hwI (L.bound _ (subQ hwI)) hwx
  exact (h.snoc (fresh_adj (subQ hwI) (mem_neighbors.mp hw).2 hwy).symm hyU).route hne

/-- Reusable guarantee for a fixed family of bank witnesses. Bank, forbidden
vertices and used graph are all arbitrary *after* the witnesses are fixed. -/
def BankRouter (Q : Vertices) (R : Edges) (W : Finset Vertices) (L : ℕ) : Prop :=
  ∀ (B Z : Vertices) (F : Edges) (D : ℝ) (T : ℕ), Hits W B D → DegreeLE Q F T →
    2*(T:ℝ) + Z.card < D → ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
    ∃ m, IsRoute (R \ F) ((Q ∩ B) \ Z) x y m ∧ m.length + 1 ≤ L

/-- CFS good-bank routing. The fixed family has **at most `|Q|²`** sets,
so at most `n²` even without the factor two. The path length is in edges,
at most `⌈4*n²/s²⌉ + 2` (and hence less than `4*n²/s² + 3`). No simplicity
or ambient-support assumptions on `R,F` are necessary. -/
theorem bank_route_witnesses {Q : Vertices} {R : Edges} {s : ℝ} {n : ℕ}
    (hex : Expands Q R s) (hs : 0 < s) (hQn : Q.card ≤ n) :
    ∃ W : Finset Vertices, W.card ≤ Q.card^2 ∧
      (∀ A ∈ W, A ⊆ Q ∧ s^2/(2*n) ≤ A.card) ∧ BankRouter Q R W (⌈4*(n:ℝ)^2/s^2⌉₊ + 2) := by
  classical
  by_cases hQ : 2 ≤ Q.card
  · let C := fun (v : Q) => Classical.choice (cfs_levels hex hs hQ hQn v.property)
    let f := fun p : Q × Q => (C p.1).lower p.2
    let W := (univ : Finset (Q × Q)).image f
    have hw (v : Q) {z : ℕ} (hz : z ∈ Q) : (C v).lower z ∈ W :=
      mem_image.mpr ⟨(v, ⟨z, hz⟩), mem_univ _, rfl⟩
    refine ⟨W, ?_, ?_, ?_⟩
    · calc W.card ≤ (univ : Finset (Q × Q)).card := card_image_le
        _ = _ := by simp [sq]
    · intro A hA
      obtain ⟨⟨v,z⟩, _, rfl⟩ := mem_image.mp hA
      exact ⟨(C v).sub z z.property, (C v).size z z.property⟩
    · intro B Z F D T hhit hF hd x hx y hy hne
      let X : Q := ⟨x,hx⟩
      let Y : Q := ⟨y,hy⟩
      have hY := hhit _ (hw Y hy)
      rw [show y = Y.val from rfl, (C Y).root] at hY
      exact (C X).route (fun z hz => hhit _ (hw X hz)) hY hF hd hx hy hne
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro _ _ _ _ _ _ _ _ x hx y hy hne
    exact (hQ (one_lt_card.mpr ⟨x,hx,y,hy,hne⟩)).elim

end CyclePartition.Routes
