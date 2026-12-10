import Submission.Wire713.CoreReady

/-! # Seven oriented stars with mutually rich leaves

We count ordered conflicting pairs inside rows of a cut. Equality is included as a
conflict, so avoiding conflicts simultaneously enforces injectivity. The diagonal
cost is just the number of incidences. Cauchy–Schwarz gives a sparse row even after
restricting to half of the seed row and deleting the previously used centers.
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace Wire713.Clean
namespace StarCore

variable {V : Type*}

private def row (G : SimpleGraph V) (W : Finset V) (x : V) : Finset V :=
  W.filter (G.Adj x)

private def pair (G : SimpleGraph V) (U : Finset V) (y z : V) : ℕ :=
  (U.filter (fun x => G.Adj x y ∧ G.Adj x z)).card

private lemma row_eq [Fintype V] (G : SimpleGraph V) (W : Finset V) (x : V) :
    row G W x = G.neighborFinset x ∩ W := by
  ext; simp [row, and_comm]

private lemma pair_eq [Fintype V] (G : SimpleGraph V) (A : Finset V) (y z : V) :
    pair G A y z = ((A ∩ G.neighborFinset y) ∩ G.neighborFinset z).card := by
  unfold pair
  congr 1
  ext; simp [G.adj_comm]

private def conflict (G : SimpleGraph V) (A : Finset V) (M : ℕ) (y z : V) : Prop :=
  y = z ∨ pair G A y z < M

private lemma conflict_comm (G : SimpleGraph V) (A : Finset V) (M : ℕ) (y z : V) :
    conflict G A M y z ↔ conflict G A M z y := by
  simp only [conflict, pair, and_comm, eq_comm]

private def partnersIn (P : V → V → Prop) (Z : Finset V) (y : V) : Finset V :=
  Z.filter (P y)

private def mass (P : V → V → Prop) (Z : Finset V) : ℕ :=
  ∑ y ∈ Z, (partnersIn P Z y).card

private lemma row_sum_swap (G : SimpleGraph V) (U W : Finset V) :
    ∑ x ∈ U, (row G W x).card = ∑ y ∈ W, (row G U y).card := by
  simp only [row, card_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

/-- Interchange the center sum with the two leaf sums. -/
private lemma mass_rows (G : SimpleGraph V) (P : V → V → Prop) (U W : Finset V) :
    ∑ x ∈ U, mass P (row G W x) =
      ∑ y ∈ W, ∑ z ∈ W, if P y z then pair G U y z else 0 := by
  classical
  calc
    _ = ∑ x ∈ U, ∑ y ∈ W, ∑ z ∈ W,
          if G.Adj x y ∧ G.Adj x z ∧ P y z then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      simp only [mass, partnersIn, row, card_filter, sum_filter]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : G.Adj x y <;> simp only [hy, true_and, false_and, if_true, if_false,
        sum_const_zero]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : G.Adj x z <;> simp [hz]
    _ = ∑ y ∈ W, ∑ z ∈ W, ∑ x ∈ U,
          if G.Adj x y ∧ G.Adj x z ∧ P y z then 1 else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      by_cases h : P y z <;> simp only [h, pair, card_filter, and_true, and_false, if_true,
        if_false, sum_const_zero]

/-- Off the diagonal a conflicting pair pays at most `M`, even with all centers
available. On the diagonal the total cost is precisely the incidence count. -/
private lemma count_conflicts (G : SimpleGraph V) (A U W : Finset V) (M : ℕ)
    (hU : U ⊆ A) :
    ∑ x ∈ U, mass (conflict G A M) (row G W x) ≤
      M * W.card ^ 2 + ∑ x ∈ U, (row G W x).card := by
  classical
  rw [mass_rows, row_sum_swap]
  calc
    _ ≤ ∑ y ∈ W, ∑ z ∈ W, (M + if y = z then (row G U y).card else 0) := by
      refine sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
      by_cases e : y = z
      · subst z
        have he : pair G U y y = (row G U y).card := by
          simp [pair, row, G.adj_comm]
        simp [conflict, he]
      · by_cases h : pair G A y z < M
        · have hle : pair G U y z ≤ pair G A y z :=
            card_le_card (filter_subset_filter _ hU)
          simp [conflict, e, h, hle.trans h.le]
        · simp [conflict, e, h]
    _ = _ := by
      simp [sum_add_distrib, pow_two, mul_comm, mul_left_comm]

/-- Integral arithmetic for the sparse-row pigeonhole. `E` counts incidences,
`Q` squared row sizes, `T` conflicts, and `Y` is the restricted leaf shore. -/
private lemma density_arith {N D M Y E Q T : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hY : D ≤ 2*Y) (hbig : 1000000 * (M+1) * N ≤ D^2)
    (hE : D*Y ≤ 2*E) (hCS : E^2 ≤ N*Q) (hT : T ≤ M*Y^2+E) :
    10000*T < Q := by
  have hYpos : 0 < Y := by omega
  have h1 : 20000 * N ≤ E := by
    nlinarith only [Nat.mul_le_mul_left D hY, hE, hbig, Nat.zero_le (M*N)]
  have hlin : 20000*E ≤ Q := by
    apply Nat.le_of_mul_le_mul_left (c := N) _ hN
    nlinarith only [Nat.mul_le_mul_right E h1, hCS]
  have hquad : 20000*(M*Y^2) < Q := by
    apply Nat.lt_of_mul_lt_mul_left (a := N)
    have hp : 0 < N*Y^2 := Nat.mul_pos hN (pow_pos hYpos _)
    nlinarith only [hp, Nat.mul_le_mul_right (Y^2) hbig, Nat.pow_le_pow_left hE 2,
      hCS, Nat.zero_le (N*M*Y^2)]
  omega

/-- Pigeonhole a row of positive size and conflict density less than `1/10000`. -/
private lemma sparse_row [Fintype V] (G : SimpleGraph V) (A U W : Finset V) (D M : ℕ)
    (hU : U ⊆ A) (hD : 0 < D) (hW : D ≤ 2 * W.card)
    (hdeg : ∀ y ∈ W, D ≤ 2 * (row G U y).card)
    (hbig : 1000000 * (M+1) * Fintype.card V ≤ D^2) :
    ∃ x ∈ U, 10000 * mass (conflict G A M) (row G W x) < (row G W x).card^2 := by
  classical
  have hN : 0 < Fintype.card V := by have := card_le_univ W; omega
  have hE : D * W.card ≤ 2 * ∑ x ∈ U, (row G W x).card := by
    rw [row_sum_swap, mul_sum]
    simpa [mul_comm] using sum_le_sum hdeg
  have hCS : (∑ x ∈ U, (row G W x).card)^2 ≤
      Fintype.card V * ∑ x ∈ U, (row G W x).card^2 :=
    sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_right _ (card_le_univ U))
  have h := density_arith hN hD hW hbig hE hCS (count_conflicts G A U W M hU)
  rw [mul_sum] at h
  exact exists_lt_of_sum_lt h

private def good (P : V → V → Prop) (Z : Finset V) : Finset V :=
  Z.filter fun y => 100 * (partnersIn P Z y).card ≤ Z.card

private def pool (P : V → V → Prop) (Z S : Finset V) : Finset V :=
  good P Z \ S.biUnion (partnersIn P Z)

private lemma mem_pool (P : V → V → Prop) (Z S : Finset V) (v : V) :
    v ∈ pool P Z S ↔ v ∈ good P Z ∧ ∀ y ∈ S, ¬ P y v := by
  classical
  constructor
  · intro hv
    obtain ⟨hg, ht⟩ := mem_sdiff.mp hv
    refine ⟨hg, fun y hy hp => ht (mem_biUnion.mpr ⟨y, hy, ?_⟩)⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hg).1, hp⟩
  · rintro ⟨hg, ht⟩
    refine mem_sdiff.mpr ⟨hg, ?_⟩
    intro h
    obtain ⟨y, hy, hv⟩ := mem_biUnion.mp h
    exact ht y hy (mem_filter.mp hv).2

/-- Delete high-conflict-degree vertices, then the conflicting partners of at
most 42 already chosen low-degree vertices. At least half the row survives. -/
private lemma pool_large (P : V → V → Prop) (Z S : Finset V)
    (hs : 10000 * mass P Z < Z.card^2) (hS : S ⊆ good P Z) (hn : S.card ≤ 42) :
    Z.card ≤ 2 * (pool P Z S).card := by
  classical
  have hpos : 0 < Z.card := by
    by_cases h : Z.card = 0
    · simp [h] at hs
    · omega
  let H := Z \ good P Z
  have hweight : H.card * Z.card ≤ 100 * mass P Z := by
    calc
      _ = ∑ _ ∈ H, Z.card := by simp
      _ ≤ ∑ y ∈ H, 100 * (partnersIn P Z y).card := by
        refine sum_le_sum fun y hy => ?_
        have ht := mem_sdiff.mp hy
        exact le_of_not_ge fun h => ht.2 (mem_filter.mpr ⟨ht.1, h⟩)
      _ ≤ 100 * mass P Z := by
        rw [mass, mul_sum]
        exact sum_le_sum_of_subset sdiff_subset
  have hH : 100*H.card ≤ Z.card := by
    apply Nat.le_of_mul_le_mul_left (c := Z.card) _ hpos
    nlinarith only [Nat.mul_le_mul_left 100 hweight, hs]
  let R := S.biUnion (partnersIn P Z)
  have hR : 100*R.card ≤ 42*Z.card := by
    calc
      _ ≤ 100 * ∑ y ∈ S, (partnersIn P Z y).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = _ := mul_sum _ _ _
      _ ≤ ∑ _ ∈ S, Z.card := sum_le_sum fun y hy => (mem_filter.mp (hS hy)).2
      _ ≤ 42*Z.card := by simpa using Nat.mul_le_mul_right Z.card hn
  have splitZ : H.card + (good P Z).card = Z.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have splitG : (good P Z).card ≤ (pool P Z S).card + R.card := card_le_card_sdiff_add_card
  omega

/-- Abstract greedy construction with a unary requirement and a symmetric
pairwise requirement. This is used once for the leaves and once for the stars. -/
private lemma greedy {α : Type*} (p : α → Prop) (q : α → α → Prop)
    (sym : ∀ x y, q x y → q y x) (k : ℕ)
    (step : ∀ n < k, ∀ f : Fin n → α, (∀ i, p (f i)) →
      (∀ i j, i ≠ j → q (f i) (f j)) → ∃ x, p x ∧ ∀ j, q x (f j)) :
    ∃ f : Fin k → α, (∀ i, p (f i)) ∧ (∀ i j, i ≠ j → q (f i) (f j)) := by
  suffices h : ∀ n ≤ k, ∃ f : Fin n → α, (∀ i, p (f i)) ∧
        (∀ i j, i ≠ j → q (f i) (f j)) from h k le_rfl
  intro n
  induction n with
  | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨f, hp, hq⟩ := ih (by omega)
    obtain ⟨x, hx, hr⟩ := step n (by omega) f hp hq
    refine ⟨Fin.cons x f, Fin.forall_fin_succ.mpr ⟨hx, hp⟩, ?_⟩
    refine Fin.forall_fin_succ.mpr ⟨Fin.forall_fin_succ.mpr ⟨fun h => (h rfl).elim,
      fun j _ => hr j⟩, fun i => Fin.forall_fin_succ.mpr ⟨fun _ => sym _ _ (hr i), ?_⟩⟩
    exact fun j hij => hq i j (fun e => hij (congrArg Fin.succ e))

private lemma six_in_row (P : V → V → Prop) (sym : ∀ x y, P x y ↔ P y x)
    (Z : Finset V) (hs : 10000 * mass P Z < Z.card^2) :
    ∃ f : Fin 6 → V, (∀ i, f i ∈ Z) ∧ (∀ i j, i ≠ j → ¬ P (f i) (f j)) := by
  classical
  have hpos : 0 < Z.card := by
    by_cases h : Z.card = 0
    · simp [h] at hs
    · omega
  have pick := greedy (fun y => y ∈ good P Z) (fun x y => ¬ P x y)
    (fun x y => mt (sym x y).2) 6
  obtain ⟨f, hg, hq⟩ := pick (by
    intro n hn f hg _
    let S := univ.image f
    have hS : S ⊆ good P Z := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      exact hg i
    have hnS : S.card ≤ 42 := (card_image_le.trans (by simpa using hn.le)).trans (by decide : 6 ≤ 42)
    have hl := pool_large P Z S hs hS hnS
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (pool P Z S).card)
    obtain ⟨hgood, hother⟩ := (mem_pool P Z S y).mp hy
    exact ⟨y, hgood, fun j => mt (sym y (f j)).1 (hother _ (mem_image_of_mem _ (mem_univ j)))⟩)
  exact ⟨f, fun i => (mem_filter.mp (hg i)).1, hq⟩

/-- Extract the seven disjoint stars from a large, sparse seed row. -/
private lemma from_seed [Fintype V] (G : SimpleGraph V) (A B Z : Finset V) (r D : ℕ)
    (hZB : Z ⊆ B) (hDZ : D ≤ Z.card) (hD : 14 ≤ D)
    (hseed : 10000 * mass (conflict G A (100+20*r)) Z < Z.card^2)
    (hdeg : ∀ y ∈ B, D ≤ (row G A y).card)
    (hbig : 1000000 * (100+20*r+1) * Fintype.card V ≤ D^2) : Stars G A B r := by
  classical
  let M := 100+20*r
  let P := conflict G A M
  have sym := conflict_comm G A M
  let valid : (V × (Fin 6 → V)) → Prop := fun s =>
    s.1 ∈ A ∧ (∀ j, s.2 j ∈ good P Z ∧ G.Adj s.1 (s.2 j)) ∧
      ∀ i j, i ≠ j → ¬ P (s.2 i) (s.2 j)
  let compat : (V × (Fin 6 → V)) → (V × (Fin 6 → V)) → Prop := fun s t =>
    s.1 ≠ t.1 ∧ ∀ i j, ¬ P (s.2 i) (t.2 j)
  have hsym : ∀ s t, compat s t → compat t s :=
    fun s t h => ⟨h.1.symm, fun i j => mt (sym _ _).2 (h.2 j i)⟩
  obtain ⟨s, hv, hc⟩ := greedy valid compat hsym 7 (by
    intro n hn f hf _
    let leaves : Fin n × Fin 6 → V := fun ij => (f ij.1).2 ij.2
    let S := univ.image leaves
    let centers : Fin n → V := fun i => (f i).1
    let T := univ.image centers
    have hnT : T.card ≤ 7 := by
      calc
        _ ≤ (univ : Finset (Fin n)).card := card_image_le
        _ ≤ 7 := by simpa using hn.le
    have hnS : S.card ≤ 42 := by
      calc
        _ ≤ (univ : Finset (Fin n × Fin 6)).card := card_image_le
        _ ≤ 42 := by simp; omega
    have hS : S ⊆ good P Z := by
      intro y hy
      obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hy
      exact ((hf i).2.1 j).1
    let W := pool P Z S
    have hW : D ≤ 2*W.card := hDZ.trans (pool_large P Z S hseed hS hnS)
    have hWZ : W ⊆ Z := sdiff_subset.trans (filter_subset _ _)
    have hcut : ∀ y ∈ W, D ≤ 2*(row G (A \ T) y).card := by
      intro y hy
      have h := hdeg y (hZB (hWZ hy))
      have he : row G (A \ T) y = row G A y \ T := by ext; simp [row, and_right_comm]
      rw [he]
      have hle : (row G A y).card ≤ (row G A y \ T).card + T.card := card_le_card_sdiff_add_card
      omega
    obtain ⟨x, hx, hdense⟩ := sparse_row G A (A \ T) W D M sdiff_subset (by omega) hW hcut hbig
    obtain ⟨g, hg, hin⟩ := six_in_row P sym (row G W x) hdense
    have hmem : ∀ j, g j ∈ W := fun j => (mem_filter.mp (hg j)).1
    have hav : ∀ j, g j ∈ good P Z ∧ ∀ u ∈ S, ¬ P u (g j) :=
      fun j => (mem_pool P Z S _).mp (hmem j)
    refine ⟨(x, g), ⟨(mem_sdiff.mp hx).1, fun j => ⟨(hav j).1, (mem_filter.mp (hg j)).2⟩,
      hin⟩, fun i => ⟨?_, ?_⟩⟩
    · intro e
      exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i, mem_univ i, e.symm⟩)
    · intro j k
      exact mt (sym _ _).1 ((hav j).2 _ (mem_image_of_mem leaves (mem_univ (i,k)))))
  let l : Fin 7 × Fin 6 → V := fun p => (s p.1).2 p.2
  have clear : ∀ p q, p ≠ q → ¬ P (l p) (l q) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    by_cases e : i = j
    · subst j
      exact (hv i).2.2 a b (fun e' => h (Prod.ext rfl e'))
    · exact (hc i j e).2 a b
  refine ⟨⟨fun i => (s i).1, ?_⟩, ⟨l, ?_⟩, fun i => (hv i).1, ?_, ?_⟩
  · intro i j e
    by_contra h
    exact (hc i j h).1 e
  · intro p q e
    by_contra h
    exact clear p q h (Or.inl e)
  · intro p
    have hm := (hv p.1).2.1 p.2
    exact ⟨hZB (mem_filter.mp hm.1).1, hm.2⟩
  · intro p q h
    change 100+20*r ≤ ((A ∩ G.neighborFinset (l p)) ∩ G.neighborFinset (l q)).card
    rw [← pair_eq]
    exact le_of_not_gt fun hlt => clear p q h (Or.inr hlt)

end StarCore

open StarCore in
/-- A uniform oriented minimum-degree criterion for seven stars with six mutually
rich leaves per star (and richness also between different stars). -/
theorem stars_of_min_degree : ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) (r D : ℕ),
      A.Nonempty → Disjoint A B →
      (∀ x∈A, D ≤ ((G.neighborFinset x) ∩ B).card) →
      (∀ y∈B, D ≤ ((G.neighborFinset y) ∩ A).card) →
      C * (r+1) * Fintype.card V ≤ D^2 → Stars G A B r := by
  classical
  refine ⟨101000000, by decide, ?_⟩
  intro V _ G A B r D hA _hAB hdegA hdegB hbound
  obtain ⟨a, ha⟩ := hA
  have hN : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  have hbig : 1000000 * (100+20*r+1) * Fintype.card V ≤ D^2 :=
    (Nat.mul_le_mul_right _ (by omega : 1000000*(100+20*r+1) ≤ 101000000*(r+1))).trans hbound
  have hD : 14 ≤ D := by
    have hmin := Nat.le_mul_of_pos_right (101000000*(r+1)) hN
    by_contra! h
    have := Nat.pow_le_pow_left h.le 2
    omega
  have hleft : ∀ x ∈ A, D ≤ (row G B x).card := by simpa only [row_eq] using hdegA
  have hright : ∀ y ∈ B, D ≤ (row G A y).card := by simpa only [row_eq] using hdegB
  have hDB := (hleft a ha).trans (card_le_card (filter_subset _ _))
  obtain ⟨x, hx, hseed⟩ := sparse_row G A A B D (100+20*r) Subset.rfl (by omega)
    (by omega) (fun y hy => by have := hright y hy; omega) hbig
  exact from_seed G A B (row G B x) r D (filter_subset _ _) (hleft x hx) hD hseed hright hbig

end Wire713.Clean
