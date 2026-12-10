import Submission.PathCountingRootExchange

/-!
# The heavy-short-path estimate

Finite integer constants replace the epsilon notation. The proof localizes
at the second vertex, separates the two endpoint roles by finite averaging,
prunes the final-vertex degrees, samples roots with path weights, and applies
the two-sided last-edge certificate and the parity-independent root exchange.
-/

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

namespace OrderedPath

variable {V : Type*} {G : SimpleGraph V} {j : ℕ}

def second (p : OrderedPath G (j + 1)) : V := p ⟨1, by omega⟩

def tail (p : OrderedPath G (j + 1)) : OrderedPath G j :=
  ⟨fun i => p i.succ, p.injective.comp (Fin.succ_injective _),
    fun i => by simpa only [Fin.castSucc_succ] using p.adj i.succ⟩

@[simp] theorem tail_apply (p : OrderedPath G (j + 1)) (i : Fin (j + 1)) :
    p.tail i = p i.succ := rfl

@[simp] theorem first_tail (p : OrderedPath G (j + 1)) : p.tail.first = p.second := rfl

@[simp] theorem last_tail (p : OrderedPath G (j + 1)) : p.tail.last = p.last := rfl

theorem first_adj_second (p : OrderedPath G (j + 1)) : G.Adj p.first p.second :=
  p.adj ⟨0, by omega⟩

theorem first_ne_last (p : OrderedPath G j) (hj : 0 < j) : p.first ≠ p.last := by
  intro hh
  have hh' := congrArg Fin.val (p.injective hh)
  dsimp [first, last] at hh'
  omega

theorem second_ne_last (p : OrderedPath G (j + 1)) (hj : 0 < j) : p.second ≠ p.last :=
  p.tail.first_ne_last hj

theorem tail_eq_segment (p : OrderedPath G (j + 1)) :
    p.tail = p.segment 1 j (by omega) := by
  ext i
  apply congrArg p
  apply Fin.ext
  simp [Nat.add_comm]

theorem init_eq_segment (p : OrderedPath G (j + 1)) :
    p.init = p.segment 0 j (by omega) := by
  ext i
  apply congrArg p
  apply Fin.ext
  simp

theorem first_tail_injective :
    Function.Injective (fun p : OrderedPath G (j + 1) => (p.first, p.tail)) := by
  intro p q hh
  apply ext
  intro i
  induction i using Fin.cases with
  | zero => exact congrArg Prod.fst hh
  | succ i => exact congrArg (fun r : OrderedPath G j => r i) (congrArg Prod.snd hh)

end OrderedPath

/-- A proper-prefix fibre bound, in the form consumed by last-edge pruning. -/
theorem ProperSegmentBound.init_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j D : ℕ} {P : Finset (OrderedPath G (j + 1))}
    (hP : ProperSegmentBound G P D) (hj : 0 < j) (x z : V) :
    ((P.image OrderedPath.init).filter (fun q => q.first = x ∧ q.last = z)).card ≤ D := by
  simpa only [← OrderedPath.init_eq_segment] using hP 0 j (by omega) hj (by omega) x z

/-- Localization at a second vertex costs at most `D` paths per endpoint pair,
because the remaining suffix is a proper light path. -/
theorem localized_endpoint_fibre_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j D : ℕ} (hj : 0 < j)
    (P Q : Finset (OrderedPath G (j + 1))) (hQP : Q ⊆ P)
    (hP : ProperSegmentBound G P D) (w : V) (hw : ∀ p ∈ Q, p.second = w)
    (x y : V) : (Q.filter (fun p => p.first = x ∧ p.last = y)).card ≤ D := by
  classical
  have hb := hP 1 j (by omega) hj (by omega) w y
  rw [show (fun p : OrderedPath G (j + 1) => p.segment 1 j (by omega)) =
      OrderedPath.tail from funext (fun p => p.tail_eq_segment.symm)] at hb
  apply le_trans (Finset.card_le_card_of_injOn OrderedPath.tail ?_ ?_) hb
  · intro p hp
    rcases mem_filter.mp hp with ⟨hp, hx, hy⟩
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hQP hp), by simpa using hw p hp, by simpa using hy⟩
  · intro p hp p' hp' hh
    apply OrderedPath.first_tail_injective
    exact Prod.ext ((mem_filter.mp hp).2.1.trans (mem_filter.mp hp').2.1.symm) hh

/-- Scaled finite pigeonhole principle, without floors or division. -/
theorem exists_large_fibre_scaled {A B : Type*} [DecidableEq A] [DecidableEq B]
    (P : Finset A) (T : Finset B) (f : A → B) (q a : ℕ)
    (hmap : ∀ p ∈ P, f p ∈ T) (hmass : T.card * a < q * P.card) :
    ∃ b ∈ T, a < q * (P.filter (fun p => f p = b)).card := by
  have heq := Finset.card_eq_sum_card_fiberwise (f := f) hmap
  apply Finset.exists_lt_of_sum_lt
  simpa only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← heq] using hmass

/-- Expanding selected endpoint pairs retains at least the prescribed number
of paths per pair. All of the global admissible paths may be retained. -/
theorem card_restrict_ge_mul_of_fibres {A B : Type*} [DecidableEq A] [DecidableEq B]
    (P : Finset A) (T : Finset B) (f : A → B) (M : ℕ)
    (h : ∀ b ∈ T, M ≤ (P.filter (fun p => f p = b)).card) :
    T.card * M ≤ (P.filter (fun p => f p ∈ T)).card := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter]
  calc
    T.card * M = ∑ _b ∈ T, M := by simp
    _ ≤ _ := Finset.sum_le_sum h

/-- Delete low-degree final endpoints, without deleting any initial endpoint.
The removed edge count is controlled after multiplying by the density scale. -/
theorem endpoint_pruning {V : Type*} [DecidableEq V]
    (X Y : Finset V) (E : Finset (V × V)) (q Δ : ℕ)
    (hE : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ Y) :
    ∃ Y' ⊆ Y,
      (∀ y ∈ Y', Δ ≤ q * (X.filter (fun x => (x, y) ∈ E)).card) ∧
      q * (E.filter (fun e => e.2 ∉ Y')).card ≤ Δ * Y.card := by
  classical
  let Y' := Y.filter (fun y => Δ ≤ q * (X.filter (fun x => (x, y) ∈ E)).card)
  refine ⟨Y', filter_subset _ _, fun y hy => (mem_filter.mp hy).2, ?_⟩
  let E' := E.filter (fun e => e.2 ∉ Y')
  have hmap : ∀ e ∈ E', e.2 ∈ Y := fun e he => (hE e (mem_filter.mp he).1).2
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hmap, Finset.mul_sum]
  calc
    (∑ y ∈ Y, q * (E'.filter (fun e => e.2 = y)).card) ≤ ∑ _y ∈ Y, Δ := by
      apply Finset.sum_le_sum
      intro y hy
      by_cases hy' : y ∈ Y'
      · have he : E'.filter (fun e => e.2 = y) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          rcases mem_filter.mp he with ⟨he, hh⟩
          exact (mem_filter.mp he).2 (hh ▸ hy')
        simp [he]
      · have hsmall : q * (X.filter (fun x => (x, y) ∈ E)).card ≤ Δ := by
          have hh : ¬ Δ ≤ q * (X.filter (fun x => (x, y) ∈ E)).card := by
            exact fun hh => hy' (mem_filter.mpr ⟨hy, hh⟩)
          omega
        apply le_trans (Nat.mul_le_mul_left q (Finset.card_le_card_of_injOn Prod.fst ?_ ?_)) hsmall
        · intro e he
          rcases mem_filter.mp he with ⟨he, hey⟩
          have heE := (mem_filter.mp he).1
          exact mem_filter.mpr ⟨(hE e heE).1, by simpa [← hey] using heE⟩
        · intro e he e' he' hh
          exact Prod.ext hh ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm)
    _ = Δ * Y.card := by simp [mul_comm]

/-- Heavy membership concerns the complete global endpoint fibre. -/
noncomputable def heavyPaths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {j : ℕ} (P : Finset (OrderedPath G j)) (M : ℕ) :
    Finset (OrderedPath G j) :=
  P.filter (fun p => M ≤ (P.filter (fun q => q.first = p.first ∧ q.last = p.last)).card)

noncomputable def leftOrder {V : Type*} [Fintype V] (c : V → Bool) : ℕ :=
  Fintype.card {v : V // c v = false}

noncomputable def subdivisionBudget {V : Type*} [Fintype V]
    (B : SimpleGraph V) (c : V → Bool) (k : ℕ) : ℕ :=
  Fintype.card V + 2 + Fintype.card (Turan.OrientedEdge B c) * (k - 1)

noncomputable def pruningDegree {V : Type*} [Fintype V]
    (B : SimpleGraph V) (c : V → Bool) (j l : ℕ) : ℕ :=
  subdivisionBudget B c (j + l) + l + Fintype.card V

/-- An explicit integer version of the central heavy-short-path estimate.
The thresholds and degree cutoff are independent of the order of the host.
The family `P` can be the full family of admissible paths, and the heavy fibre
is always measured globally in `P`, not in a localized subfamily. -/
theorem heavy_path_tail
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (hc : Turan.ProperBoolColor B c)
    (G : SimpleGraph W) [DecidableRel G.Adj] (color : W → Bool)
    (hcolor : Turan.ProperBoolColor G color) (m l D t M Δ : ℕ)
    (hD : 0 < D) (ht : 0 < t) (hΔpos : 0 < Δ)
    (hΔ : ∀ v, G.degree v ≤ Δ)
    (P : Finset (OrderedPath G (m + 2))) (hP : ProperSegmentBound G P D)
    (hfree : (Turan.UniversalApexSubdivision B c (m + 2 + l)).Free G)
    (hlarge : 2 * (8 * t * D) * leftOrder c ≤ Δ)
    (hMmass : (8 * t * D) * (2 * (8 * t * D)) ^ leftOrder c *
      ((leftOrder c + 1) * D + pruningDegree B c (m + 2) l * (1 + D)) < M)
    (hMavoid : (subdivisionBudget B c (m + 2 + l) + l + 1) * (m + 1) * D ^ 2 < M) :
    t * (heavyPaths P M).card ≤ Fintype.card W * Δ ^ (m + 2) := by
  classical
  let r := leftOrder c
  let d := pruningDegree B c (m + 2) l
  let q := 8 * t * D
  let A := q * (2 * q) ^ r
  let loss := (r + 1) * D + d * (1 + D)
  have hq : 0 < q := by dsimp [q]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hMmass
  have hpow : 0 < Δ ^ (m + 2) := by positivity
  change A * loss < M at hMmass
  change 2 * q * r ≤ Δ at hlarge
  by_contra hbad
  have hbad' : (univ : Finset W).card * Δ ^ (m + 2) < t * (heavyPaths P M).card := by
    simpa using Nat.lt_of_not_ge hbad
  obtain ⟨w, _, hwbig⟩ := exists_large_fibre_scaled (heavyPaths P M) univ
    OrderedPath.second t (Δ ^ (m + 2)) (by simp) hbad'
  let Q₀ := (heavyPaths P M).filter (fun p => p.second = w)
  let ends : OrderedPath G (m + 2) → (Fin 2 ↪ W) := fun p => {
    toFun := ![p.first, p.last]
    inj' := by
      intro i i' hh
      have hne := p.first_ne_last (by omega)
      fin_cases i <;> fin_cases i' <;> simp_all }
  obtain ⟨paint, hpaint⟩ := exists_color_roles Q₀ 2 ends ![false, true]
  let Q := Q₀.filter (fun p => ∀ i, paint (ends p i) = (![false, true] : Fin 2 → Bool) i)
  have hpaint' : Q₀.card ≤ 4 * Q.card := by simpa [Q] using hpaint
  have hQbig : Δ ^ (m + 2) < (4 * t) * Q.card := by
    calc
      Δ ^ (m + 2) < t * Q₀.card := hwbig
      _ ≤ t * (4 * Q.card) := Nat.mul_le_mul_left _ hpaint'
      _ = _ := by ring
  have hQH : Q ⊆ heavyPaths P M := (filter_subset _ _).trans (filter_subset _ _)
  have hQP : Q ⊆ P := hQH.trans (filter_subset _ _)
  have hQw : ∀ p ∈ Q, p.second = w := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  have hQpaint : ∀ p ∈ Q, paint p.first = false ∧ paint p.last = true := by
    intro p hp
    have hh := (mem_filter.mp hp).2
    exact ⟨by simpa [ends] using hh 0, by simpa [ends] using hh 1⟩
  let X := Q.image OrderedPath.first
  let Y := Q.image OrderedPath.last
  let E := Q.image (fun p => (p.first, p.last))
  have hfirstQ : ∀ p ∈ Q, p.first ∈ X := fun p hp => mem_image_of_mem _ hp
  have hlastQ : ∀ p ∈ Q, p.last ∈ Y := fun p hp => mem_image_of_mem _ hp
  have hXadj : ∀ x ∈ X, G.Adj w x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    simpa only [hQw p hp] using p.first_adj_second.symm
  have hX : X.card ≤ Δ := by
    apply le_trans (Finset.card_le_card ?_) (hΔ w)
    intro x hx
    change x ∈ G.neighborFinset w
    exact (G.mem_neighborFinset w x).mpr (hXadj x hx)
  have hY : Y.card ≤ Δ ^ (m + 1) := by
    have hsub : Y ⊆ (pathsFrom G (m + 1) {w}).image OrderedPath.last := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨p.tail, by simpa using hQw p hp, rfl⟩
    calc
      Y.card ≤ ((pathsFrom G (m + 1) {w}).image OrderedPath.last).card := card_le_card hsub
      _ ≤ (pathsFrom G (m + 1) {w}).card := card_image_le
      _ ≤ Δ ^ (m + 1) := by simpa using card_pathsFrom_le G Δ hΔ (m + 1) {w}
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hpx⟩ := mem_image.mp hx
    obtain ⟨p', hp', hp'x⟩ := mem_image.mp hy
    have hh := (hQpaint p hp).1
    have hh' := (hQpaint p' hp').2
    rw [hpx] at hh
    rw [hp'x] at hh'
    simp_all
  have hwX : w ∉ X := fun hh => G.irrefl (hXadj w hh)
  have hwY : w ∉ Y := by
    intro hh
    obtain ⟨p, hp, hlast⟩ := mem_image.mp hh
    exact p.second_ne_last (by omega) ((hQw p hp).trans hlast.symm)
  let side := toggleColor (m + 1) (color w)
  have hYcol : ∀ y ∈ Y, color y = side := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    simpa only [OrderedPath.last_tail, OrderedPath.first_tail, hQw p hp] using
      path_color_last hcolor (m + 1) p.tail
  have hE : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ Y := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact ⟨hfirstQ p hp, hlastQ p hp⟩
  have hEheavy : ∀ x y, (x, y) ∈ E →
      M ≤ (P.filter (fun p => p.first = x ∧ p.last = y)).card := by
    intro x y hxy
    obtain ⟨p, hp, he⟩ := mem_image.mp hxy
    have hh := (mem_filter.mp (hQH hp)).2
    have hx : p.first = x := congrArg Prod.fst he
    have hy : p.last = y := congrArg Prod.snd he
    simpa only [hx, hy] using hh
  have hQcard : Q.card ≤ E.card * D := by
    apply card_le_mul_of_fibres Q E (fun p => (p.first, p.last)) D
      (fun p hp => mem_image_of_mem _ hp)
    rintro ⟨x, y⟩ he
    simpa only [Prod.mk.injEq] using
      localized_endpoint_fibre_le (by omega) P Q hQP hP w hQw x y
  have hEbig : 2 * Δ ^ (m + 2) < q * E.card := by
    have hh : Δ ^ (m + 2) < (4 * t) * (E.card * D) :=
      lt_of_lt_of_le hQbig (Nat.mul_le_mul_left _ hQcard)
    calc
      2 * Δ ^ (m + 2) < 2 * ((4 * t) * (E.card * D)) := Nat.mul_lt_mul_of_pos_left hh (by omega)
      _ = q * E.card := by dsimp [q]; ring
  obtain ⟨Y', hY'Y, hY'deg, hremoved⟩ := endpoint_pruning X Y E q Δ hE
  let Egood := E.filter (fun e => e.2 ∈ Y')
  have hEgood : Δ ^ (m + 2) < q * Egood.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := E) (fun e => e.2 ∈ Y')
    have hrem : q * (E.filter (fun e => e.2 ∉ Y')).card ≤ Δ ^ (m + 2) := by
      calc
        _ ≤ Δ * Y.card := hremoved
        _ ≤ Δ * Δ ^ (m + 1) := Nat.mul_le_mul_left _ hY
        _ = Δ ^ (m + 2) := by rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
    change Egood.card + _ = E.card at hsplit
    have hmul := congrArg (fun z => q * z) hsplit
    nlinarith only [hmul, hEbig, hrem]
  let P₀ := P.filter (fun p => (p.first, p.last) ∈ Egood)
  have hP₀sub : P₀ ⊆ P := filter_subset _ _
  have hP₀ends : ∀ p ∈ P₀, p.first ∈ X ∧ p.last ∈ Y' := by
    intro p hp
    have he := mem_filter.mp (mem_filter.mp hp).2
    exact ⟨(hE _ he.1).1, he.2⟩
  have hP₀card : Egood.card * M ≤ P₀.card := by
    apply card_restrict_ge_mul_of_fibres P Egood (fun p => (p.first, p.last)) M
    rintro ⟨x, y⟩ he
    simpa only [Prod.mk.injEq] using hEheavy x y (mem_filter.mp he).1
  have hP₀ne : P₀.Nonempty := by
    apply card_pos.mp
    have hEg : 0 < Egood.card := by
      by_contra hh
      have hz : Egood.card = 0 := by omega
      rw [hz, mul_zero] at hEgood
      exact Nat.not_lt_zero _ hEgood
    exact lt_of_lt_of_le (Nat.mul_pos hEg hM) hP₀card
  obtain ⟨L, hLX, hLcard, hsample⟩ := weighted_common_neighbors X P₀
    (fun x p => (x, p.last) ∈ E) q r hP₀ne
    (by intro p hp; exact hX.trans (hY'deg _ (hP₀ends p hp).2))
    (by
      intro p hp
      have hh := hlarge.trans (hY'deg _ (hP₀ends p hp).2)
      have hh' : q * (2 * r) ≤ q * (X.filter (fun x => (x, p.last) ∈ E)).card := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hh
      exact Nat.le_of_mul_le_mul_left hh' hq)
  let P₁ := P₀.filter (fun p => ∀ x ∈ L, (x, p.last) ∈ E)
  have hsample' : P₀.card ≤ (2 * q) ^ r * P₁.card := by
    convert hsample using 1 <;> congr
    ext p
    simp [P₁]
  have hP₁sub : P₁ ⊆ P := (filter_subset _ _).trans hP₀sub
  have hP₁ends : ∀ p ∈ P₁, p.first ∈ X ∧ p.last ∈ Y := by
    intro p hp
    have hh := hP₀ends p (mem_filter.mp hp).1
    exact ⟨hh.1, hY'Y hh.2⟩
  have hmass : loss * Δ ^ (m + 2) < P₁.card := by
    have hh : M * Δ ^ (m + 2) < q * P₀.card := by
      calc
        M * Δ ^ (m + 2) < M * (q * Egood.card) := Nat.mul_lt_mul_of_pos_left hEgood hM
        _ = q * (Egood.card * M) := by ring
        _ ≤ q * P₀.card := Nat.mul_le_mul_left _ hP₀card
    have hs : q * P₀.card ≤ A * P₁.card := by
      calc
        _ ≤ q * ((2 * q) ^ r * P₁.card) := Nat.mul_le_mul_left _ hsample'
        _ = _ := by dsimp [A]; ring
    apply (Nat.mul_lt_mul_left hA).mp
    calc
      A * (loss * Δ ^ (m + 2)) = (A * loss) * Δ ^ (m + 2) := by ring
      _ < M * Δ ^ (m + 2) := Nat.mul_lt_mul_of_pos_right hMmass hpow
      _ < A * P₁.card := lt_of_lt_of_le hh hs
  let Z := insert w L
  have hZ : Z.card = r + 1 := by
    have hwL : w ∉ L := fun hh => hwX (hLX hh)
    simp [Z, hwL, hLcard]
  let P₂ := P₁.filter (fun p => p.init.last ∉ Z)
  have hP₂sub₁ : P₂ ⊆ P₁ := filter_subset _ _
  have hP₂sub : P₂ ⊆ P := hP₂sub₁.trans hP₁sub
  have hP₁light := (hP.mono hP₁sub).init_bound (by omega)
  have hP₂light := (hP.mono hP₂sub).init_bound (by omega)
  have hdeleted : (P₁.filter (fun p => p.init.last ∈ Z)).card ≤
      (r + 1) * D * Δ ^ (m + 2) := by
    calc
      _ ≤ Z.card * X.card * D * Δ := forbidden_penultimate_bound G (m + 1) Δ D P₁ X Z
        hΔ (fun p hp => (hP₁ends p hp).1) hP₁light
      _ ≤ (r + 1) * Δ * D * Δ := by rw [hZ]; gcongr
      _ = (r + 1) * D * Δ ^ 2 := by ring
      _ ≤ (r + 1) * D * Δ ^ (m + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hΔpos (by omega))
  have hmass₂ : d * (1 + D) * Δ ^ (m + 2) < P₂.card := by
    have hh := Finset.card_filter_add_card_filter_not (s := P₁) (fun p => p.init.last ∈ Z)
    change _ + P₂.card = P₁.card at hh
    dsimp only [loss] at hmass
    nlinarith only [hmass, hdeleted, hh]
  let Y₂ := P₂.image OrderedPath.last
  let S := P₂.image (fun p => p.init.last) ∪ Y₂
  have hY₂ : Y₂ ⊆ Y := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    exact (hP₁ends p (hP₂sub₁ hp)).2
  have hSavoid : ∀ v ∈ S, v ∉ Z := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hp).2
    · have hvY := hY₂ hv
      intro hz
      rcases mem_insert.mp hz with rfl | hvL
      · exact hwY hvY
      · exact Finset.disjoint_left.mp hXY (hLX hvL) hvY
  obtain ⟨C, hCS, hCne, hCdeg⟩ := core_of_many_ordered_paths G (m + 1) Δ d D P₂ S X Y₂ hΔ
    (fun p hp => (hP₁ends p (hP₂sub₁ hp)).1)
    (fun p hp => mem_image_of_mem _ hp)
    (fun p hp => ⟨mem_union_left _ (mem_image_of_mem _ hp),
      mem_union_right _ (mem_image_of_mem _ hp)⟩) hP₂light hX
    ((card_le_card hY₂).trans hY) hmass₂
  have hCside : ∀ y ∈ C, color y = side → y ∈ Y₂ := by
    intro y hy hcol
    rcases mem_union.mp (hCS hy) with hy' | hy'
    · obtain ⟨p, hp, hpy⟩ := mem_image.mp hy'
      have hlastcol := hYcol _ (hP₁ends p (hP₂sub₁ hp)).2
      have hne := hcolor p.last_edge
      exact False.elim (hne (by simpa [hpy, hcol] using hlastcol.symm))
    · exact hy'
  apply hfree
  apply universalSubdivision_of_heavy_core B c hc G color hcolor (m + 2) l D (by omega)
    P hP L C w side (by simpa [r, leftOrder, hLcard])
    (fun hh => hwX (hLX hh)) (fun hh => hSavoid w (hCS hh) (mem_insert_self _ _))
    (Finset.disjoint_left.mpr (fun a ha hCa => hSavoid a (hCS hCa) (mem_insert_of_mem ha)))
    (fun a ha => hXadj a (hLX ha)) hCne hCdeg
  intro a ha y hy hycol
  obtain ⟨p, hp, hpy⟩ := mem_image.mp (hCside y hy hycol)
  have hpair := (mem_filter.mp (hP₂sub₁ hp)).2 a ha
  have hbig := hEheavy a y (by simpa [hpy] using hpair)
  exact lt_of_lt_of_le hMavoid hbig

end Turan.PathCounting
