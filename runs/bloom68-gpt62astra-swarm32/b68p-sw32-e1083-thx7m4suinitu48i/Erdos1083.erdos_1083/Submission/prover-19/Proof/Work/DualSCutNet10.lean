import FormalConjecturesUtil

/-!
# Hitting large ranges in a finite uniform universe

`exists_hittingSet` gives a net of size at most `32 * (C + k + 2)^2 * t * (t.log2 + 1)`
under polynomial trace growth. A range `R` is heavy if `P.card ≤ t * (P ∩ R).card`.
`exists_hittingSet_indexed` accepts a possibly infinite indexed family of possibly infinite
sets. `exists_hittingSet_of_trace_bound` is the version for choosing smaller constants.

The samples in `card_badSamples_le` are independent ordered tuples **with replacement**.
We count pairs of tuples and the `2^q` ways to swap entries within their coordinate pairs.
Growth is needed only on the set of distinct points in a pair (at most `2 * q` points).
-/

namespace Erdos1083.DualSimplex10.Upstream.CutNet

open Finset
open scoped BigOperators

section FinsetFamily

variable {α : Type*} [DecidableEq α] {q : ℕ}


def traces (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  F.image fun R => R ∩ S

private abbrev Pair (α : Type*) (q : ℕ) := (Fin q → α) × (Fin q → α)

private def draws (P : Finset α) (q : ℕ) : Finset (Fin q → α) :=
  Fintype.piFinset fun _ => P

omit [DecidableEq α] in
private theorem card_draws (P : Finset α) (q : ℕ) : (draws P q).card = P.card ^ q :=
  Fintype.card_piFinset_const P q

private def hits (y : Fin q → α) (R : Finset α) : Finset (Fin q) :=
  univ.filter fun i => y i ∈ R


private theorem sum_hits (P R : Finset α) (q : ℕ) :
    ∑ y ∈ draws P q, (hits y R).card = q * ((P ∩ R).card * P.card ^ (q - 1)) := by
  classical
  have he (i : Fin q) : ((draws P q).filter fun y => y i ∈ R).card =
      (P ∩ R).card * P.card ^ (q - 1) := by
    have hs : ((draws P q).filter fun y => y i ∈ R) =
        ((draws P q).filter fun y => y i ∈ P ∩ R) := by
      apply filter_congr
      intro y hy
      simp [Fintype.mem_piFinset.mp hy i]
    rw [hs, ← sum_card_fiberwise_eq_card_filter (draws P q) (P ∩ R) (fun y => y i)]
    apply sum_const_nat
    intro x hx
    simpa only [draws, Fintype.card_fin] using
      Fintype.card_filter_piFinset_const_eq_of_mem P i (mem_inter.mp hx).1
  simp_rw [hits, card_filter]
  rw [sum_comm]
  simp only [← card_filter, he, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

private def separated (d : ℕ) (R : Finset α) (z : Pair α q) : Prop :=
  (∀ i, z.1 i ∉ R) ∧ d ≤ (hits z.2 R).card

private noncomputable def flag (F : Finset (Finset α)) (d : ℕ) (z : Pair α q) : ℕ := by
  classical exact if ∃ R ∈ F, separated d R z then 1 else 0




private theorem many_ghosts (P : Finset α) (F : Finset (Finset α)) {t d : ℕ}
    (hq : 0 < q) (hqd : 2 * t * d ≤ q) (x : Fin q → α) {R : Finset α}
    (hR : R ∈ F) (hlarge : P.card ≤ t * (P ∩ R).card) (hmiss : ∀ i, x i ∉ R) :
    (draws P q).card ≤ 2 * t * ∑ y ∈ draws P q, flag F d (x, y) := by
  classical
  let X := draws P q
  have hdens : q * X.card ≤ t * ∑ y ∈ X, (hits y R).card := by
    have hn : P.card ^ q = P.card ^ (q - 1) * P.card := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    dsimp only [X]
    rw [card_draws, hn, sum_hits]
    nlinarith only [Nat.mul_le_mul_right (q * P.card ^ (q - 1)) hlarge]
  have hsum : ∑ y ∈ X, (hits y R).card ≤ X.card * d + q * ∑ y ∈ X, flag F d (x, y) := by
    calc
      _ ≤ ∑ y ∈ X, (d + q * flag F d (x, y)) := by
        apply sum_le_sum
        intro y _
        by_cases h : d ≤ (hits y R).card
        · have hsep : ∃ T ∈ F, separated d T (x, y) := ⟨R, hR, hmiss, h⟩
          simpa [flag, hsep] using (show (hits y R).card ≤ d + q by
            have : (hits y R).card ≤ q := by simpa using (hits y R).card_le_univ
            omega)
        · exact le_trans (by omega : (hits y R).card ≤ d) (Nat.le_add_right ..)
      _ = _ := by rw [sum_add_distrib, mul_sum]; simp
  change X.card ≤ 2 * t * ∑ y ∈ X, flag F d (x, y)
  apply Nat.le_of_mul_le_mul_left (c := q) _ hq
  nlinarith only [hdens, Nat.mul_le_mul_left t hsum, Nat.mul_le_mul_right X.card hqd]


private def swapAt (o : Finset (Fin q)) (z : Pair α q) : Pair α q :=
  (fun i => if i ∈ o then z.2 i else z.1 i,
   fun i => if i ∈ o then z.1 i else z.2 i)

omit [DecidableEq α] in
private theorem swapAt_twice (o : Finset (Fin q)) (z : Pair α q) :
    swapAt o (swapAt o z) = z := by
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ o <;> simp [swapAt, hi]

private noncomputable def votes (d : ℕ) (R : Finset α) (z : Pair α q) :
    Finset (Finset (Fin q)) := by
  classical exact univ.filter fun o => separated d R (swapAt o z)


private theorem card_votes (d : ℕ) (R : Finset α) (z : Pair α q) :
    (votes d R z).card ≤ 2 ^ (q - d) := by
  classical
  let A := hits z.1 R
  let B := hits z.2 R
  have sub : votes d R z ⊆ Icc A Bᶜ := by
    intro o ho
    have hm := ((mem_filter.mp ho).2 : separated d R (swapAt o z)).1
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · intro i hi
      by_contra hio
      exact hm i (by simpa [swapAt, hio] using (mem_filter.mp hi).2)
    · intro i hi
      apply mem_compl.mpr
      intro hb
      exact hm i (by simpa [swapAt, hi] using (mem_filter.mp hb).2)
  obtain hem | ⟨o, ho⟩ := (votes d R z).eq_empty_or_nonempty
  · simp [hem]
  have hd := ((mem_filter.mp ho).2 : separated d R (swapAt o z)).2
  have hsub : hits (swapAt o z).2 R ⊆ A ∪ B := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    by_cases hio : i ∈ o
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, by simpa [swapAt, hio] using hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by simpa [swapAt, hio] using hh⟩)
  have hsum := (hd.trans (card_le_card hsub)).trans (card_union_le A B)
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp (sub ho)
  calc
    _ ≤ (Icc A Bᶜ).card := card_le_card sub
    _ = 2 ^ (Bᶜ.card - A.card) := card_Icc_finset (h₁.trans h₂)
    _ ≤ _ := by
      rw [card_compl, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private def points (x : Fin q → α) : Finset α := univ.image x

private theorem card_points (x : Fin q → α) : (points x).card ≤ q := by
  simpa [points] using (card_image_le (s := (univ : Finset (Fin q))) (f := x))

private theorem mem_points (x : Fin q → α) (i : Fin q) : x i ∈ points x :=
  mem_image_of_mem _ (mem_univ _)


private theorem sum_flags_swaps (F : Finset (Finset α)) (d : ℕ) (z : Pair α q) :
    ∑ o, flag F d (swapAt o z) ≤ (traces F (points z.1 ∪ points z.2)).card * 2 ^ (q - d) := by
  classical
  let U := points z.1 ∪ points z.2
  let good := univ.filter fun o => ∃ R ∈ F, separated d R (swapAt o z)
  have hcover : good ⊆ (traces F U).biUnion (fun T => votes d T z) := by
    intro o ho
    obtain ⟨R, hR, hm, hd⟩ := (mem_filter.mp ho).2
    have hu (i : Fin q) : (swapAt o z).2 i ∈ U := by
      by_cases hi : i ∈ o
      · simpa [swapAt, hi, U] using mem_union_left (points z.2) (mem_points z.1 i)
      · simpa [swapAt, hi, U] using mem_union_right (points z.1) (mem_points z.2 i)
    have he : hits (swapAt o z).2 (R ∩ U) = hits (swapAt o z).2 R := by
      ext i; simp [hits, hu i]
    apply mem_biUnion.mpr
    refine ⟨R ∩ U, mem_image_of_mem _ hR, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact ⟨fun i hi => hm i (mem_inter.mp hi).1, he ▸ hd⟩
  calc
    _ = good.card := (card_filter _ _).symm
    _ ≤ _ := (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _T ∈ traces F U, 2 ^ (q - d) := sum_le_sum fun T _ => card_votes d T z
    _ = _ := by simp [U]

private theorem points_subset {P : Finset α} {x : Fin q → α} (hx : x ∈ draws P q) :
    points x ⊆ P := image_subset_iff.mpr fun i _ => Fintype.mem_piFinset.mp hx i

omit [DecidableEq α] in

private theorem swap_sum (P : Finset α) (o : Finset (Fin q)) (w : Pair α q → ℕ) :
    ∑ z ∈ (draws P q) ×ˢ (draws P q), w z =
    ∑ z ∈ (draws P q) ×ˢ (draws P q), w (swapAt o z) := by
  classical
  let Z := (draws P q) ×ˢ (draws P q)
  have hm (z : Pair α q) (hz : z ∈ Z) : swapAt o z ∈ Z := by
    obtain ⟨hx, hy⟩ := mem_product.mp hz
    apply mem_product.mpr
    constructor <;> apply Fintype.mem_piFinset.mpr <;> intro i <;> by_cases hi : i ∈ o <;>
      simp [swapAt, hi, Fintype.mem_piFinset.mp hx i, Fintype.mem_piFinset.mp hy i]
  exact sum_nbij' (swapAt o) (swapAt o) hm hm (fun z _ => swapAt_twice o z)
    (fun z _ => swapAt_twice o z) (fun z _ => by rw [swapAt_twice])



noncomputable def badSamples (P : Finset α) (F : Finset (Finset α)) (t q : ℕ) :
    Finset (Fin q → α) := by
  classical exact (Fintype.piFinset fun _ => P).filter fun x =>
    ∃ R ∈ F, P.card ≤ t * (P ∩ R).card ∧ ∀ i, x i ∉ R

@[simp] theorem mem_badSamples {P : Finset α} {F : Finset (Finset α)} {t : ℕ} {x : Fin q → α} :
    x ∈ badSamples P F t q ↔
      (∀ i, x i ∈ P) ∧ ∃ R ∈ F, P.card ≤ t * (P ∩ R).card ∧ ∀ i, x i ∉ R := by
  classical simp [badSamples]




theorem card_badSamples_le (P : Finset α) (F : Finset (Finset α)) (hP : P.Nonempty)
    {t d M : ℕ} (ht : 0 < t) (hd : 0 < d) (hqd : 2 * t * d ≤ q)
    (hgrowth : ∀ S ⊆ P, S.card ≤ 2 * q → (traces F S).card ≤ M) :
    (badSamples P F t q).card * 2 ^ d ≤ P.card ^ q * (2 * t * M) := by
  classical
  let X := draws P q
  let Z := X ×ˢ X
  let B := badSamples P F t q
  have hdq : d ≤ q := by
    have := Nat.mul_le_mul_right d (by omega : 1 ≤ 2 * t)
    omega
  have hq : 0 < q := hd.trans_le hdq
  have hBX : B ⊆ X := filter_subset _ _
  have lower : B.card * X.card ≤ 2 * t * ∑ z ∈ Z, flag F d z := by
    calc
      _ = ∑ _x ∈ B, X.card := by simp
      _ ≤ ∑ x ∈ B, 2 * t * ∑ y ∈ X, flag F d (x, y) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨R, hR, hlarge, hmiss⟩ := (mem_badSamples.mp hx).2
        exact many_ghosts P F hq hqd x hR hlarge hmiss
      _ ≤ ∑ x ∈ X, 2 * t * ∑ y ∈ X, flag F d (x, y) :=
        sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)
      _ = _ := by dsimp only [Z]; rw [sum_product, mul_sum]
  have upper : 2 ^ q * (∑ z ∈ Z, flag F d z) ≤ Z.card * (M * 2 ^ (q - d)) := by
    calc
      _ = ∑ _o : Finset (Fin q), ∑ z ∈ Z, flag F d z := by simp [Fintype.card_finset]
      _ = ∑ o, ∑ z ∈ Z, flag F d (swapAt o z) :=
        sum_congr rfl fun o _ => swap_sum P o (flag F d)
      _ = ∑ z ∈ Z, ∑ o, flag F d (swapAt o z) := sum_comm
      _ ≤ ∑ _z ∈ Z, M * 2 ^ (q - d) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hx, hy⟩ := mem_product.mp hz
        have hc : (points z.1 ∪ points z.2).card ≤ 2 * q := by
          have := card_union_le (points z.1) (points z.2)
          have := card_points z.1
          have := card_points z.2
          omega
        have h := hgrowth _ (union_subset (points_subset hx) (points_subset hy)) hc
        exact (sum_flags_swaps F d z).trans (Nat.mul_le_mul_right _ h)
      _ = _ := by simp
  have hX : 0 < X.card := by
    change 0 < (draws P q).card
    rw [card_draws]; exact pow_pos (card_pos.mpr hP) _
  have hpow : (2 : ℕ) ^ q = 2 ^ (q - d) * 2 ^ d := by rw [← pow_add, Nat.sub_add_cancel hdq]
  have hl := Nat.mul_le_mul_left (2 ^ q) lower
  have hu := Nat.mul_le_mul_left (2 * t) upper
  rw [hpow] at hl hu
  rw [show Z.card = X.card * X.card from card_product ..] at hu
  rw [← card_draws]
  change B.card * 2 ^ d ≤ X.card * (2 * t * M)
  apply Nat.le_of_mul_le_mul_left (c := X.card * 2 ^ (q - d)) _ (Nat.mul_pos hX (by positivity))
  nlinarith only [hl, hu]






theorem exists_hittingSet_of_trace_bound (P : Finset α) (F : Finset (Finset α)) (hP : P.Nonempty)
    {t d M : ℕ} (ht : 0 < t) (hd : 0 < d) (hqd : 2 * t * d ≤ q) (hM : 2 * t * M < 2 ^ d)
    (hgrowth : ∀ S ⊆ P, S.card ≤ 2 * q → (traces F S).card ≤ M) :
    ∃ H ⊆ P, H.card ≤ q ∧ ∀ R ∈ F, P.card ≤ t * (P ∩ R).card → (H ∩ R).Nonempty := by
  classical
  have hb := card_badSamples_le P F hP ht hd hqd hgrowth
  have hs := Nat.mul_lt_mul_of_pos_left hM (pow_pos (card_pos.mpr hP) q)
  have hlt : (badSamples P F t q).card < (draws P q).card := by
    rw [card_draws]; exact Nat.lt_of_mul_lt_mul_right (hb.trans_lt hs)
  obtain ⟨x, hx, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨points x, points_subset hx, card_points x, fun R hR hlarge => ?_⟩
  by_contra hmiss
  exact hgood (mem_badSamples.mpr ⟨Fintype.mem_piFinset.mp hx, R, hR, hlarge,
    fun i hi => hmiss ⟨x i, mem_inter.mpr ⟨mem_points x i, hi⟩⟩⟩)



theorem exists_hittingSet_of_polynomial_growth (P : Finset α) (F : Finset (Finset α))
    (hP : P.Nonempty) {t d C k : ℕ} (ht : 0 < t) (hd : 0 < d) (hqd : 2 * t * d ≤ q)
    (hM : 2 * t * (C * (1 + 2 * q) ^ k) < 2 ^ d)
    (hgrowth : ∀ S ⊆ P, (traces F S).card ≤ C * (1 + S.card) ^ k) :
    ∃ H ⊆ P, H.card ≤ q ∧ ∀ R ∈ F, P.card ≤ t * (P ∩ R).card → (H ∩ R).Nonempty := by
  apply exists_hittingSet_of_trace_bound P F hP ht hd hqd hM
  intro S hS hc
  exact (hgrowth S hS).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))



private theorem log_parameters (C k t : ℕ) :
    let d := 16 * (C + k + 2) ^ 2 * (t.log2 + 1)
    2 * t * (C * (1 + 2 * (2 * t * d)) ^ k) < 2 ^ d := by
  let L := t.log2 + 1
  let m := C + k + 2
  let A := 16 * m ^ 2
  let b := (2 + L + (4 + 2 * m) + L) + 1
  change 2 * t * (C * (1 + 2 * (2 * t * (A * L))) ^ k) < 2 ^ (A * L)
  have htL : t ≤ 2 ^ L := Nat.lt_log2_self.le
  have hL : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have ha : A ≤ 2 ^ (4 + 2 * m) := by
    calc
      _ ≤ 16 * (2 ^ m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [pow_add (2 : ℕ) 4 (2 * m), mul_comm 2 m, pow_mul (2 : ℕ) m 2]; norm_num
  have hr₀ : 2 * (2 * t * (A * L)) ≤ 2 ^ (2 + L + (4 + 2 * m) + L) := by
    calc
      _ = 4 * t * A * L := by ring
      _ ≤ (4 * 2 ^ L) * 2 ^ (4 + 2 * m) * 2 ^ L :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 htL) ha) hL
      _ = _ := by simp [pow_add]
  have hr : 1 + 2 * (2 * t * (A * L)) ≤ 2 ^ b := by
    dsimp only [b]; rw [pow_succ]
    have : 0 < 2 ^ (2 + L + (4 + 2 * m) + L) := by positivity
    omega
  calc
    _ ≤ 2 * 2 ^ L * (2 ^ C * (2 ^ b) ^ k) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 htL)
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hr k))
    _ = 2 ^ ((1 + L) + (C + b * k)) := by simp only [pow_add, pow_mul, pow_one]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      dsimp only [b, A, m, L]
      ring_nf
      omega




theorem exists_hittingSet (P : Finset α) (F : Finset (Finset α)) (hP : P.Nonempty)
    {C k t : ℕ} (ht : 0 < t) (hgrowth : ∀ S ⊆ P, (traces F S).card ≤ C * (1 + S.card) ^ k) :
    ∃ H ⊆ P, H.card ≤ 32 * (C + k + 2) ^ 2 * t * (t.log2 + 1) ∧
      ∀ R ∈ F, P.card ≤ t * (P ∩ R).card → (H ∩ R).Nonempty := by
  let d := 16 * (C + k + 2) ^ 2 * (t.log2 + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hq : 2 * t * d = 32 * (C + k + 2) ^ 2 * t * (t.log2 + 1) := by dsimp [d]; ring
  rw [← hq]
  exact exists_hittingSet_of_polynomial_growth P F hP ht hd le_rfl (log_parameters C k t) hgrowth

end FinsetFamily

section IndexedFamily

variable {α ι : Type*}


noncomputable def rangeOn (S : Finset α) (R : Set α) : Finset α := by
  classical exact S.filter (· ∈ R)

@[simp] theorem mem_rangeOn {S : Finset α} {R : Set α} {x : α} :
    x ∈ rangeOn S R ↔ x ∈ S ∧ x ∈ R := by classical simp [rangeOn]



noncomputable def indexedTraces (R : ι → Set α) (S : Finset α) : Finset (Finset α) := by
  classical exact S.powerset.filter fun T => ∃ i, rangeOn S (R i) = T

@[simp] theorem mem_indexedTraces {R : ι → Set α} {S T : Finset α} :
    T ∈ indexedTraces R S ↔ ∃ i, rangeOn S (R i) = T := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨i, rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), i, rfl⟩


theorem traces_indexedTraces [DecidableEq α] (R : ι → Set α) {P S : Finset α} (hS : S ⊆ P) :
    traces (indexedTraces R P) S = indexedTraces R S := by
  classical
  have he (i : ι) : rangeOn P (R i) ∩ S = rangeOn S (R i) := by
    ext x
    simp only [mem_inter, mem_rangeOn]
    exact ⟨fun ⟨⟨_, hr⟩, hs⟩ => ⟨hs, hr⟩, fun ⟨hs, hr⟩ => ⟨⟨hS hs, hr⟩, hs⟩⟩
  ext T
  simp only [traces, mem_image, mem_indexedTraces]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (he i).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, he i⟩



theorem exists_hittingSet_indexed (P : Finset α) (R : ι → Set α) (hP : P.Nonempty)
    {C k t : ℕ} (ht : 0 < t) (hgrowth : ∀ S ⊆ P, (indexedTraces R S).card ≤ C * (1 + S.card) ^ k) :
    ∃ H ⊆ P, H.card ≤ 32 * (C + k + 2) ^ 2 * t * (t.log2 + 1) ∧
      ∀ i, P.card ≤ t * (rangeOn P (R i)).card → ∃ x ∈ H, x ∈ R i := by
  classical
  obtain ⟨H, hHP, hsize, hh⟩ := exists_hittingSet P (indexedTraces R P) hP ht (C := C) (k := k)
    (fun S hS => by rw [traces_indexedTraces R hS]; exact hgrowth S hS)
  refine ⟨H, hHP, hsize, fun i hi => ?_⟩
  have hR : rangeOn P (R i) ⊆ P := filter_subset ..
  have he : P ∩ rangeOn P (R i) = rangeOn P (R i) := inter_eq_right.mpr hR
  obtain ⟨x, hx⟩ := hh _ (mem_indexedTraces.mpr ⟨i, rfl⟩) (by simpa only [he] using hi)
  exact ⟨x, (mem_inter.mp hx).1, (mem_rangeOn.mp (mem_inter.mp hx).2).2⟩

end IndexedFamily
end Erdos1083.DualSimplex10.Upstream.CutNet
