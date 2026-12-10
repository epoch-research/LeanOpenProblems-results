import Submission.Proof66.Work66.Pair
/-! Canonical geometry and weights for the near-pair portion of a stage pair. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout
open Finset
variable (L : Layout)

/-- Left endpoint for a near-pair search, capped at `n+1`. -/
def nearLo (i j n : ℕ) := min (n+1) (max (L.N i) (max (L.M j) (n+1 - L.N (j+1))))

/-- Exclusive right endpoint. The two cell-side constraints are simultaneous for equal stages. -/
def nearHi (i j n : ℕ) :=
  if i = j then min (min (L.N (i+1)) (n / L.M i / 2 * L.M i))
      (n+1 - max (L.N j) (n / L.M i / 2 * L.M j))
  else min (L.N (i+1)) (n+1 - L.N j)

def nearDomain (i j n : ℕ) := Ico (L.nearLo i j n) (L.nearHi i j n)

theorem mem_nearDomain {i j n x : ℕ} (hij : i ≤ j) : x ∈ L.nearDomain i j n ↔
    x ≤ n ∧ L.InStage i x ∧ L.InStage j (n-x) ∧ L.M j ≤ x ∧
    L.sides i j n (L.cell i x) (L.cell j (n-x)) := by
  rcases lt_or_eq_of_le hij with h | rfl
  · simp only [nearDomain, nearLo, nearHi, if_neg h.ne, mem_Ico, InStage, sides, h,
      true_or, and_true]
    omega
  · simp only [nearDomain, nearLo, nearHi, if_true, mem_Ico, InStage, sides, lt_self_iff_false,
      true_and,false_or,cell, Nat.div_lt_iff_lt_mul (L.M_pos _), Nat.le_div_iff_mul_le (L.M_pos _)]
    omega

/-- Unmasked pairs on the same stages, with the same side and near constraints. -/
def basePairs (i j n : ℕ) : Finset (ℕ × ℕ) := (L.nearDomain i j n).map
  ⟨fun x ↦ (x,n-x), fun _ _ e ↦ (Prod.ext_iff.mp e).1⟩

@[simp] theorem mem_basePairs {i j n x y : ℕ} (hij : i ≤ j) : (x,y) ∈ L.basePairs i j n ↔
    x+y=n ∧ L.InStage i x ∧ L.InStage j y ∧ L.M j ≤ x ∧ L.sides i j n (L.cell i x) (L.cell j y) := by
  rw [basePairs,mem_map]
  constructor
  · rintro ⟨a,ha,he⟩
    change (a,n-a) = (x,y) at he
    cases he
    obtain ⟨ha',h1,h2,h3,h4⟩ := (L.mem_nearDomain hij).mp ha
    exact ⟨by omega,h1,h2,h3,h4⟩
  · rintro ⟨ha,h1,h2,h3,h4⟩
    have hh : y=n-x := by omega
    subst y
    exact ⟨x,(L.mem_nearDomain hij).2 ⟨by omega,h1,h2,h3,h4⟩,rfl⟩

theorem sum_basePairs {i j n : ℕ} {K : Type*} [AddCommMonoid K] (F : ℕ → ℕ → K) :
    ∑ q ∈ L.basePairs i j n, F q.1 q.2 = ∑ x ∈ L.nearDomain i j n, F x (n-x) := by
  rw [basePairs, sum_map]; rfl

open scoped Classical in
/-- The sites before applying the mask are exactly one (possibly empty) interval. -/
theorem nearPairs_eq_map {i j n : ℕ} (hij : i ≤ j) :
    L.nearPairs i j n = ((L.nearDomain i j n).filter fun x ↦ L.eligible i x ∧ L.eligible j (n-x)).map
      ⟨fun x ↦ (x,n-x), fun _ _ e ↦ (Prod.ext_iff.mp e).1⟩ := by
  classical
  ext ⟨x,y⟩
  simp only [nearPairs, mem_filter, mem_truePairs, mem_map,
    L.mem_nearDomain hij]
  constructor
  · rintro ⟨⟨hxy,hi,hj,ei,ej⟩,hx,hs⟩
    have yy : n-x=y := by omega
    exact ⟨x, ⟨⟨by omega,hi,yy.symm ▸ hj,hx,yy.symm ▸ hs⟩,ei,yy.symm ▸ ej⟩,Prod.ext rfl yy⟩
  · rintro ⟨b,⟨⟨hb,hi,hj,hx,hs⟩,ei,ej⟩,he⟩
    change (b,n-b) = (x,y) at he
    cases he
    exact ⟨⟨by omega,hi,hj,ei,ej⟩,hx,hs⟩

open scoped Classical in
/-- One-dimensional weighted sum over the canonical interval with both masks. -/
theorem sum_nearPairs {i j n : ℕ} (hij : i ≤ j) {K : Type*} [AddCommMonoid K] (F : ℕ → ℕ → K) :
    ∑ q ∈ L.nearPairs i j n, F q.1 q.2 =
    ∑ x ∈ L.nearDomain i j n, if L.eligible i x ∧ L.eligible j (n-x) then F x (n-x) else 0 := by
  classical
  rw [L.nearPairs_eq_map hij, sum_map, sum_filter]; rfl

open scoped Classical in
/-- Restriction to any subinterval, or an arbitrary part of the admissible interval. -/
theorem sum_nearPairs_on {i j n : ℕ} (hij : i ≤ j) {K : Type*} [AddCommMonoid K]
    {I : Finset ℕ} (hI : I ⊆ L.nearDomain i j n) (F : ℕ → ℕ → K) :
    ∑ q ∈ (L.nearPairs i j n).filter (fun q ↦ q.1 ∈ I), F q.1 q.2 =
    ∑ x ∈ I, if L.eligible i x ∧ L.eligible j (n-x) then F x (n-x) else 0 := by
  classical
  rw [sum_filter, L.sum_nearPairs hij (fun x y ↦ if x ∈ I then F x y else 0)]
  symm
  apply sum_subset_zero_on_sdiff hI
  · intro x hx
    simp [(mem_sdiff.mp hx).2]
  · intro x hx
    simp [hx]

theorem near_M_mono : Monotone L.M := by
  apply monotone_nat_of_le_succ
  intro k
  change L.M k ≤ ∏ s ∈ range (k+1), (L.slot s).size
  rw [prod_range_succ]
  exact Nat.le_mul_of_pos_right _ (zero_lt_one.trans (L.slot k).size_gt_one)

/-- The first site is always strictly before the second on a nonempty near domain. -/
theorem nearDomain_ordered {i j n x : ℕ} (hij : i ≤ j) (hx : x ∈ L.nearDomain i j n) : x < n-x := by
  obtain ⟨hx',hI,hJ,hm,hs⟩ := (L.mem_nearDomain hij).mp hx
  rcases hs with h|⟨rfl,hl,hr⟩
  · exact hI.2.trans_le ((L.near_M_mono (show i+1+4 ≤ j+4 by omega)).trans hJ.1)
  · by_contra! hh
    exact (hl.trans_le hr).not_ge (Nat.div_le_div_right hh)

/-- Split the near interval at an arbitrary cutoff `B`, with disjoint contiguous pieces. -/
def nearSmall (i j n B : ℕ) := Ico (L.nearLo i j n) (min (L.nearHi i j n) B)
def nearBulk (i j n B : ℕ) := Ico (max (L.nearLo i j n) B) (L.nearHi i j n)

theorem nearSmall_subset (i j n B : ℕ) : L.nearSmall i j n B ⊆ L.nearDomain i j n :=
  fun _ h ↦ mem_Ico.mpr ⟨(mem_Ico.mp h).1, ((mem_Ico.mp h).2.trans_le (min_le_left _ _))⟩

theorem nearBulk_subset (i j n B : ℕ) : L.nearBulk i j n B ⊆ L.nearDomain i j n :=
  fun _ h ↦ mem_Ico.mpr ⟨(le_max_left _ _).trans (mem_Ico.mp h).1, (mem_Ico.mp h).2⟩

theorem nearDomain_union (i j n B : ℕ) : L.nearSmall i j n B ∪ L.nearBulk i j n B =
    L.nearDomain i j n := by
  ext x
  simp only [nearDomain, nearSmall, nearBulk, mem_union, mem_Ico]; omega

theorem nearDomain_disjoint (i j n B : ℕ) : Disjoint (L.nearSmall i j n B) (L.nearBulk i j n B) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  simp only [nearSmall,nearBulk,mem_Ico] at ha hb; omega

theorem nearDomain_heights {i j n x : ℕ} (hij : i ≤ j) (hx : x ∈ L.nearDomain i j n) :
    L.M i ≤ L.M j ∧ L.M j ≤ x ∧ L.M j ≤ n-x :=
  ⟨L.near_M_mono hij, ((L.mem_nearDomain hij).mp hx).2.2.2.1,
    ((L.mem_nearDomain hij).mp hx).2.2.2.1.trans (L.nearDomain_ordered hij hx).le⟩

theorem nearPairs_fst_memDomain {i j n : ℕ} (hij : i ≤ j) {q : ℕ × ℕ}
    (hq : q ∈ L.nearPairs i j n) : q.1 ∈ L.nearDomain i j n := by
  classical
  rw [L.nearPairs_eq_map hij, mem_map] at hq
  obtain ⟨x,hx,rfl⟩ := hq
  exact (mem_filter.mp hx).1

theorem sum_nearDomain_split {i j n : ℕ} (B : ℕ) {K : Type*} [AddCommMonoid K] (F : ℕ → K) :
    ∑ x ∈ L.nearDomain i j n, F x = (∑ x ∈ L.nearSmall i j n B, F x) + ∑ x ∈ L.nearBulk i j n B, F x := by
  rw [← L.nearDomain_union i j n B, sum_union (L.nearDomain_disjoint ..)]

end E66.Layout
