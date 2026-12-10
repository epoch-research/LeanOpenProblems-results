import Submission.EGPortAvoid

/-! # Orienting witness paths

Orientations are subsets of the (finite) variable set. A remote event cannot
read any bit in the witness set, so conditioning on the remote events leaves
all local patterns equally frequent. Weighting a pattern with `k` successes
by `2^(8*t-k)` bounds the fraction with fewer than `t` successes by `4^(-t)`.
-/

namespace EG.Port

open Finset

variable {I H : Type*} [DecidableEq I]

/-- Variables in `W` on which `z` agrees with the preferred orientation `A`. -/
def matchesOn (W A z : Finset I) : Finset I := W.filter fun p ↦ (p ∈ z ↔ p ∈ A)

private def bad (W A : Finset I) (t : ℕ) : Finset (Finset I) :=
  W.powerset.filter fun z ↦ (matchesOn W A z).card < t

private theorem bad_bound (W A : Finset I) (t : ℕ) (hw : W.card = 8*t) :
    4^t * (bad W A t).card ≤ W.powerset.card := by
  let small := W.powerset.filter (fun z ↦ z.card < t)
  have hinj : (bad W A t).card ≤ small.card := by
    apply card_le_card_of_injOn (matchesOn W A)
    · intro z hz
      exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), (mem_filter.mp hz).2⟩
    · intro x hx y hy heq
      have hxW := mem_powerset.mp (mem_filter.mp hx).1
      have hyW := mem_powerset.mp (mem_filter.mp hy).1
      ext p
      have hp := (Finset.ext_iff.mp heq) p
      simp only [matchesOn, mem_filter] at hp
      by_cases hw' : p ∈ W
      · by_cases ha : p ∈ A <;> tauto
      · exact iff_of_false (fun h ↦ hw' (hxW h)) (fun h ↦ hw' (hyW h))
  have hwt : 2^(7*t) * (bad W A t).card ≤ 3^(8*t) := calc
    _ ≤ 2^(7*t) * small.card := Nat.mul_le_mul_left _ hinj
    _ = ∑ _z ∈ small, 2^(7*t) := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ small, 2^(W.card-z.card) := by
      apply sum_le_sum; intro z hz
      exact Nat.pow_le_pow_right (by decide) (by have := (mem_filter.mp hz).2; omega)
    _ ≤ ∑ z ∈ W.powerset, 2^(W.card-z.card) := sum_le_sum_of_subset (filter_subset ..)
    _ = 3^(8*t) := by simpa [hw] using sum_pow_mul_eq_add_pow (1 : ℕ) 2 W
  rw [card_powerset, hw]
  apply Nat.le_of_mul_le_mul_left (c := 2^(7*t)) _ (by positivity)
  calc
    _ = 4^t * (2^(7*t) * (bad W A t).card) := by ring
    _ ≤ 4^t * 3^(8*t) := Nat.mul_le_mul_left _ hwt
    _ = (4 * 3^8)^t := by rw [pow_mul, mul_pow]
    _ ≤ (2^7 * 2^8)^t := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, pow_mul, pow_mul]

/-- Count by restricting a Boolean assignment to the two parts of a split. -/
private theorem split_count (X W : Finset I) (hW : W ⊆ X) (O L : Finset (Finset I))
    (hO : O ⊆ (X \ W).powerset) (hL : L ⊆ W.powerset) :
    (X.powerset.filter fun z ↦ z \ W ∈ O ∧ z ∩ W ∈ L).card = O.card * L.card := by
  rw [← card_product]
  apply card_nbij' (fun z ↦ (z \ W, z ∩ W)) (fun q ↦ q.1 ∪ q.2)
  · intro z hz; exact mem_product.mpr (mem_filter.mp hz).2
  · intro ⟨o,l⟩ hq
    obtain ⟨ho, hl⟩ := mem_product.mp hq
    have ho' := mem_powerset.mp (hO ho)
    have hl' := mem_powerset.mp (hL hl)
    have ha : (o ∪ l) \ W = o := by ext p; simp; grind
    have hb : (o ∪ l) ∩ W = l := by ext p; simp; grind
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (ho'.trans sdiff_subset) (hl'.trans hW)),
      by simpa only [ha] using ho, by simpa only [hb] using hl⟩
  · intro z _; exact sdiff_union_inter z W
  · intro ⟨o,l⟩ hq
    have ho' := mem_powerset.mp (hO (mem_product.mp hq).1)
    have hl' := mem_powerset.mp (hL (mem_product.mp hq).2)
    apply Prod.ext <;> ext p <;> simp <;> grind

/-- The bad event on the full Boolean cube is a cylinder over a local pattern. -/
private def event (X : Finset I) (W : H → Finset I) (F : H → Finset (Finset I)) (i : H) :=
  X.powerset.filter fun z ↦ z ∩ W i ∈ F i

private theorem remote_count (X : Finset I) (W : H → Finset I) (F : H → Finset (Finset I))
    (T : Finset H) (i : H) (hW : W i ⊆ X) (hF : F i ⊆ (W i).powerset)
    (hdis : ∀ j ∈ T, Disjoint (W i) (W j)) (rate : ℕ)
    (hr : rate * (F i).card ≤ (W i).powerset.card) :
    rate * (safe X.powerset (event X W F) T ∩ event X W F i).card ≤
      (safe X.powerset (event X W F) T).card := by
  let O := (X \ W i).powerset.filter (fun o ↦ ∀ j ∈ T, o ∩ W j ∉ F j)
  have hO : O ⊆ (X \ W i).powerset := filter_subset ..
  have hkey (z : Finset I) (j : H) (hj : j ∈ T) : (z \ W i) ∩ W j = z ∩ W j := by
    ext p
    simp only [mem_inter, mem_sdiff]
    have h : p ∈ W i → p ∉ W j := fun hp ↦ Finset.disjoint_left.mp (hdis j hj) hp
    tauto
  have hs (z : Finset I) : z ∈ safe X.powerset (event X W F) T ↔ z ⊆ X ∧ z \ W i ∈ O := by
    simp only [safe, event, mem_filter, mem_powerset, O]
    constructor
    · rintro ⟨hz, ht⟩
      refine ⟨hz, ?_, ?_⟩
      · exact sdiff_subset_sdiff_left _ hz
      · intro j hj hfalse; apply ht j hj; exact ⟨hz, hkey z j hj ▸ hfalse⟩
    · rintro ⟨hz, _, ht⟩
      refine ⟨hz, fun j hj hh ↦ ht j hj ?_⟩
      rw [hkey z j hj]; exact hh.2
  have he₁ : safe X.powerset (event X W F) T =
      X.powerset.filter (fun z ↦ z \ W i ∈ O ∧ z ∩ W i ∈ (W i).powerset) := by
    ext z; simp only [hs, mem_filter, mem_powerset, inter_subset_right, and_true]
  have he₂ : safe X.powerset (event X W F) T ∩ event X W F i =
      X.powerset.filter (fun z ↦ z \ W i ∈ O ∧ z ∩ W i ∈ F i) := by
    ext z; simp only [mem_inter, hs, event, mem_filter, mem_powerset]; tauto
  rw [he₂, he₁, split_count X (W i) hW O (F i) hO hF,
    split_count X (W i) hW O (W i).powerset hO Subset.rfl, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hr

/-- Simultaneously agree with `t` witnesses in each of a finite family of
local orientation requests. Each request has `8*t` witnesses; each variable
occurs in at most `f` requests. The total number of requests is unbounded. -/
theorem orient [DecidableEq H] (X : Finset I) (J : Finset H) (W A : H → Finset I)
    (t f : ℕ) (ht : 0 < t) (hf : 0 < f) (hnum : 4*(8*t*f) ≤ 4^t)
    (hW : ∀ i ∈ J, W i ⊆ X) (hsize : ∀ i ∈ J, (W i).card = 8*t)
    (hfreq : ∀ p ∈ X, (J.filter fun i ↦ p ∈ W i).card ≤ f) :
    ∃ z ⊆ X, ∀ i ∈ J, t ≤ (matchesOn (W i) (A i) z).card := by
  classical
  let F := fun i ↦ bad (W i) (A i) t
  let N := fun i ↦ (W i).biUnion (fun p ↦ J.filter (fun j ↦ p ∈ W j))
  let D := 8*t*f
  have hD : 0 < D := by dsimp [D]; positivity
  have hN (i : H) (hi : i ∈ J) : (N i).card ≤ D := calc
    _ ≤ ∑ p ∈ W i, (J.filter fun j ↦ p ∈ W j).card := card_biUnion_le
    _ ≤ ∑ _p ∈ W i, f := sum_le_sum fun p hp ↦ hfreq p (hW i hi hp)
    _ = _ := by simp [hsize i hi, D]
  obtain ⟨z, hz⟩ := avoid X.powerset J (event X W F) N D hD (powerset_nonempty X) hN (by
    intro i hi T hT hdis
    apply remote_count X W F T i (hW i hi) (filter_subset ..)
    · intro j hj
      rw [Finset.disjoint_left]; intro p hp hp'
      exact Finset.disjoint_left.mp hdis hj (mem_biUnion.mpr
        ⟨p, hp, mem_filter.mpr ⟨hT hj, hp'⟩⟩)
    · exact (Nat.mul_le_mul_right _ hnum).trans (bad_bound _ _ _ (hsize i hi)))
  obtain ⟨hzX, hsafe⟩ := mem_filter.mp hz
  refine ⟨z, mem_powerset.mp hzX, fun i hi ↦ ?_⟩
  by_contra! hh
  have hm : matchesOn (W i) (A i) (z ∩ W i) = matchesOn (W i) (A i) z := by
    ext p; simp only [matchesOn, mem_filter, mem_inter]; tauto
  exact hsafe i hi (mem_filter.mpr ⟨hzX, mem_filter.mpr
    ⟨mem_powerset.mpr inter_subset_right, hm ▸ hh⟩⟩)

end EG.Port
