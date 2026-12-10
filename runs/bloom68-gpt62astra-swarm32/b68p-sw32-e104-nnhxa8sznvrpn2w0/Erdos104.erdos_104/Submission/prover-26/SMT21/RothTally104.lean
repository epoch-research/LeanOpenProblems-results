import Submission.SMT21.WronskianProximity104

/-! # Divisor count for moving-target simple hits -/

open scoped WithZero BigOperators
open TauCeti TauCeti.AlgebraicGeometry Finset
namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (H : IsFunctionField K F)

/-- Zero divisor, junk value zero at zero. -/
noncomputable def zeros0 (x : F) : Divisor K F := (div0 H x)⁺

@[simp] lemma zeros0_apply (x : F) (P : Place K F) : zeros0 H x P = max (P.ord x) 0 := by
  change ((div0 H x)⁺).coeff P = _
  rw [WeilDivisor.coeff_posPart]; exact congrArg (fun i => max i 0) (div0_apply H x P)

lemma zeros0_nonneg (x : F) : 0 ≤ zeros0 H x := fun P => by change 0 ≤ zeros0 H x P; simp

@[simp] lemma zeros0_degree (x : F) : Divisor.degree (zeros0 H x) = height0 H x := by
  have h := Divisor.degree_posPart_sub_degree_negPart (div0 H x)
  rwa [div0_degree, sub_eq_zero] at h

lemma height0_add_le (x y : F) : height0 H (x+y) ≤ height0 H x + height0 H y := by
  have hdiv : poles0 H (x+y) ≤ poles0 H x + poles0 H y := by
    intro P
    simp only [poles0_apply, Finsupp.add_apply]
    by_cases h : x+y=0
    · rw [h, P.ord_zero]; omega
    · have := P.min_ord_le_ord_add h; omega
  exact ((Divisor.strictMono_degree H).monotone hdiv).trans_eq (Divisor.degree_add ..)

/-- Distinct simple zeros outside an excluded finite set. -/
noncomputable def simpleHits (x : F) (S : Finset (Place K F)) : Finset (Place K F) := by
  classical exact (div0 H x).support.filter fun P => P ∉ S ∧ P.ord x = 1

@[simp] lemma mem_simpleHits (x : F) (S : Finset (Place K F)) (P : Place K F) :
    P ∈ simpleHits H x S ↔ P ∉ S ∧ P.ord x = 1 := by
  classical
  simp only [simpleHits, mem_filter, Finsupp.mem_support_iff, div0_apply]
  exact ⟨And.right, fun h => ⟨by rw [h.2]; decide,h⟩⟩

/-- Orders of distinct target contacts can overlap only to the order of colliding targets. -/
lemma min_contact_le_collision (P : Place K F) {a b : F} (hab : a ≠ b) (f : F) :
    min (P.ord (f-a)) (P.ord (f-b)) ≤ P.ord (a-b) := by
  have he : -(f-a)+(f-b)=a-b := by ring
  have hh := P.min_ord_le_ord_add (show -(f-a)+(f-b) ≠ 0 by rw [he]; exact sub_ne_zero.mpr hab)
  rwa [P.ord_neg,he] at hh

lemma sum_zeros_local_control {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (a : ι → F) (ha : Function.Injective a) (f : F) (P : Place K F) :
    ∃ i : ι, ∀ T : Finset ι,
      ∑ j ∈ T, zeros0 H (f-a j) P ≤ zeros0 H (f-a i) P + ∑ j, ∑ k, zeros0 H (a j-a k) P := by
  classical
  obtain ⟨i, hi, hi'⟩ := exists_max_image univ (fun i => P.ord (f-a i)) univ_nonempty
  refine ⟨i,fun T => ?_⟩
  have h : ∀ j : ι, j ≠ i → zeros0 H (f-a j) P ≤ ∑ k, zeros0 H (a j-a k) P := by
    intro j hji
    have hmin := min_contact_le_collision P (ha.ne hji) f
    rw [min_eq_left (hi' _ (mem_univ j))] at hmin
    exact ((show zeros0 H (f-a j) P ≤ zeros0 H (a j-a i) P by simp only [zeros0_apply]; omega)).trans
      (single_le_sum (f := fun k => zeros0 H (a j-a k) P) (fun k _ => zeros0_nonneg H _ P) (mem_univ i))
  calc
    ∑ j ∈ T, zeros0 H (f-a j) P ≤ ∑ j, zeros0 H (f-a j) P :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun j _ _ => zeros0_nonneg H _ P)
    _ = zeros0 H (f-a i) P + ∑ j ∈ univ.erase i, zeros0 H (f-a j) P :=
      (add_sum_erase univ _ (mem_univ i)).symm
    _ ≤ _ := by
      apply add_le_add_right
      exact (sum_le_sum fun j hj => h j (ne_of_mem_erase hj)).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun j _ _ => sum_nonneg fun k _ => zeros0_nonneg H _ P))

/-- A regular jet comparator forbids multiple roots outside `S` unless they give zeros of
that one comparator of order one less. Count all those multiplicities with cost `2 h(g)`. -/
theorem simple_hits_tally [IsAlgClosed K] {ι : Type*} (a : ι → F) (T : Finset ι) (f g : F)
    {S J : Finset (Place K F)} (hJ : S ⊆ J)
    (hunique : ∀ P ∉ J, ∀ i ∈ T, ∀ j ∈ T, 0 < P.ord (f-a i) → 0 < P.ord (f-a j) → i=j)
    (hjet : ∀ P ∉ J, ∀ i ∈ T, 1 < P.ord (f-a i) → P.ord (f-a i) - 1 ≤ P.ord g) :
    (T.card : ℤ) * height0 H f ≤ (∑ i ∈ T, height0 H (a i)) +
      (∑ i ∈ T, ((simpleHits H (f-a i) S).card : ℤ)) + 2*height0 H g +
      ∑ P ∈ J, ∑ i ∈ T, zeros0 H (f-a i) P := by
  classical
  let R := fun i => onPlaces (simpleHits H (f-a i) S) (fun _ => 1)
  have hR (i P) : 0 ≤ R i P := by simp only [R, onPlaces_apply]; split_ifs <;> decide
  have hdiv : (∑ i ∈ T, zeros0 H (f-a i)) ≤ (∑ i ∈ T, R i) + 2 • zeros0 H g +
      onPlaces J (fun P => ∑ i ∈ T, zeros0 H (f-a i) P) := by
    intro P
    change (_ : Divisor K F) P ≤ (_ : Divisor K F) P
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, onPlaces_apply, nsmul_eq_mul]
    have hsum : 0 ≤ ∑ i ∈ T, R i P := sum_nonneg fun i _ => hR i P
    have hzg : 0 ≤ zeros0 H g P := zeros0_nonneg H g P
    by_cases hp : P∈J
    · rw [if_pos hp]; omega
    rw [if_neg hp, add_zero]
    by_cases he : ∃ i ∈ T, 0 < P.ord (f-a i)
    · obtain ⟨i,hi,hi'⟩ := he
      rw [sum_eq_single i (fun j hj hji => ?_) (fun h => (h hi).elim)]
      · rw [zeros0_apply, max_eq_left hi'.le]
        by_cases he1 : P.ord (f-a i) = 1
        · have hRi : R i P=1 := by simp only [R, onPlaces_apply]; rw [if_pos ((mem_simpleHits H _ S _).2 ⟨fun h => hp (hJ h),he1⟩)]
          have hRi' := single_le_sum (fun j _ => hR j P) hi
          rw [hRi] at hRi'; omega
        · have := hjet _ hp i hi (by omega)
          rw [zeros0_apply] at *; omega
      · have hnp : P.ord (f-a j) ≤ 0 := not_lt.mp fun h => hji (hunique _ hp j hj i hi h hi')
        rw [zeros0_apply,max_eq_right hnp]
    · push Not at he
      rw [sum_eq_zero (fun i hi => ?_)]
      · omega
      · rw [zeros0_apply,max_eq_right (he _ hi)]
  have hd := (Divisor.strictMono_degree H).monotone hdiv
  simp only [Divisor.degree_add, map_nsmul, map_sum, zeros0_degree, nsmul_eq_mul, Nat.cast_ofNat,
    degree_onPlaces H, R, sum_const, mul_one] at hd
  have hα : ∀ i, height0 H f ≤ height0 H (f-a i) + height0 H (a i) := fun i => by
    simpa only [sub_add_cancel] using height0_add_le H (f-a i) (a i)
  have ht := sum_le_sum (s := T) (fun i _ => hα i)
  simp only [sum_const, sum_add_distrib, nsmul_eq_mul] at ht
  linarith

end Erdos104.Wronskian
