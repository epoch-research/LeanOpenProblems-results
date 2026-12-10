import Submission.SignedPacking

/-!
# Finite pair-window bounds for strong B₃ sets

Strict pairs are represented by increasing pairs of natural numbers. All uses
of `StrongB` concern multisets, including repeated summands. This file proves
finite overlap and window bounds only; it makes no claim to settle an
asymptotic conjecture or to obtain a leading coefficient of one.
-/

open scoped BigOperators

namespace BoseChowla
namespace PairWindows

/-- Increasing representatives of the strict unordered pairs in `A`. -/
def strictPairs (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2)

/-- The strict pair-sum set, without diagonal pairs. -/
def pairSums (A : Finset ℕ) : Finset ℕ :=
  (strictPairs A).image (fun p => p.1 + p.2)

/-- Positive differences; negative shifts have the same overlap by symmetry. -/
def differences (A : Finset ℕ) : Finset ℕ :=
  (strictPairs A).image (fun p => p.2 - p.1)

/-- Lower endpoints of overlaps at a nonnegative shift. -/
def overlap (B : Finset ℕ) (t : ℕ) : Finset ℕ :=
  B.filter (fun z => z + t ∈ B)

@[simp] lemma mem_strictPairs {A : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ strictPairs A ↔ a ∈ A ∧ b ∈ A ∧ a < b := by
  simp [strictPairs, and_assoc]

@[simp] lemma mem_pairSums {A : Finset ℕ} {z : ℕ} :
    z ∈ pairSums A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = z := by
  simp [pairSums, Finset.mem_image, Prod.exists, and_assoc]

@[simp] lemma mem_overlap {B : Finset ℕ} {t z : ℕ} :
    z ∈ overlap B t ↔ z ∈ B ∧ z + t ∈ B := by
  simp [overlap]

/-- Padding by a common summand preserves multiplicities. -/
theorem strongB_two {A : Finset ℕ} (hB : StrongB 3 A) : StrongB 2 A := by
  intro s t hs ht hsA htA heq
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  have hm : a ::ₘ s = a ::ₘ t := by
    apply hB
    · simp [hs]
    · simp [ht]
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hsA x ha
      · exact hsA x hx
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hsA x ha
      · exact htA x hx
    · simpa using congrArg (a + ·) heq
  exact (Multiset.cons_inj_right a).mp hm

lemma pair_eq {A : Finset ℕ} (hB : StrongB 3 A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (heq : a + b = c + d) : ({a, b} : Multiset ℕ) = {c, d} := by
  apply strongB_two hB
  · simp
  · simp
  · simpa using And.intro ha hb
  · simpa using And.intro hc hd
  · simpa using heq

/-- Distinct strict unordered pairs have distinct sums. -/
theorem pair_sum_injOn {A : Finset ℕ} (hB : StrongB 3 A) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) (strictPairs A) := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq heq
  obtain ⟨ha,hb,hab⟩ := mem_strictPairs.mp hp
  obtain ⟨hc,hd,hcd⟩ := mem_strictPairs.mp hq
  have hm := pair_eq hB ha hb hc hd heq
  have hma : a = c ∨ a = d := by
    have : a ∈ ({c,d} : Multiset ℕ) := by rw [← hm]; simp
    simpa using this
  have hmb : b = c ∨ b = d := by
    have : b ∈ ({c,d} : Multiset ℕ) := by rw [← hm]; simp
    simpa using this
  exact Prod.ext (by omega) (by omega)

theorem card_pairSums {A : Finset ℕ} (hB : StrongB 3 A) :
    (pairSums A).card = Nat.choose A.card 2 := by
  rw [pairSums, Finset.card_image_of_injOn (pair_sum_injOn hB)]
  exact Finset.card_product_filter_lt

lemma mem_pairSums_of_ne {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : a + b ∈ pairSums A := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact mem_pairSums.mpr ⟨a, ha, b, hb, h, rfl⟩
  · exact mem_pairSums.mpr ⟨b, hb, a, ha, h, by omega⟩

lemma mem_differences {A : Finset ℕ} {t : ℕ} :
    t ∈ differences A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = t := by
  simp [differences, Finset.mem_image, Prod.exists, and_assoc]

theorem difference_injOn {A : Finset ℕ} (hB : StrongB 3 A) :
    Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (strictPairs A) := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq heq
  obtain ⟨ha,hb,hab⟩ := mem_strictPairs.mp hp
  obtain ⟨hc,hd,hcd⟩ := mem_strictPairs.mp hq
  have hm := pair_eq hB hb hc hd ha (show b + c = d + a by dsimp at heq; omega)
  have hmb : b = d ∨ b = a := by
    have : b ∈ ({d,a} : Multiset ℕ) := by rw [← hm]; simp
    simpa using this
  dsimp at heq
  exact Prod.ext (by omega) (by omega)

theorem card_differences {A : Finset ℕ} (hB : StrongB 3 A) :
    (differences A).card = Nat.choose A.card 2 := by
  rw [differences, Finset.card_image_of_injOn (difference_injOn hB)]
  exact Finset.card_product_filter_lt

lemma no_double {A : Finset ℕ} (hB : StrongB 3 A) {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a < b) :
    a + b ≠ c + c := by
  intro heq
  have hm := pair_eq hB ha hb hc hc heq
  have hma : a = c := by
    have : a ∈ ({c,c} : Multiset ℕ) := by rw [← hm]; simp
    simpa using this
  have hmb : b = c := by
    have : b ∈ ({c,c} : Multiset ℕ) := by rw [← hm]; simp
    simpa using this
  omega

/-- Exact description at an exceptional shift.  The exclusion of `x` uses
B₂ also for the repeated pair `{x,x}`. -/
theorem overlap_difference {A : Finset ℕ} (hB : StrongB 3 A) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hyx : y < x) :
    overlap (pairSums A) (x-y) = ((A.erase x).erase y).image (fun c => y+c) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hzt⟩ := mem_overlap.mp hz
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_pairSums.mp hz
    obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_pairSums.mp hzt
    have hm : ({y,u,v} : Multiset ℕ) = {x,a,b} := by
      apply hB
      · simp
      · simp
      · simpa using And.intro hy (And.intro hu hv)
      · simpa using And.intro hx (And.intro ha hb)
      · simp
        omega
    have hym : y = a ∨ y = b := by
      have : y ∈ ({x,a,b} : Multiset ℕ) := by rw [← hm]; simp
      simp at this
      omega
    rcases hym with rfl | rfl
    · apply Finset.mem_image.mpr
      refine ⟨b, ?_, rfl⟩
      have hbx : b ≠ x := by
        intro hbx
        exact no_double hB hu hv hx huv (by omega)
      simp [Finset.mem_erase, hbx, hb, ne_of_gt hab]
    · apply Finset.mem_image.mpr
      refine ⟨a, ?_, by omega⟩
      have hax : a ≠ x := by
        intro hax
        exact no_double hB hu hv hx huv (by omega)
      simp [Finset.mem_erase, hax, ha, ne_of_lt hab]
  · intro hz
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hcy,hcx,hc⟩ := by simpa [Finset.mem_erase, and_assoc] using hc
    apply mem_overlap.mpr
    constructor
    · exact mem_pairSums_of_ne hy hc (Ne.symm hcy)
    · convert mem_pairSums_of_ne hx hc (Ne.symm hcx) using 1; omega

/-- At each positive `A`-difference the overlap is exactly `|A|-2`. -/
theorem card_overlap_of_mem_differences {A : Finset ℕ} (hB : StrongB 3 A) {t : ℕ}
    (ht : t ∈ differences A) : (overlap (pairSums A) t).card = A.card - 2 := by
  obtain ⟨y,hy,x,hx,hyx,rfl⟩ := mem_differences.mp ht
  rw [overlap_difference hB hx hy hyx, Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  have hy' : y ∈ A.erase x := Finset.mem_erase.mpr ⟨ne_of_lt hyx, hy⟩
  have h1 := Finset.card_erase_add_one hx
  have h2 := Finset.card_erase_add_one hy'
  omega

/-- Lower strict pairs participating in a shift. -/
def shiftPairs (A : Finset ℕ) (t : ℕ) : Finset (ℕ × ℕ) :=
  (strictPairs A).filter (fun p => p.1 + p.2 + t ∈ pairSums A)

lemma card_overlap_eq_card_shiftPairs {A : Finset ℕ} (hB : StrongB 3 A) (t : ℕ) :
    (overlap (pairSums A) t).card = (shiftPairs A t).card := by
  have heq : overlap (pairSums A) t =
      (shiftPairs A t).image (fun p => p.1 + p.2) := by
    ext z
    simp only [mem_overlap, Finset.mem_image, shiftPairs, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hzt⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨p, ⟨hp, hzt⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpt⟩, rfl⟩
      exact ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, hpt⟩
  rw [heq]
  apply Finset.card_image_of_injOn
  exact (pair_sum_injOn hB).mono (Finset.filter_subset _ _)

/-- B₃ cancellation with a common summand. The written triples may have
repeated entries: no distinctness assumption is used in this lemma. -/
lemma common_summand {A : Finset ℕ} (hB : StrongB 3 A) {t a c d u v w z : ℕ}
    (ht : 0 < t) (hne : t ∉ differences A)
    (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hz : z ∈ A)
    (he1 : u+v = a+c+t) (he2 : w+z = a+d+t) : c = d := by
  have hm : ({c,w,z} : Multiset ℕ) = {d,u,v} := by
    apply hB
    · simp
    · simp
    · simpa using And.intro hc (And.intro hw hz)
    · simpa using And.intro hd (And.intro hu hv)
    · simp; omega
  have hmem : c = d ∨ c = u ∨ c = v := by
    have : c ∈ ({d,u,v} : Multiset ℕ) := by rw [← hm]; simp
    simpa using this
  rcases hmem with h | h | h
  · exact h
  · exact False.elim (hne (mem_differences.mpr
      ⟨a,ha,v,hv,by omega,by omega⟩))
  · exact False.elim (hne (mem_differences.mpr
      ⟨a,ha,u,hu,by omega,by omega⟩))

/-- At a nonexceptional positive shift, sharing any endpoint forces two
participating strict pairs to be the same. -/
theorem shiftPairs_share {A : Finset ℕ} (hB : StrongB 3 A) {t : ℕ}
    (ht : 0 < t) (hne : t ∉ differences A) {p q : ℕ × ℕ}
    (hp : p ∈ shiftPairs A t) (hq : q ∈ shiftPairs A t)
    (hshare : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  obtain ⟨hp,hpt⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,hqt⟩ := Finset.mem_filter.mp hq
  obtain ⟨ha,hb,hab⟩ := mem_strictPairs.mp hp
  obtain ⟨hc,hd,hcd⟩ := mem_strictPairs.mp hq
  obtain ⟨u,hu,v,hv,huv,he1⟩ := mem_pairSums.mp hpt
  obtain ⟨w,hw,z,hz,hwz,he2⟩ := mem_pairSums.mp hqt
  apply pair_sum_injOn hB hp hq
  dsimp at hshare he1 he2 ⊢
  rcases hshare with h | h | h | h
  · have := common_summand hB ht hne ha hb hd hu hv hw hz he1 (by omega)
    omega
  · have := common_summand hB ht hne ha hb hc hu hv hw hz he1 (by omega)
    omega
  · have := common_summand hB ht hne hb ha hd hu hv hw hz (by omega) (by omega)
    omega
  · have := common_summand hB ht hne hb ha hc hu hv hw hz (by omega) (by omega)
    omega

/-- The positive supports form a matching off the exceptional differences.
This is the denominator-free version of `r(t) ≤ floor(|A|/2)`. -/
theorem two_mul_card_overlap_le {A : Finset ℕ} (hB : StrongB 3 A) {t : ℕ}
    (ht : 0 < t) (hne : t ∉ differences A) :
    2 * (overlap (pairSums A) t).card ≤ A.card := by
  let S := shiftPairs A t
  have hfst : Set.InjOn (fun p : ℕ × ℕ => p.1) S := by
    intro p hp q hq heq
    exact shiftPairs_share hB ht hne hp hq (Or.inl heq)
  have hsnd : Set.InjOn (fun p : ℕ × ℕ => p.2) S := by
    intro p hp q hq heq
    exact shiftPairs_share hB ht hne hp hq (Or.inr (Or.inr (Or.inr heq)))
  have hdis : Disjoint (S.image Prod.fst) (S.image Prod.snd) := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp ha'
    have hpq := shiftPairs_share hB ht hne hp hq (Or.inr (Or.inl heq.symm))
    have hlt := (mem_strictPairs.mp (Finset.mem_filter.mp hp).1).2.2
    rw [← hpq] at heq
    omega
  have hsub : S.image Prod.fst ∪ S.image Prod.snd ⊆ A := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact (mem_strictPairs.mp (Finset.mem_filter.mp hp).1).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      exact (mem_strictPairs.mp (Finset.mem_filter.mp hp).1).2.1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hfst,
    Finset.card_image_of_injOn hsnd] at hcard
  rw [card_overlap_eq_card_shiftPairs hB]
  change 2 * S.card ≤ A.card
  omega


/-- The number of members of a finite family containing a given point. -/
def multiplicity {α ι : Type*} [DecidableEq α] (T : Finset ι)
    (F : ι → Finset α) (x : α) : ℕ :=
  ∑ i ∈ T, if x ∈ F i then 1 else 0

lemma sum_multiplicity {α ι : Type*} [DecidableEq α] (S : Finset α)
    (T : Finset ι) (F : ι → Finset α) (hF : ∀ i ∈ T, F i ⊆ S) :
    ∑ x ∈ S, multiplicity T F x = ∑ i ∈ T, (F i).card := by
  unfold multiplicity
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (hF i hi)]
  simp

lemma sum_multiplicity_sq {α ι : Type*} [DecidableEq α] (S : Finset α)
    (T : Finset ι) (F : ι → Finset α) (hF : ∀ i ∈ T, F i ⊆ S) :
    ∑ x ∈ S, multiplicity T F x ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, (F i ∩ F j).card := by
  unfold multiplicity
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hprod (x : α) :
      (if x ∈ F i then 1 else 0) * (if x ∈ F j then 1 else 0) =
        (if x ∈ F i ∩ F j then 1 else 0 : ℕ) := by
    by_cases hxi : x ∈ F i <;> by_cases hxj : x ∈ F j <;> simp [hxi, hxj]
  simp_rw [hprod]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (hF i hi))]
  simp

/-- A natural-number finite-family form of window Cauchy--Schwarz. -/
theorem finite_family_cauchy {α ι : Type*} [DecidableEq α] (S : Finset α)
    (T : Finset ι) (F : ι → Finset α) (hF : ∀ i ∈ T, F i ⊆ S) :
    (∑ i ∈ T, (F i).card)^2 ≤
      S.card * (∑ i ∈ T, ∑ j ∈ T, (F i ∩ F j).card) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) (multiplicity T F)
  simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one,
    sum_multiplicity S T F hF, sum_multiplicity_sq S T F hF] using h

/-- Translate a set of natural numbers to the right. -/
def translate (B : Finset ℕ) (i : ℕ) : Finset ℕ := B.image (fun b => b+i)

@[simp] lemma card_translate (B : Finset ℕ) (i : ℕ) : (translate B i).card = B.card := by
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.add_right_cancel hab

lemma card_translate_inter (B : Finset ℕ) {i j : ℕ} (hij : i ≤ j) :
    (translate B i ∩ translate B j).card = (overlap B (j-i)).card := by
  have heq : translate B i ∩ translate B j =
      (overlap B (j-i)).image (fun b => b+j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxi,hxj⟩ := Finset.mem_inter.mp hx
      obtain ⟨b,hb,hbi⟩ := Finset.mem_image.mp hxi
      obtain ⟨c,hc,hcj⟩ := Finset.mem_image.mp hxj
      apply Finset.mem_image.mpr
      refine ⟨c,mem_overlap.mpr ⟨hc,?_⟩,hcj⟩
      convert hb using 1; omega
    · intro hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hb,hbt⟩ := mem_overlap.mp hb
      apply Finset.mem_inter.mpr
      constructor
      · exact Finset.mem_image.mpr ⟨b+(j-i),hbt,by omega⟩
      · exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
  rw [heq]
  apply Finset.card_image_of_injective
  intro a b hab
  exact Nat.add_right_cancel hab

/-- Possible exceptional neighbours of an index. Truncated subtraction can
only add harmless extra neighbours, and the cardinality is at most `2|D|`. -/
def badNeighbors (D : Finset ℕ) (i : ℕ) : Finset ℕ :=
  D.image (fun d => i+d) ∪ D.image (fun d => i-d)

lemma card_badNeighbors_le (D : Finset ℕ) (i : ℕ) :
    (badNeighbors D i).card ≤ 2 * D.card := by
  calc
    _ ≤ (D.image (fun d => i+d)).card + (D.image (fun d => i-d)).card :=
      Finset.card_union_le _ _
    _ ≤ D.card + D.card := Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)
    _ = _ := by omega

lemma two_mul_card_translate_inter_le {B D : Finset ℕ} {m : ℕ}
    (hover : ∀ t, 0 < t → 2 * (overlap B t).card ≤ m + if t ∈ D then m else 0)
    (i j : ℕ) :
    2 * (translate B i ∩ translate B j).card ≤
      (if j = i then 2 * B.card else 0) + m +
        if j ∈ badNeighbors D i then m else 0 := by
  by_cases hji : j = i
  · subst j
    simp only [Finset.inter_self, card_translate, ite_true]
    omega
  rcases lt_or_gt_of_ne hji with hji' | hij'
  · rw [Finset.inter_comm, card_translate_inter B hji'.le]
    have h := hover (i-j) (by omega)
    by_cases hd : i-j ∈ D
    · have hj : j ∈ badNeighbors D i := by
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i-j,hd,by omega⟩
      simpa [hji, hj, hd] using h
    · simp only [if_neg hd, add_zero] at h
      simp only [if_neg hji, zero_add]
      omega
  · rw [card_translate_inter B hij'.le]
    have h := hover (j-i) (by omega)
    by_cases hd : j-i ∈ D
    · have hj : j ∈ badNeighbors D i := by
        apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨j-i,hd,by omega⟩
      simpa [hji, hj, hd] using h
    · simp only [if_neg hd, add_zero] at h
      simp only [if_neg hji, zero_add]
      omega

lemma translate_row_bound {B D : Finset ℕ} {m H i : ℕ}
    (hover : ∀ t, 0 < t → 2 * (overlap B t).card ≤ m + if t ∈ D then m else 0)
    (hi : i ∈ Finset.range H) :
    (∑ j ∈ Finset.range H, 2 * (translate B i ∩ translate B j).card) ≤
      2 * B.card + m*H + 2*m*D.card := by
  have hb : ((Finset.range H).filter (fun j => j ∈ badNeighbors D i)).card ≤
      2 * D.card := by
    apply le_trans (Finset.card_le_card (show
      (Finset.range H).filter (fun j => j ∈ badNeighbors D i) ⊆ badNeighbors D i from
        fun j hj => (Finset.mem_filter.mp hj).2))
    exact card_badNeighbors_le D i
  have h := Finset.sum_le_sum (s := Finset.range H)
    (fun j _ => two_mul_card_translate_inter_le hover i j)
  have hdiag : (∑ j ∈ Finset.range H, if j = i then 2 * B.card else 0) =
      2 * B.card := by simp [hi]
  have hbad : (∑ j ∈ Finset.range H, if j ∈ badNeighbors D i then m else 0) =
      ((Finset.range H).filter (fun j => j ∈ badNeighbors D i)).card * m := by
    simp [Finset.filter_mem_eq_inter]
  simp only [Finset.sum_add_distrib, hdiag, hbad, Finset.sum_const,
    Finset.card_range, smul_eq_mul] at h
  have hb' := Nat.mul_le_mul_right m hb
  nlinarith

/-- Generic finite window estimate in natural-number arithmetic. The overlap
hypothesis allows a matching bound `m/2` except at the shifts in `D`. -/
theorem finite_window_bound {B D : Finset ℕ} {M m H : ℕ}
    (hB : B ⊆ Finset.Icc 0 M)
    (hover : ∀ t, 0 < t → 2 * (overlap B t).card ≤ m + if t ∈ D then m else 0) :
    2 * H^2 * B.card^2 ≤
      (M+H) * (2*H*B.card + m*H^2 + 2*m*D.card*H) := by
  have hsub : ∀ i ∈ Finset.range H, translate B i ⊆ Finset.range (M+H) := by
    intro i hi z hz
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    have hbM := (Finset.mem_Icc.mp (hB hb)).2
    simp only [Finset.mem_range] at hi ⊢
    omega
  have hC := finite_family_cauchy (Finset.range (M+H)) (Finset.range H)
    (translate B) hsub
  simp only [card_translate, Finset.sum_const, Finset.card_range, smul_eq_mul] at hC
  have hE : 2 * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      (translate B i ∩ translate B j).card) ≤
        2*H*B.card + m*H^2 + 2*m*D.card*H := by
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range H, (2 * B.card + m*H + 2*m*D.card) :=
        Finset.sum_le_sum (fun i hi => translate_row_bound hover hi)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  calc
    2 * H^2 * B.card^2 = 2 * (H * B.card)^2 := by ring
    _ ≤ 2 * ((M+H) * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        (translate B i ∩ translate B j).card)) := Nat.mul_le_mul_left 2 hC
    _ = (M+H) * (2 * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        (translate B i ∩ translate B j).card)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (M+H) hE

/-- A uniform finite stronger upper bound. This holds for every natural window
length, even `H = 0`, and every cardinality, so in particular for `H ≥ 1` and
`|A| ≥ 3`. It is the integer-multiplied finite inequality, not an asymptotic
settlement. -/
theorem uniform_bound {A : Finset ℕ} {n H : ℕ}
    (hA : A ⊆ Finset.Icc 0 n) (hB : StrongB 3 A) :
    2 * H^2 * (Nat.choose A.card 2)^2 ≤
      (2*n+H) * (2*H*Nat.choose A.card 2 + A.card*H^2 +
        2*A.card*Nat.choose A.card 2*H) := by
  have hP : pairSums A ⊆ Finset.Icc 0 (2*n) := by
    intro z hz
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_pairSums.mp hz
    have ha' := (Finset.mem_Icc.mp (hA ha)).2
    have hb' := (Finset.mem_Icc.mp (hA hb)).2
    apply Finset.mem_Icc.mpr
    omega
  have hover : ∀ t, 0 < t → 2 * (overlap (pairSums A) t).card ≤
      A.card + if t ∈ differences A then A.card else 0 := by
    intro t ht
    by_cases hd : t ∈ differences A
    · rw [card_overlap_of_mem_differences hB hd, if_pos hd]
      omega
    · rw [if_neg hd, add_zero]
      exact two_mul_card_overlap_le hB ht hd
  have hw := finite_window_bound (H := H) hP hover
  simpa only [card_pairSums hB, card_differences hB] using hw

private lemma choose_two_identity (m : ℕ) :
    2 * Nat.choose m 2 + m = m ^ 2 := by
  cases m with
  | zero => simp
  | succ k =>
    have h := Nat.add_one_mul_choose_eq k 1
    simp only [Nat.choose_one_right] at h
    change 2 * Nat.choose (k + 1) 2 + (k + 1) = (k + 1) ^ 2
    nlinarith

/-- A parameterized finite cubic bound obtained by taking a window of length `k * m²`. -/
theorem scaled_bound {A : Finset ℕ} {N k : ℕ}
    (hk : 0 < k) (hA : A ⊆ Finset.Icc 0 N) (hB : BoseChowla.StrongB 3 A) :
    k * A.card ^ 3 ≤ 4 * (k + 1) * N + 2 * k * (k + 2) * A.card ^ 2 := by
  by_cases hm : A.card = 0
  · simp [hm]
  have hmR : (0 : ℝ) < A.card := by exact_mod_cast (Nat.pos_of_ne_zero hm)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) ≤ N := by positivity
  have hbR : (Nat.choose A.card 2 : ℝ) = ((A.card : ℝ) ^ 2 - A.card) / 2 := by
    have h : 2 * (Nat.choose A.card 2 : ℝ) + A.card = (A.card : ℝ) ^ 2 := by
      exact_mod_cast choose_two_identity A.card
    linarith
  have hw := BoseChowla.PairWindows.uniform_bound (H := k * A.card ^ 2) hA hB
  have hwR : 2 * ((k : ℝ) * A.card ^ 2)^2 * (Nat.choose A.card 2 : ℝ)^2 ≤
      (2 * N + (k : ℝ) * A.card ^ 2) *
        (2 * ((k : ℝ) * A.card ^ 2) * Nat.choose A.card 2 +
        A.card * ((k : ℝ) * A.card ^ 2)^2 +
        2 * A.card * (Nat.choose A.card 2 : ℝ) * ((k : ℝ) * A.card ^ 2)) := by
    exact_mod_cast hw
  rw [hbR] at hwR
  have hpos : 0 ≤ 2 * (k : ℝ) * A.card ^ 3 * (2 * N + (k : ℝ) * A.card ^ 2) := by
    positivity
  have hlarge : ((k : ℝ) * A.card ^ 5) *
      ((k : ℝ) * A.card * ((A.card : ℝ) - 1)^2) ≤
      ((k : ℝ) * A.card ^ 5) * (2 * (k + 1) * (2 * N + (k : ℝ) * A.card ^ 2)) := by
    nlinarith only [hwR, hpos]
  have hsmall := le_of_mul_le_mul_left hlarge
    (show (0 : ℝ) < (k : ℝ) * A.card ^ 5 by positivity)
  have hres : (k : ℝ) * A.card ^ 3 ≤
      4 * (k + 1) * N + 2 * k * (k + 2) * (A.card : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hkR.le hmR.le]
  exact_mod_cast hres

end PairWindows
end BoseChowla
