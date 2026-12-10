import Submission.LinearRemovalCount

/-!
# Cleaning the regular partition

We discard boxes of volume less than `τ |X|³`, irregular boxes, and boxes
whose scalar model is less than `δ`. A surviving map selects a regular part
tuple: any used vertex part has size at least `τ |X|`, since the other two
parts have size at most `|X|`. Isolated roles can use the entire vertex set.
-/

namespace Shadow713.LinearRemoval
open Finset Function
noncomputable section
universe u

open scoped Classical in
/-- Labeled homomorphisms into row-specific relations on ordered triples. -/
def Homs {m v : ℕ} {X : Type*} [Fintype X] (r : Fin m → Triple (Fin v))
    (E : Fin m → Finset (Triple X)) : Finset (Fin v → X) :=
  univ.filter fun x ↦ ∀ i, x ∘ r i ∈ E i

@[simp] theorem mem_Homs {m v : ℕ} {X : Type*} [Fintype X] {r : Fin m → Triple (Fin v)}
    {E : Fin m → Finset (Triple X)} {x} : x ∈ Homs r E ↔ ∀ i, x ∘ r i ∈ E i := by
  simp [Homs]

private def Good {X : Type*} (E : Finset (Triple X)) (P : Fin 3 → Finset X) (d η δ a : ℝ) :=
  a ≤ (box P).card ∧ Regular (bit E) P d η ∧ δ ≤ d

open scoped Classical in
private def del {m k : ℕ} {X : Type*} [Fintype X] (E : Fin m → Finset (Triple X))
    (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ) (η δ a : ℝ) (i : Fin m) :=
  (E i).filter fun x ↦ ¬Good (E i) (part p ∘ (p ∘ x)) (d i (p ∘ x)) η δ a

open scoped Classical in
private theorem box_cost {X : Type*} (E : Finset (Triple X)) (P : Fin 3 → Finset X)
    (d η δ a : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    (∑ x ∈ box P, if Good E P d η δ a then 0 else bit E x) ≤
      a + badWeight (bit E) P d η + (δ+η)*(box P).card := by
  classical
  have hv : 0 ≤ ((box P).card : ℝ) := by positivity
  have hbad : 0 ≤ badWeight (bit E) P d η := by unfold badWeight; split <;> positivity
  have hden := mul_nonneg (add_nonneg hδ hη) hv
  have hcard : (∑ x ∈ box P, bit E x) ≤ (box P).card := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := box P) fun x _ ↦ (bit_mem E x).2
  by_cases hg : Good E P d η δ a
  · simp only [if_pos hg, sum_const_zero]; linarith
  simp only [if_neg hg]
  by_cases hb : a ≤ (box P).card
  · by_cases hr : Regular (bit E) P d η
    · have hd : d < δ := lt_of_not_ge fun h ↦ hg ⟨hb, hr, h⟩
      have hh := (abs_le.mp (hr P (fun _ ↦ Subset.rfl))).2
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hh
      nlinarith only [hh, mul_le_mul_of_nonneg_right hd.le hv, hbad, ha]
    · rw [badWeight, if_neg hr]; linarith
  · linarith

private theorem sum_box_vol {X : Type*} [Fintype X] {k : ℕ} (p : X → Fin k) :
    (∑ c : Triple (Fin k), ((box (part p ∘ c)).card : ℝ)) = (Fintype.card X : ℝ)^3 := by
  simpa only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow] using sum_boxes (I := Fin 3) p (fun _ ↦ (1:ℝ))

private theorem del_cost {m k : ℕ} {X : Type*} [Fintype X] (E : Fin m → Finset (Triple X))
    (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ) (η δ a : ℝ)
    (hη : 0 ≤ η) (hδ : 0 ≤ δ) (ha : 0 ≤ a) :
    (∑ i, ((del E p d η δ a i).card : ℝ)) ≤ m*k^3*a +
      badMass (fun i ↦ bit (E i)) p d η + m*(δ+η)*(Fintype.card X : ℝ)^3 := by
  classical
  let D := del E p d η δ a
  have hbit (i : Fin m) : (∑ x, bit (D i) x) = (D i).card := by
    simp [bit]
  have hloc (i : Fin m) (c : Triple (Fin k)) :
      (∑ x ∈ box (part p ∘ c), bit (D i) x) ≤
      a + badWeight (bit (E i)) (part p ∘ c) (d i c) η + (δ+η)*(box (part p ∘ c)).card := by
    apply le_trans (le_of_eq ?_) (box_cost (E i) (part p ∘ c) (d i c) η δ a hη hδ ha)
    apply sum_congr rfl; intro x hx
    have hc : p ∘ x = c := funext fun j ↦ (mem_part (p := p)).mp (mem_box.mp hx j)
    by_cases hg : Good (E i) (part p ∘ c) (d i c) η δ a <;> simp [D, del, bit, hc, hg]
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun c _ ↦ hloc i c
  simp only [sum_boxes, hbit, sum_add_distrib, ← mul_sum, sum_box_vol, sum_const, nsmul_eq_mul,
    card_univ, Triple, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  unfold badMass
  dsimp only [D] at h
  linarith only [h]

private theorem box_le_part {X : Type*} [Fintype X] (P : Fin 3 → Finset X) (j : Fin 3) :
    ((box P).card : ℝ) ≤ (P j).card * (Fintype.card X : ℝ)^2 := by
  have h : ∏ i ∈ univ.erase j, (P i).card ≤ (Fintype.card X)^2 := by
    have hh := (univ.erase j).prod_le_pow_card (fun i ↦ (P i).card) (Fintype.card X)
      (fun i _ ↦ card_le_univ _)
    simpa using hh
  rw [card_box, ← mul_prod_erase _ _ (mem_univ j)]
  exact_mod_cast Nat.mul_le_mul_left (P j).card h

private theorem count_good {m v k : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (r : Fin m → Triple (Fin v)) (hr : Linear r) (E : Fin m → Finset (Triple X))
    (p : X → Fin k) (d : Fin m → Triple (Fin k) → ℝ) (η δ τ : ℝ)
    (hδ : δ ∈ Set.Icc 0 1) (hτ : τ ∈ Set.Icc 0 1) (hη : 0 ≤ η)
    (herr : δ^m/2 ≤ δ^m-m*η) (c : Fin v → Fin k)
    (hg : ∀ i, Good (E i) (part p ∘ (c ∘ r i)) (d i (c ∘ r i)) η δ
      (τ*(Fintype.card X : ℝ)^3)) :
    (δ^m/2 * τ^v) * (Fintype.card X : ℝ)^v ≤ (Homs r E).card := by
  classical
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := X)
  let used (j : Fin v) := ∃ i l, r i l = j
  let P (j : Fin v) := if used j then part p (c j) else univ
  have hrow (i : Fin m) : P ∘ r i = part p ∘ (c ∘ r i) := by
    ext j : 1
    exact if_pos (show used (r i j) from ⟨i,j,rfl⟩)
  have hpart (j : Fin v) : τ*n ≤ (P j).card := by
    by_cases hj : used j
    · obtain ⟨i,l,he⟩ := hj
      have hbox := (hg i).1.trans (box_le_part (part p ∘ (c ∘ r i)) l)
      change τ*n^3 ≤ (part p (c (r i l))).card*n^2 at hbox
      rw [he, show n^3 = n*n^2 by ring, ← mul_assoc] at hbox
      simpa only [P, if_pos (show used j from ⟨i,l,he⟩)] using
        (le_of_mul_le_mul_right hbox (pow_pos hn 2))
    · simpa only [P, if_neg hj, card_univ, one_mul, n] using mul_le_mul_of_nonneg_right hτ.2 hn.le
  have hvol : (τ*n)^v ≤ (box P).card := by
    rw [card_box, Nat.cast_prod]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      prod_le_prod (s := univ) (fun _ _ ↦ mul_nonneg hτ.1 hn.le) (fun j _ ↦ hpart j)
  have hcount := count_regular P r hr E (fun i ↦ d i (c ∘ r i)) δ η hδ hη
    (fun i ↦ (hg i).2.2) (fun i ↦ hrow i ▸ (hg i).2.1)
  have hsub : On P r E univ ⊆ Homs r E := by
    intro x hx; exact mem_Homs.mpr fun i ↦ (mem_filter.mp hx).2 i (mem_univ i)
  have hnδ : 0 ≤ δ^m/2 := by exact div_nonneg (pow_nonneg hδ.1 _) (by norm_num)
  calc _ = δ^m/2 * (τ*n)^v := by rw [mul_pow, ← mul_assoc]
       _ ≤ (δ^m-m*η) * (box P).card := mul_le_mul herr hvol (pow_nonneg (mul_nonneg hτ.1 hn.le) _)
         (hnδ.trans herr)
       _ ≤ _ := hcount.trans (by exact_mod_cast card_le_card hsub)

open scoped Classical in
/-- **Linear triple removal**, partite deletion form. For few labeled
homomorphisms, deleting at most `ε |X|³` triples **in total over the rows**
destroys every homomorphism. Labels in different roles need not be distinct.
The constant is uniform in the finite nonempty host and its relations. -/
theorem partite_removal {m v : ℕ} (r : Fin m → Triple (Fin v)) (hr : Linear r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Type u) [Fintype X] [Nonempty X] (E : Fin m → Finset (Triple X)),
      ((Homs r E).card : ℝ) < c * (Fintype.card X : ℝ)^v →
      ∃ D : Fin m → Finset (Triple X), (∀ i, D i ⊆ E i) ∧
        (∑ i, ((D i).card : ℝ)) ≤ ε * (Fintype.card X : ℝ)^3 ∧
        Homs r (fun i ↦ E i \ D i) = ∅ := by
  classical
  let M : ℝ := (m:ℝ)+1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ := min 1 (ε/(4*M))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 := min_le_left ..
  have hbudget : (3*m+1)*δ ≤ ε := by
    have hb := (le_div_iff₀ (show 0 < 4*M by positivity)).mp (min_le_right 1 (ε/(4*M)))
    change δ*(4*M) ≤ ε at hb
    dsimp only [M] at hb
    nlinarith only [hb,hδ, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hδ.le]
  let η := min δ (δ^m/(2*M))
  have hη : 0 < η := lt_min hδ (by positivity)
  have hη' : η ≤ δ := min_le_left ..
  have herr : δ^m/2 ≤ δ^m-m*η := by
    have hb := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (min_le_right δ (δ^m/(2*M)))
    change η*(2*M) ≤ δ^m at hb
    dsimp only [M] at hb
    nlinarith only [hη,hb]
  obtain ⟨K,hK,hreg⟩ := regularize.{u} m η δ hη hδ
  have hK' : 1 ≤ (K : ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ K from hK))
  let τ := δ/(K : ℝ)^3
  have hτ : 0 < τ := div_pos hδ (by linarith only [hK'])
  have hτ' : τ ≤ 1 := (div_le_one (by linarith only [hK'])).mpr (hδ'.trans hK')
  have hτK : τ*(K : ℝ)^3 = δ := div_mul_cancel₀ _ (by linarith only [hK'])
  refine ⟨δ^m/2 * τ^v, by positivity, ?_⟩
  intro X _ _ E hfew
  obtain ⟨k,p,d,hk,_,hb⟩ := hreg X (fun i ↦ bit (E i)) (fun i ↦ bit_mem (E i))
  let n : ℝ := Fintype.card X
  let a := τ*n^3
  let D := del E p d η δ a
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 ≤ a := mul_nonneg hτ.le (pow_nonneg hn _)
  refine ⟨D, fun _ ↦ filter_subset .., ?_, ?_⟩
  · have hk' : (k : ℝ)^3 ≤ (K : ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left hk 3
    have hs := del_cost E p d η δ a hη.le hδ.le ha
    change (∑ i, ((D i).card : ℝ)) ≤ _ at hs
    calc _ ≤ m*(k:ℝ)^3*a + badMass (fun i ↦ bit (E i)) p d η + m*(δ+η)*n^3 := hs
         _ ≤ m*(K:ℝ)^3*a + δ*n^3 + m*(δ+δ)*n^3 := by
           gcongr
         _ = (3*m+1)*δ*n^3 := by dsimp only [a]; linear_combination (m:ℝ)*n^3*hτK
         _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (pow_nonneg hn 3)
  · apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hg (i) : Good (E i) (part p ∘ ((p ∘ x) ∘ r i)) (d i ((p ∘ x) ∘ r i)) η δ a := by
      obtain ⟨he,hnot⟩ := mem_sdiff.mp (mem_Homs.mp hx i)
      by_contra h
      exact hnot (mem_filter.mpr ⟨he,h⟩)
    exact hfew.not_ge (count_good r hr E p d η δ τ ⟨hδ.le,hδ'⟩ ⟨hτ.le,hτ'⟩ hη.le herr (p ∘ x) hg)

end
end Shadow713.LinearRemoval
