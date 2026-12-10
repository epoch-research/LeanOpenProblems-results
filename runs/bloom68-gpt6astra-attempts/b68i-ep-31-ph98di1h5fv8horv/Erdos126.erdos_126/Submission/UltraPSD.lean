import Submission.Kernel

/-!
# Positive semidefiniteness of ultrametric similarity kernels

An equality kernel is a disjoint union of all-ones blocks.  The same holds for
any symmetric, transitive relation, with zero rows outside its reflexive part.
A nonnegative finite ultrametric similarity is a nonnegative linear combination
of such threshold kernels.  We implement the decomposition by induction on its
finite set of positive values, removing the largest level at each step.
-/

namespace SumPrime

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The equality kernel of an arbitrary map is positive semidefinite. -/
theorem eq_kernel_psd {α : Type*} [DecidableEq α] (t : ι → α) :
    PSD (fun i j => if t i = t j then 1 else 0) := by
  classical
  intro x
  have hquad :
      quad (fun i j => if t i = t j then 1 else 0) x =
        ∑ a ∈ Finset.univ.image t, (∑ i ∈ Finset.univ with t i = a, x i) ^ 2 := by
    unfold quad
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) => Finset.mem_image_of_mem t (Finset.mem_univ i))]
    apply Finset.sum_congr rfl
    intro a ha
    calc
      (∑ i ∈ Finset.univ with t i = a,
          ∑ j, x i * x j * (if t i = t j then 1 else 0)) =
          ∑ i ∈ Finset.univ with t i = a,
            x i * (∑ j ∈ Finset.univ with t j = a, x j) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hia : t i = a := (Finset.mem_filter.mp hi).2
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hja : t j = a
        · simp [hia, hja]
        · simp [hia, hja, Ne.symm hja]
      _ = (∑ i ∈ Finset.univ with t i = a, x i) ^ 2 := by
        rw [← Finset.sum_mul, pow_two]
  rw [hquad]
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

/-- Even without reflexivity, a symmetric and transitive relation has a PSD
indicator kernel.  Its nonzero rows form equivalence-class all-ones blocks. -/
theorem partial_equivalence_kernel_psd (R : ι → ι → Prop) [DecidableRel R]
    (hsymm : ∀ ⦃i j⦄, R i j → R j i)
    (htrans : ∀ ⦃i j k⦄, R i j → R j k → R i k) :
    PSD (fun i j => if R i j then 1 else 0) := by
  classical
  let S : Setoid ι :=
    { r := fun i j => i = j ∨ R i j
      iseqv :=
        { refl := fun i => Or.inl rfl
          symm := by
            intro i j hij
            rcases hij with hij | hij
            · exact Or.inl hij.symm
            · exact Or.inr (hsymm hij)
          trans := by
            intro i j k hij hjk
            rcases hij with rfl | hij
            · exact hjk
            rcases hjk with rfl | hjk
            · exact Or.inr hij
            · exact Or.inr (htrans hij hjk) } }
  let t : ι → Quotient S := Quotient.mk S
  intro x
  let y : ι → ℝ := fun i => if R i i then x i else 0
  have hxy :
      quad (fun i j => if R i j then 1 else 0) x =
        quad (fun i j => if t i = t j then 1 else 0) y := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : R i j
    · have hii : R i i := htrans hij (hsymm hij)
      have hjj : R j j := htrans (hsymm hij) hij
      have ht : t i = t j := Quotient.sound (Or.inr hij)
      simp [y, hij, hii, hjj, ht]
    · by_cases ht : t i = t j
      · have heq : i = j := by
          rcases (Quotient.exact ht : i = j ∨ R i j) with heq | hr
          · exact heq
          · exact (hij hr).elim
        subst j
        simp [y, hij]
      · simp [hij, ht]
  rw [hxy]
  exact eq_kernel_psd t y

/-- The indicator kernel of an equivalence relation is positive semidefinite. -/
theorem equivalence_kernel_psd (R : ι → ι → Prop) [DecidableRel R]
    (hR : Equivalence R) : PSD (fun i j => if R i j then 1 else 0) :=
  partial_equivalence_kernel_psd R (fun {_ _} h => hR.symm h)
    (fun {_ _ _} h₁ h₂ => hR.trans h₁ h₂)

/-- Every threshold of an ultrametric similarity is a PSD block kernel. -/
theorem ultra_threshold_psd (K : ι → ι → ℝ) (hK : Ultra K) (a : ℝ) :
    PSD (fun i j => if a ≤ K i j then 1 else 0) := by
  classical
  apply partial_equivalence_kernel_psd
  · intro i j hij
    simpa only [hK.symm j i] using hij
  · intro i j k hij hjk
    exact (le_min hij hjk).trans (hK.triangle i k j)

omit [Fintype ι] in
private theorem ultra_cap (K : ι → ι → ℝ) (hK : Ultra K)
    (b : ℝ) (hb : 0 ≤ b) : Ultra (fun i j => min (K i j) b) where
  symm i j := by rw [hK.symm i j]
  nonneg i j := le_min (hK.nonneg i j) hb
  diag i j := min_le_min_right b (hK.diag i j)
  triangle i j k := by
    apply le_min
    · exact (min_le_min (min_le_left _ _) (min_le_left _ _)).trans (hK.triangle i j k)
    · exact (min_le_left _ _).trans (min_le_right _ _)

/-- Induction on the positive levels, with zero always allowed as a kernel value. -/
private theorem ultra_psd_of_levels (s : Finset ℝ) :
    (∀ a ∈ s, 0 < a) →
      ∀ K : ι → ι → ℝ, Ultra K → (∀ i j, K i j ∈ insert 0 s) → PSD K := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
      intro hs K hK hvalues x
      have hzero : ∀ i j, K i j = 0 := by
        intro i j
        simpa using hvalues i j
      simp [quad, hzero]
  | insert a s hmax ih =>
      intro hs K hK hvalues
      have ha : 0 < a := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ c ∈ s, 0 < c := fun c hc => hs c (Finset.mem_insert_of_mem hc)
      let u : Finset ℝ := insert 0 s
      have hu : u.Nonempty := ⟨0, Finset.mem_insert_self 0 s⟩
      let b : ℝ := u.max' hu
      have hbmem : b ∈ u := Finset.max'_mem u hu
      have hb : 0 ≤ b := Finset.le_max' u 0 (Finset.mem_insert_self 0 s)
      have hba : b < a := by
        apply (Finset.max'_lt_iff u hu).mpr
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc
        · exact ha
        · exact hmax c hc
      have hle : ∀ c ∈ u, c ≤ b := fun c hc => Finset.le_max' u c hc
      let L : ι → ι → ℝ := fun i j => min (K i j) b
      have hLvalues : ∀ i j, L i j ∈ insert 0 s := by
        intro i j
        rcases Finset.mem_insert.mp (hvalues i j) with hz | hv
        · simp [L, hz, min_eq_left hb]
        rcases Finset.mem_insert.mp hv with heq | hv
        · simpa [L, heq, min_eq_right hba.le, u] using hbmem
        · have hkb : K i j ≤ b := hle _ (Finset.mem_insert_of_mem hv)
          simpa [L, min_eq_left hkb] using (Finset.mem_insert_of_mem (b := 0) hv)
      have hL : PSD L := ih hs' L (ultra_cap K hK b hb) hLvalues
      have hdecomp : ∀ i j,
          K i j = L i j + (a - b) * (if a ≤ K i j then 1 else 0) := by
        intro i j
        rcases Finset.mem_insert.mp (hvalues i j) with hz | hv
        · simp [L, hz, min_eq_left hb, not_le.mpr ha]
        rcases Finset.mem_insert.mp hv with heq | hv
        · simp [L, heq, min_eq_right hba.le]
        · have hka : K i j < a := hmax _ hv
          have hkb : K i j ≤ b := hle _ (Finset.mem_insert_of_mem hv)
          simp [L, min_eq_left hkb, not_le.mpr hka]
      intro x
      have hquad :
          quad K x = quad L x +
            (a - b) * quad (fun i j => if a ≤ K i j then 1 else 0) x := by
        calc
          quad K x = ∑ i, ∑ j,
              x i * x j * (L i j + (a - b) * (if a ≤ K i j then 1 else 0)) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact congrArg (fun z => x i * x j * z) (hdecomp i j)
          _ = _ := by
            simp only [quad, mul_add, Finset.sum_add_distrib]
            congr 1
            simp only [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            ring
      rw [hquad]
      exact add_nonneg (hL x)
        (mul_nonneg (sub_nonneg.mpr hba.le) (ultra_threshold_psd K hK a x))

/-- Every finite nonnegative ultrametric similarity kernel is positive semidefinite. -/
theorem ultra_psd (K : ι → ι → ℝ) (hK : Ultra K) : PSD K := by
  classical
  let s : Finset ℝ := ((Finset.univ : Finset (ι × ι)).image fun p => K p.1 p.2).erase 0
  apply ultra_psd_of_levels s
  · intro a ha
    obtain ⟨ha0, ha⟩ := Finset.mem_erase.mp ha
    obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp ha
    exact lt_of_le_of_ne (hK.nonneg i j) (Ne.symm ha0)
  · exact hK
  · intro i j
    by_cases hzero : K i j = 0
    · simp [hzero]
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hzero, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)

/-- The minimum of two nonnegative real features defines a PSD kernel. -/
theorem min_real_psd (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) :
    PSD (fun i j => min (t i) (t j)) := by
  apply ultra_psd
  exact
    { symm := fun i j => min_comm _ _
      nonneg := fun i j => le_min (ht i) (ht j)
      diag := fun i j => by simp
      triangle := fun i j k =>
        le_min ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_right _ _).trans (min_le_right _ _)) }

/-- The natural-number minimum kernel used in the valuation baseline is PSD. -/
theorem min_psd (t : ι → ℕ) :
    PSD (fun i j => (min (t i) (t j) : ℝ)) := by
  simpa only [Nat.cast_min] using
    min_real_psd (fun i => (t i : ℝ)) (fun i => Nat.cast_nonneg _)

end SumPrime
