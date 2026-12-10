import Submission.Wire

/-! Lifting a modular row to positive weights with distinct subset sums. -/

namespace ErdosWire

/-- A zero relation on the wrapped weights gives a multiple `q * k` on the
original row. The budget on the quotients forces this multiple to be zero. -/
private theorem wrapped_zero {b l : ℕ} (B : Fin b → ℤ) {q : ℤ} (hq : 0 < q)
    (hB : ∀ i, 0 ≤ B i) (hbudget : (∑ i, B i / q) < (l : ℤ) - 1)
    (e : Fin b → ℤ) (he : ∀ i, |e i| ≤ 1)
    (hrow : ∀ k : ℤ, (∑ i, B i * e i) = q * k →
      (∑ i, e i) = (l : ℤ) * k ∧ (k = 0 → ∀ i, e i = 0))
    (hz : (∑ i, (q - B i % q) * e i) = 0) : ∀ i, e i = 0 := by
  let t (i : Fin b) := B i / q
  have ht (i) : 0 ≤ t i := Int.ediv_nonneg (hB i) hq.le
  let k := ∑ i, (1 + t i) * e i
  have hdecomp (i) : q * (1 + t i) - (q - B i % q) = B i := calc
    q * (1 + t i) - (q - B i % q) = B i % q + q * t i := by ring
    _ = B i := Int.emod_add_mul_ediv _ _
  have hBk : (∑ i, B i * e i) = q * k := calc
    (∑ i, B i * e i) = ∑ i, (q * ((1 + t i) * e i) - (q - B i % q) * e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_assoc, ← sub_mul, hdecomp]
    _ = q * k := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, sub_zero]
  obtain ⟨hs, hzero⟩ := hrow k hBk
  apply hzero
  have hk : k = (∑ i, e i) + ∑ i, t i * e i := by
    simp [k, add_mul, Finset.sum_add_distrib]
  have hcharge : ((l : ℤ) - 1) * k = -(∑ i, t i * e i) := by
    rw [sub_mul, one_mul, ← hs, hk]
    abel
  have hsmall : |((l : ℤ) - 1) * k| < (l : ℤ) - 1 := calc
    |((l : ℤ) - 1) * k| = |∑ i, t i * e i| := by rw [hcharge, abs_neg]
    _ ≤ ∑ i, |t i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t i := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (ht i)]
      simpa using mul_le_mul_of_nonneg_left (he i) (ht i)
    _ < (l : ℤ) - 1 := hbudget
  have hfactor : 0 ≤ (l : ℤ) - 1 :=
    (Finset.sum_nonneg fun i _ => ht i).trans hbudget.le
  by_contra hk0
  rw [abs_mul, abs_of_nonneg hfactor] at hsmall
  have hlarge : (l : ℤ) - 1 ≤ ((l : ℤ) - 1) * |k| := by
    simpa using mul_le_mul_of_nonneg_left (Int.one_le_abs hk0) hfactor
  exact (not_lt_of_ge hlarge) hsmall

/-- Equal subset sums give a ternary zero relation by subtracting the two
membership indicators. -/
private theorem index_sum_injective {b : ℕ} (v : Fin b → ℕ)
    (hzero : ∀ e : Fin b → ℤ, (∀ i, |e i| ≤ 1) →
      (∑ i, (v i : ℤ) * e i) = 0 → ∀ i, e i = 0) :
    Function.Injective (fun S : Finset (Fin b) => S.sum v) := by
  intro S T hST
  change S.sum v = T.sum v at hST
  have hcast : (∑ i ∈ S, (v i : ℤ)) = ∑ i ∈ T, (v i : ℤ) := by exact_mod_cast hST
  let e (i : Fin b) := (if i ∈ S then (1 : ℤ) else 0) - (if i ∈ T then 1 else 0)
  have he (i) : |e i| ≤ 1 := by
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [e, hs, ht]
  have hz : (∑ i, (v i : ℤ) * e i) = 0 := by
    simp only [e, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_mem_eq, hcast, sub_self]
  ext i
  have hi := hzero e he hz i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [e, hs, ht] at hi ⊢

/-- Wrap the row entries to `q - B i % q` in `[1, q]`. Their image has `b`
elements and its subset sums are distinct. -/
theorem lift_row {b : ℕ} (B : Fin b → ℤ) (q : ℤ) (hq : 0 < q) (l : ℕ)
    (hB : ∀ i, 0 ≤ B i)
    (hid : ∀ (e : Fin b → ℤ), (∀ i, |e i| ≤ 1) → ∀ k : ℤ,
      (∑ i, B i * e i) = q * k →
        ((∑ i, e i) = (l : ℤ) * k ∧ (k = 0 → ∀ i, e i = 0)))
    (hbudget : (∑ i, B i / q) < (l : ℤ) - 1) :
    ∃ A : Finset ℕ, A.card = b ∧ A ⊆ Finset.Icc 1 q.toNat ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective := by
  let v (i : Fin b) := (q - B i % q).toNat
  have hpos (i) : 0 < q - B i % q := sub_pos.mpr (Int.emod_lt_of_pos _ hq)
  have hval (i) : (v i : ℤ) = q - B i % q := Int.toNat_of_nonneg (hpos i).le
  have hsub := index_sum_injective v (by
    intro e he hz
    simp only [hval] at hz
    exact wrapped_zero B hq hB hbudget e he (hid e he) hz)
  have hv : Function.Injective v := by
    intro i j hij
    apply Finset.singleton_inj.mp
    apply hsub
    simpa using hij
  refine ⟨Finset.univ.image v, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hv]
    simp
  · refine Finset.image_subset_iff.mpr fun i _ => Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Int.pos_iff_toNat_pos.mp (hpos i)
    · exact Int.toNat_le_toNat (sub_le_self _ (Int.emod_nonneg _ hq.ne'))
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ hsum
    apply Subtype.ext
    change S.sum id = T.sum id at hsum
    obtain ⟨S', rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨T', rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
    have hidx : S' = T' := hsub (by simpa only [Finset.sum_image hv.injOn, id_eq] using hsum)
    exact congrArg (Finset.image v) hidx

end ErdosWire
