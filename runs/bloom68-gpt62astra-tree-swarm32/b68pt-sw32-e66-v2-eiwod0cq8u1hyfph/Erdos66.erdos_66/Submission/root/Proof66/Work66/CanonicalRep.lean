import FormalConjecturesUtil

/-! Relating canonical (strictly unordered) representations to the convolution in Erdős 66. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Finset Filter AdditiveCombinatorics
open scoped Topology

/-- Strict early summands in representations; `a` identifies the entire pair `(a,n-a)`. -/
noncomputable def canonical (A : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical exact (range (n+1)).filter (fun a ↦ a < n-a ∧ a ∈ A ∧ n-a ∈ A)

@[simp] theorem mem_canonical {a n : ℕ} {A : Set ℕ} :
    a ∈ canonical A n ↔ a < n-a ∧ a ∈ A ∧ n-a ∈ A := by
  classical
  simp only [canonical,mem_filter,mem_range]
  exact ⟨And.right, fun h ↦ ⟨by omega, h⟩⟩

/-- The single diagonal pair is deliberately bounded rather than evaluated, so the result
immediately applies without a parity assumption on the target. -/
theorem canonical_sumRep (A : Set ℕ) (n : ℕ) :
    2 * (canonical A n).card ≤ sumRep A n ∧ sumRep A n ≤ 2 * (canonical A n).card + 1 := by
  classical
  let R := (Finset.HasAntidiagonal.antidiagonal n).filter (fun p : ℕ × ℕ ↦ p.1∈A ∧ p.2∈A)
  have memR {a b : ℕ} : (a,b) ∈ R ↔ a+b=n ∧ a∈A ∧ b∈A := by simp [R]
  let B := R.filter fun p ↦ p.1 < p.2
  let C := R.filter fun p ↦ ¬ p.1 < p.2
  let G := C.filter fun p ↦ p.2 < p.1
  let D := C.filter fun p ↦ ¬ p.2 < p.1
  have hs₁ : B.card + C.card = R.card := card_filter_add_card_filter_not _
  have hs₂ : G.card + D.card = C.card := card_filter_add_card_filter_not _
  have hsmall : B.card = (canonical A n).card := by
    apply card_bij' (fun p _ ↦ p.1) (fun a _ ↦ (a,n-a))
    · rintro ⟨a,b⟩ h
      obtain ⟨hm,hab⟩ := mem_filter.mp h
      obtain ⟨hn,ha,hb⟩ := memR.mp hm
      have he : n-a=b := by omega
      exact mem_canonical.mpr (by simpa [he] using And.intro hab (And.intro ha hb))
    · intro a ha
      obtain ⟨ht,ha,hb⟩ := mem_canonical.mp ha
      exact mem_filter.mpr ⟨memR.mpr ⟨by omega,ha,hb⟩,ht⟩
    · rintro ⟨a,b⟩ h
      have hn := (memR.mp (mem_filter.mp h).1).1
      dsimp; congr 1; omega
    · simp
  have hsym : B.card = G.card := by
    refine card_bij' (fun p _ ↦ p.swap) (fun p _ ↦ p.swap) ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    · rintro ⟨a,b⟩ hp
      simp only [B, mem_filter, memR] at hp
      simp only [G, C, Prod.swap_prod_mk, mem_filter, memR]
      exact ⟨⟨⟨(Nat.add_comm b a).trans hp.1.1, hp.1.2.2, hp.1.2.1⟩, Nat.not_lt_of_le hp.2.le⟩, hp.2⟩
    · rintro ⟨a,b⟩ hp
      simp only [G, C, mem_filter, memR] at hp
      simp only [B, Prod.swap_prod_mk, mem_filter, memR]
      exact ⟨⟨(Nat.add_comm b a).trans hp.1.1.1,hp.1.1.2.2,hp.1.1.2.1⟩,hp.2⟩
  have hd : D.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq
    obtain ⟨hp,hlt⟩ := mem_filter.mp hp
    obtain ⟨hq,hlt'⟩ := mem_filter.mp hq
    obtain ⟨hp,hgt⟩ := mem_filter.mp hp
    obtain ⟨hq,hgt'⟩ := mem_filter.mp hq
    have hn := (memR.mp hp).1
    have hn' := (memR.mp hq).1
    dsimp at hlt hlt' hgt hgt'
    congr 1 <;> omega
  rw [sumRep_def]
  change 2 * _ ≤ R.card ∧ R.card ≤ 2 * _ + 1
  omega

/-- A limit proved using unordered canonical representations gives the required ordered one. -/
theorem tendsto_sumRep_of_canonical (A : Set ℕ) {c : ℝ}
    (h : Tendsto (fun n ↦ ((canonical A n).card : ℝ) / Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 (2*c)) := by
  have hsmall : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hl := h.const_mul 2
  have hu := hl.add hsmall
  rw [add_zero] at hu
  apply hl.squeeze hu
  · intro n
    have hn : 2 * ((canonical A n).card : ℝ) ≤ (sumRep A n : ℝ) := by
      exact_mod_cast (canonical_sumRep A n).1
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hn (Real.log_natCast_nonneg n)
  · intro n
    have hn : (sumRep A n : ℝ) ≤ 2 * ((canonical A n).card : ℝ) + 1 := by
      exact_mod_cast (canonical_sumRep A n).2
    simpa only [Pi.add_apply, add_div, mul_div_assoc] using div_le_div_of_nonneg_right hn (Real.log_natCast_nonneg n)

end E66
