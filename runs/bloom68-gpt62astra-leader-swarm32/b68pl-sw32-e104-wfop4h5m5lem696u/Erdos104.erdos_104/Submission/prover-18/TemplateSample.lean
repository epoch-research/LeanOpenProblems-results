import FormalConjecturesUtil

/-! Finite weighted sampling with bounded dependence on witness slots.
Templates can be instantiated from a random sample itself, provided the
crossing predicate of each template only depends on its designated slots. -/

namespace Erdos104.TemplateSample
noncomputable section
open Finset Filter
open scoped Topology

variable {I Q Z : Type*}

def weight (μ : Q → ℝ) [Fintype I] (s : I → Q) := ∏ i, μ (s i)

theorem weight_nonneg (μ : Q → ℝ) (hn : ∀ q, 0 ≤ μ q) [Fintype I] (s : I → Q) :
    0 ≤ weight μ s := Finset.prod_nonneg fun i _ => hn (s i)

theorem sum_weight (μ : Q → ℝ) [Fintype I] [DecidableEq I] [Fintype Q] :
    (∑ s : I → Q, weight μ s) = (∑ q, μ q) ^ Fintype.card I := by
  simp only [weight, ← Fintype.prod_sum (fun (_ : I) q => μ q), prod_const,card_univ]

def missed (s : I → Q) (B : Finset Q) : Prop := ∀ i, s i ∉ B

theorem mass_miss (μ : Q → ℝ) [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] (B : Finset Q) :
    (∑ s : I → Q, open Classical in if missed s B then weight μ s else 0) =
      (∑ q ∈ Bᶜ, μ q) ^ Fintype.card I := by
  classical
  let f (q : Q) := if q ∉ B then μ q else 0
  have hf : ∑ q, f q = ∑ q ∈ Bᶜ, μ q := by
    change (∑ q, if q ∉ B then μ q else 0) = _
    rw [← sum_filter]
    congr 1
    ext q; simp
  rw [← hf, ← sum_weight (I := I)]
  apply sum_congr rfl
  intro s _
  by_cases h : missed s B
  · simp [h,weight,f,h _]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (show f (s i) = 0 by simp [f,hi])).symm

variable [Fintype Q] [Nonempty Q] {m : ℕ} (μ : Q → ℝ) (hn : ∀ q, 0 ≤ μ q) (h1 : ∑ q, μ q = 1)

def risk (B : (Fin m → Q) → Finset Q) (ε : ℝ) (s : Fin m → Q) :=
  open Classical in if ε < ∑ q ∈ B s, μ q ∧ missed s (B s) then weight μ s else 0

include hn h1

/-- Probability that a fixed sample-dependent template has large bad mass but
all samples avoid it. Expose its determining coordinates first. -/
theorem risk_bound (D : Finset (Fin m)) (B : (Fin m → Q) → Finset Q)
    (hB : ∀ s t, (∀ i ∈ D, s i = t i) → B s = B t) {ε : ℝ} (hε : ε ≤ 1) :
    ∑ s, risk μ B ε s ≤ (1-ε)^(m-D.card) := by
  classical
  let V := {i : Fin m // i ∉ D}
  let e := Equiv.piEquivPiSubtypeProd (fun i => i ∈ D) (fun _ => Q)
  let fuse (a : D → Q) (b : V → Q) := e.symm (a,b)
  have hin (a b) (i : D) : fuse a b i = a i := by simp [fuse,e,Equiv.piEquivPiSubtypeProd_symm_apply,i.2]
  have hout (a b) (i : V) : fuse a b i = b i := by simp [fuse,e,Equiv.piEquivPiSubtypeProd_symm_apply,i.2]
  have hprod (a b) : weight μ (fuse a b) = weight μ a * weight μ b := by
    rw [weight, ← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ D)]
    simp only [hin, hout, weight]
    rw [Subsingleton.elim (Subtype.fintype (fun i => i ∈ D)) (Finset.Subtype.fintype D)]
  have hcard : Fintype.card V = m - D.card := by
    simp [V,Fintype.card_subtype_compl]
  let risk' := risk μ B ε
  rw [← e.symm.sum_comp risk', Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a : D → Q, weight μ a * (1-ε)^(m-D.card) := by
      apply sum_le_sum
      intro a _
      let B₀ := B (fuse a (fun _ => Classical.choice (inferInstance : Nonempty Q)))
      have same (b) : B (fuse a b) = B₀ := by
        apply hB
        intro i hi
        exact (hin _ _ ⟨i,hi⟩).trans (hin _ _ ⟨i,hi⟩).symm
      have hw := weight_nonneg μ hn a
      change (∑ b : V → Q, risk μ B ε (fuse a b)) ≤ _
      by_cases h : ε < ∑ q ∈ B₀, μ q
      · calc _ ≤ ∑ b : V → Q, weight μ a * (if missed b B₀ then weight μ b else 0) := by
              apply sum_le_sum
              intro b _
              simp only [risk,same,h,true_and]
              by_cases hmb : missed (fuse a b) B₀
              · have hmb' : missed b B₀ := fun j hj => hmb j.val (by rwa [hout _ _ j])
                rw [if_pos hmb,if_pos hmb',hprod]
              · rw [if_neg hmb]; split_ifs <;> nlinarith [mul_nonneg hw (weight_nonneg μ hn b)]
             _ = weight μ a * (∑ q ∈ B₀ᶜ, μ q) ^ (m-D.card) := by rw [← mul_sum, mass_miss, hcard]
             _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ hw
              apply pow_le_pow_left₀ (sum_nonneg fun i _ => hn i)
              have hc := B₀.sum_add_sum_compl μ
              linarith
      · simp only [risk,same,h,false_and,if_false,sum_const_zero]
        exact mul_nonneg hw (pow_nonneg (sub_nonneg.mpr hε) _)
    _ = _ := by rw [← sum_mul,sum_weight,h1,one_pow,one_mul]

/-- One sample works for every template. The number `b` bounds its witness
slots, not the number of sampled values on which the sample itself depends. -/
theorem exists_sample [Fintype Z] (D : Z → Finset (Fin m)) (B : Z → (Fin m → Q) → Finset Q)
    (hB : ∀ z s t, (∀ i ∈ D z, s i = t i) → B z s = B z t)
    {b : ℕ} (hb : ∀ z, (D z).card ≤ b) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hsmall : (Fintype.card Z : ℝ) * (1-ε)^(m-b) < 1) :
    ∃ s : Fin m → Q, ∀ z, missed s (B z s) → ∑ q ∈ B z s, μ q ≤ ε := by
  classical
  by_contra! H
  have Hs (s) : weight μ s ≤ ∑ z, risk μ (B z) ε s := by
    obtain ⟨z,hz,hz'⟩ := H s
    calc _ = risk μ (B z) ε s := by simp [risk,hz,hz']
         _ ≤ _ := by
           apply single_le_sum (f := fun i => risk μ (B i) ε s) ?_ (mem_univ z)
           intro i _
           unfold risk
           split_ifs
           · exact weight_nonneg μ hn s
           · exact le_rfl
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ univ) => Hs s
  rw [sum_weight,h1,one_pow,sum_comm] at hsum
  have hz (z) := (risk_bound μ hn h1 (D z) (B z) (hB z) hε').trans
    (pow_le_pow_of_le_one (sub_nonneg.mpr hε') (by linarith : 1-ε ≤ 1) (Nat.sub_le_sub_left (hb z) m))
  have htotal := hsum.trans (sum_le_sum fun z (_ : z ∈ univ) => hz z)
  simpa using hsmall.not_ge (by simpa using htotal)

omit hn h1 in
/-- A polynomial number of template descriptions is admissible for a sample
size depending only on the confidence and the degree. All sufficiently large
lengths work, not just a subsequence. -/
theorem eventually_schedule (A : ℝ) (b d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ m : ℕ in atTop, A * ((m:ℝ)+1)^d * (1-ε)^(m-b) < 1 := by
  let r := 1-ε
  have hr : 0 < r := sub_pos.mpr hε'
  have hr' : ‖r‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hr]; dsimp [r]; linarith
  have hc := ((summable_pow_mul_geometric_of_norm_lt_one d hr').tendsto_atTop_zero).comp
    (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun m : ℕ => (A/r^(b+1)) * ((↑(m+1) : ℝ)^d * r^(m+1))) atTop (𝓝 0) := by
    simpa using hc.const_mul (A/r^(b+1))
  filter_upwards [eventually_ge_atTop b, ht.eventually (Iio_mem_nhds zero_lt_one)] with m hm hm'
  change A * ((m:ℝ)+1)^d * r^(m-b) < 1
  have H : A * ((m:ℝ)+1)^d * r^(m-b) = (A/r^(b+1)) * ((↑(m+1) : ℝ)^d * r^(m+1)) := by
    rw [pow_sub₀ _ hr.ne' hm,Nat.cast_add_one,pow_succ,pow_succ]
    field_simp [hr.ne']
  rwa [H]

end
end Erdos104.TemplateSample
