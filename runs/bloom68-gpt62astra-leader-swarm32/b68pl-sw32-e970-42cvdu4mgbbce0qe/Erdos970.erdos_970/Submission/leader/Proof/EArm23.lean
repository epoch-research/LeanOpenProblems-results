import Submission.Proof.EDeep23
import Submission.Proof.Eshelf23
import Submission.Proof.HostLaw20

/-! Full natural matched shelves from positive relative density, with arbitrary
nonmatched divisors. The small-prime inverse product cancels the density
normalization exactly; no prime sieve asymptotics are needed. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Euler23
open Finset Real Filter Masked23 HostArm20
open scoped Classical
noncomputable section

private theorem count_nat {N : ℕ} {D P : Finset ℕ} (hsub : D⊆Icc 1 (2*N))
    (havoid : ∀d∈D, ∀p∈P,¬p∣d) : D.card ≤ survivors 1 (2*N) P (fun _ ↦ 0) := by
  have hh : D.image (fun n:ℕ ↦ (n:ℤ)) ⊆
      (Ico (1:ℤ) (1+(2*N:ℕ))).filter (fun x ↦ ∀p∈P,¬Int.ModEq p x 0) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.1 hm
    obtain ⟨h1,hN⟩ := mem_Icc.1 (hsub hd)
    refine mem_filter.2 ⟨mem_Ico.2 ⟨by exact_mod_cast h1,by omega⟩,?_⟩
    intro p hp he
    exact havoid d hd p hp (Int.natCast_dvd_natCast.1 (Int.modEq_zero_iff_dvd.1 he))
  exact (card_image_of_injective _ (Nat.cast_injective (R:=ℤ))).symm.le.trans (card_le_card hh)

/-- An arbitrary extra omitted bank costs its full Euler inverse factor, once
all queried primes are at most `Q` and `Q^8 ≤ N`. Unlike a reciprocal-sum
estimate this holds non-asymptotically, independently of `w`. -/
theorem omitted_bound : ∃ c>(0:ℝ), ∀ (D U : Finset ℕ) (w Q N : ℕ) (δ : ℝ),
    0<δ → 2≤Q → w≤Q → Q^8≤N → U⊆Q.primesLE → Disjoint w.primesLE U →
    D⊆Icc 1 (2*N) → (∀d∈D,∀p∈w.primesLE ∪ U,¬p∣d) →
    δ*N*(∏ p∈w.primesLE,(1-(p:ℝ)⁻¹)) ≤ D.card → Z U ≤ c/δ := by
  obtain ⟨c,hc,h⟩ := deep_upper
  refine ⟨2*c,by positivity,fun D U w Q N δ hd hQ hw hn hu hdu hs hfree hpop ↦ ?_⟩
  let P := w.primesLE ∪ U
  have hP : P⊆Q.primesLE := union_subset (fun p hh ↦ Nat.mem_primesLE.2 ⟨(Nat.le_of_mem_primesLE hh).trans hw,Nat.prime_of_mem_primesLE hh⟩) hu
  have hunit := vol_cancel (P:=w.primesLE) (fun p hm ↦ Nat.prime_of_mem_primesLE hm)
  have hp' := h Q (2*N) P hQ hP (hn.trans (by omega)) 1 (fun _ ↦ 0)
  have hf' : (D.card:ℝ) ≤ survivors 1 (2*N) P (fun _ ↦ 0) := by exact_mod_cast count_nat hs hfree
  have hmul := (mul_le_mul_of_nonneg_right (hpop.trans hf') (Z_pos (P:=P) (fun p hp ↦ Nat.prime_of_mem_primesLE (hP hp))).le).trans hp'
  rw [show Z P=Z w.primesLE*Z U from Z_union hdu,show δ*N*(∏p∈w.primesLE,(1-(p:ℝ)⁻¹))*(Z w.primesLE*Z U)=δ*Z U*N*((∏p∈w.primesLE,(1-(p:ℝ)⁻¹))*Z w.primesLE) by ring, hunit,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hmul
  have hN : 0<N := (pow_pos (by omega : 0<Q) _).trans_le hn
  apply (le_div_iff₀ hd).2
  exact le_of_mul_le_mul_right (a:=(N:ℝ)) (by linarith only [hmul]) (by exact_mod_cast hN)

/-- The actual host-arm shelf law follows from the finite Euler bound and the
all-prime band extract. No bound whatsoever on the translated start. -/
theorem arm_law : HostArm20.ArmLaw := by
  intro δ κ a hδ hκ ha hak
  obtain ⟨c,hc,h⟩ := omitted_bound
  obtain ⟨l,hl,hla,hlaw⟩ := extract (c/δ) ha lower
  refine ⟨l,⟨hl,hla⟩,?_⟩
  filter_upwards [hlaw,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop ha).eventually_ge_atTop 2] with Y he hY hq
  intro w N G D q r hw hG hN hd
  let S := band Y l a q r
  let Q := ⌊Y^a⌋₊
  let U := shelf Y l a \ S
  have hb : 2≤Q := Nat.le_floor (by simpa using hq)
  have hwQ : w≤Q := Nat.le_floor (hw.trans (rpow_le_rpow_of_exponent_le hY hla.le))
  have hQN : Q^8≤N := by
    have hr : (Q:ℝ)≤Y^a := Nat.floor_le (rpow_nonneg (zero_le_one.trans hY) _)
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg Q) hr 8
    rw [←rpow_mul_natCast (zero_le_one.trans hY)] at hh
    exact_mod_cast hh.trans ((rpow_le_rpow_of_exponent_le hY (by linarith : a*(8:ℝ) ≤ κ)).trans hN)
  have hU p (hp : p∈U) : p∈Q.primesLE ∧ Y^l<(p:ℝ) ∧ p∉S :=
    by
      obtain ⟨h1,h2⟩ := mem_sdiff.1 hp
      rw [shelf,mem_filter] at h1
      exact ⟨h1.1,h1.2,h2⟩
  have hdis : Disjoint w.primesLE U := by
    refine disjoint_left.2 (fun p hp hm ↦ ?_)
    exact (hU p hm).2.1.not_ge ((Nat.cast_le.2 (Nat.le_of_mem_primesLE hp)).trans hw)
  have hsum := h D U w Q N δ hδ hb hwQ hQN (fun _ hp ↦ (hU _ hp).1) hdis hd.sub (fun d hh p hp ↦ ?_) hd.card
  · have hsub : S⊆shelf Y l a := by
      intro p hp
      change p∈band Y l a q r at hp
      simp only [band,mem_filter] at hp
      simp only [shelf,mem_filter]; exact ⟨hp.1,hp.2.1⟩
    simpa only [inter_eq_right.2 hsub] using he S hsum
  · rcases mem_union.1 hp with hm|hm
    · exact hd.rough d hh p hm
    · obtain ⟨hbp,hpow,hn⟩ := hU p hm
      exact hd.avoids d hh p (Nat.prime_of_mem_primesLE hbp) (by exact_mod_cast hG.trans_lt hpow)
        (fun hgood ↦ hn (mem_filter.2 ⟨hbp,hpow,hgood⟩))

#print axioms omitted_bound
#print axioms arm_law
end
end Erdos970.Euler23
