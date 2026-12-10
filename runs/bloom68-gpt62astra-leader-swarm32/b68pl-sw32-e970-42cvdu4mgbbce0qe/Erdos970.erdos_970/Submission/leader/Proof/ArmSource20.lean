import Submission.Proof.HostArm20
import Submission.Proof.HostLaw20

/-! Density and alignment hypotheses shared by the rough-arm input and the
one-sided Selberg host square. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.HostArm20
open Finset Filter
noncomputable section
open scoped Classical

lemma matched_iff {h : ℚ} {r : ℕ→ℤ} {p : ℕ} (hp : p.Prime) :
    Matched h r p ↔ (p:ℤ)∣h.den*r p - h.num := by
  refine ⟨And.right,fun ha ↦ ⟨fun hd ↦ ?_,ha⟩⟩
  have hmul := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) (r p)
  have hn : (p:ℤ)∣ h.num := by simpa using (Int.dvd_sub hmul ha)
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h.reduced (Int.natCast_dvd.mp hn) hd)

/-- Variants of the line presented on different edges need not use the same
nonprimitive pair, provided they reduce to the same rational intercept. -/
theorem varying_projections {h : ℚ} {U Q : ℕ} (C r : ℕ → ℤ)
    {D E : Finset ℕ} {S : Finset (ℕ×ℕ)} {δ : ℝ}
    (hs : S ⊆ D ×ˢ E) (hd : D.Nonempty) (he : E.Nonempty)
    (hδ : δ*D.card*E.card ≤ S.card)
    (hcompat : ∀ n∈D∪E, Compatible C r n)
    (hinc : ∀x∈S, ∃ (a:ℤ) (u q:ℕ), 0<u ∧ u≤U ∧ h=Rat.divInt a u ∧ 0<q ∧ q≤Q ∧ q∣x.1 ∧
      ((x.1/q:ℕ):ℤ) ∣ u*C x.1-a ∧ (x.2:ℤ) ∣ u*C x.2-a) :
    ∃ D' ⊆ D, ∃ E' ⊆ E, δ*D.card ≤ (D'.card:ℝ) ∧ δ*E.card ≤ (E'.card:ℝ) ∧
      (∀d∈D', ∀p, p.Prime → max Q U < p → ¬Matched h r p → ¬ p ∣ d) ∧
      (∀e∈E', ∀p, p.Prime → U < p → ¬Matched h r p → ¬ p ∣ e) := by
  obtain ⟨h1,h2⟩ := projection_density hs hd he hδ
  refine ⟨S.image Prod.fst, image_subset_iff.mpr (fun x hx ↦ (mem_product.mp (hs hx)).1), S.image Prod.snd,
    image_subset_iff.mpr (fun x hx ↦ (mem_product.mp (hs hx)).2), h1, h2, ?_,?_⟩
  · intro d hdm
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hdm
    intro p hp hb hm hh
    obtain ⟨a,u,q,hu,hu',hf,hqp,hq,hqd,hxq,_⟩ := hinc _ hxs
    have hx0 := hcompat _ (mem_union_left _ (mem_product.mp (hs hxs)).1)
    rcases hp.dvd_mul.mp (deleted_prime hu hf hx0 hqd hxq hp hh hm) with hd | hd
    · exact (not_le_of_gt (hq.trans_lt ((le_max_left Q U).trans_lt hb))) (Nat.le_of_dvd hqp hd)
    · exact (not_le_of_gt (hu'.trans_lt ((le_max_right Q U).trans_lt hb))) (Nat.le_of_dvd hu hd)
  · intro d hdm
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hdm
    intro p hp hb hm hh
    obtain ⟨a,u,q,hu,hu',hf,_,_,_,_,hy⟩ := hinc _ hxs
    have hx0 := hcompat _ (mem_union_right _ (mem_product.mp (hs hxs)).2)
    have he' : ((x.2 / 1 : ℕ):ℤ) ∣ u*C x.2-a := by simpa using hy
    have ht := deleted_prime hu hf hx0 (one_dvd x.2) he' hp hh hm
    exact (not_le_of_gt (hu'.trans_lt hb)) (Nat.le_of_dvd hu (by simpa using ht))

/-- Direct one-arm consumer, including the output of a single dense fiber:
each vertex may retain its own presentation and deleted pivot. -/
theorem dense_of_deleted {h : ℚ} {U Q w N : ℕ} (C r : ℕ→ℤ) {D : Finset ℕ} {δ : ℝ}
    (hd : D ⊆ Icc 1 (2*N)) (hc : δ*(N:ℝ)*(∏p∈w.primesLE, (1-(p:ℝ)⁻¹)) ≤ D.card)
    (hrough : ∀d∈D,∀p∈w.primesLE, ¬p∣d) (hcompat : ∀d∈D,Compatible C r d)
    (hi : ∀ d∈D, ∃(a:ℤ) (u q:ℕ), 0<u ∧ u≤U ∧ h=Rat.divInt a u ∧ 0<q ∧ q≤Q ∧ q∣d ∧
      ((d/q:ℕ):ℤ) ∣ u*C d-a) : Dense δ w N (max Q U) D h r := by
  refine ⟨hd,hc,hrough,?_⟩
  intro d hm p hp hb hg hpd
  obtain ⟨a,u,q,hu,hu',hf,hqp,hq,hqd,hxq⟩ := hi _ hm
  have e := deleted_prime hu hf (hcompat _ hm) hqd hxq hp hpd (fun hmat ↦ hg hmat.2)
  rcases hp.dvd_mul.mp e with e | e
  · exact (hq.trans_lt ((le_max_left Q U).trans_lt hb)).not_ge (Nat.le_of_dvd hqp e)
  · exact (hu'.trans_lt ((le_max_right Q U).trans_lt hb)).not_ge (Nat.le_of_dvd hu e)

/-- Absolute mass from the relative hosted-edge density on a canonical
natural dyadic left arm. The right arm only needs to be nonempty. -/
theorem dense_left_of_edges {h : ℚ} {U Q w N : ℕ} (C r : ℕ→ℤ)
    {D E : Finset ℕ} {S : Finset (ℕ×ℕ)} {δ γ : ℝ} (hd : D.Nonempty) (he : E.Nonempty)
    (hδ0 : 0≤δ) (had : D ⊆ Icc 1 (2*N)) (hc : γ*(N:ℝ)*(∏p∈w.primesLE, (1-(p:ℝ)⁻¹))≤D.card)
    (hrough : ∀d∈D,∀p∈w.primesLE, ¬p∣d) (hcompat : ∀d∈D,Compatible C r d)
    (hs : S ⊆ D ×ˢ E) (hδ : δ*D.card*E.card ≤ S.card)
    (hinc : ∀x∈S, ∃(a:ℤ)(u q:ℕ), 0<u ∧ u≤U ∧ h=Rat.divInt a u ∧ 0<q ∧ q≤Q ∧ q∣x.1 ∧
      ((x.1/q:ℕ):ℤ) ∣ u*C x.1-a) : Dense (δ*γ) w N (max Q U) (S.image Prod.fst) h r := by
  obtain ⟨h1,_⟩ := projection_density hs hd he hδ
  have sub : S.image Prod.fst ⊆ D := image_subset_iff.mpr (fun x hx ↦ (mem_product.mp (hs hx)).1)
  apply dense_of_deleted C r (sub.trans had) (le_trans ?_ h1) (fun d hd ↦ hrough d (sub hd))
      (fun d hd ↦ hcompat d (sub hd))
  · rintro _ hd; obtain ⟨x,hx,rfl⟩ := mem_image.mp hd; exact hinc _ hx
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc hδ0

end
end Erdos970.HostArm20
