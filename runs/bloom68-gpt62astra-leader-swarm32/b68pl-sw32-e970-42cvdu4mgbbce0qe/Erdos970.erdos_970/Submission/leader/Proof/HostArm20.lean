import Submission.Proof.TagBank20
import Submission.Proof.Radii20

/-! Extract actual dense rough vertices and a bound for the nonmatched radical
from unreduced, single-pivot-deleted CRT incidences on a rational host. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.HostArm20
open Finset

/-- Matching is measured against the canonical reduced host, not an unreduced line. -/
def Matched (h : ℚ) (r : ℕ → ℤ) (p : ℕ) : Prop :=
  ¬ p ∣ h.den ∧ (p : ℤ) ∣ h.den * r p - h.num

lemma match_of_raw {h : ℚ} {a : ℤ} {u p : ℕ} (hu : 0 < u) (hf : h = Rat.divInt a u)
    (r : ℕ → ℤ) (hp : p.Prime) (hpu : ¬p ∣ u) (hd : (p:ℤ) ∣ u * r p - a) : Matched h r p := by
  obtain ⟨c,ha,he⟩ := Rat.num_den_mk (Int.natCast_ne_zero.mpr hu.ne') hf
  have hc : ¬(p:ℤ) ∣ c := fun e ↦ hpu <| Int.natCast_dvd_natCast.mp <| he ▸ dvd_mul_of_dvd_left e _
  have : (p:ℤ) ∣ c * (h.den * r p - h.num) := by
    convert hd using 1
    rw [mul_sub,←mul_assoc,←he,←ha]
  refine ⟨fun e ↦ hpu <| Int.natCast_dvd_natCast.mp <| he ▸ dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr e) _, ?_⟩
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp this).resolve_left hc

/-- The compatibility needed of the CRT lift of the stride `d`. -/
def Compatible (C r : ℕ → ℤ) (d : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ d → (p : ℤ) ∣ C d - r p

/-- Even after deleting one pivot, every nonmatched prime divisor is paid for by
that pivot or the original line denominator. No squarefreeness is needed. -/
theorem deleted_prime {h : ℚ} {a : ℤ} {u q d p : ℕ}
    (hu : 0 < u) (hf : h = Rat.divInt a u) {C r : ℕ → ℤ}
    (hd : Compatible C r d) (hq : q ∣ d) (he : ((d/q : ℕ) : ℤ) ∣ u * C d - a)
    (hp : p.Prime) (hpd : p ∣ d) (hm : ¬ Matched h r p) : p ∣ q*u := by
  rw [hp.dvd_mul]
  by_contra! hn
  have hdiv : p ∣ (d/q) := by
    have h : p ∣ (d/q)*q := by rwa [Nat.div_mul_cancel hq]
    exact (hp.dvd_mul.mp h).resolve_right hn.1
  refine hm (match_of_raw hu hf r hp hn.2 ?_)
  have hraw := (Int.natCast_dvd_natCast.mpr hdiv).trans he
  have hdiff := dvd_mul_of_dvd_right (hd p hp hpd) (u:ℤ)
  rw [show (u:ℤ)*r p-a = (u*C d-a) - u*(C d-r p) by ring]
  exact dvd_sub hraw hdiff

/-- For a hosted edge, the entire exact product of nonmatched primes on its
combined stride divides `g*q*u`, even before taking a small-conductor retest. -/
theorem edge_offPart_dvd {h : ℚ} {a : ℤ} {u q d e g : ℕ}
    (hu : 0 < u) (hf : h = Rat.divInt a u) {C r : ℕ → ℤ}
    (hd : Compatible C r d) (he : Compatible C r e) (hq : q ∣ d)
    (h1 : ((d/q : ℕ):ℤ) ∣ u * C d - a) (h2 : (e:ℤ) ∣ u * C e - a)
    (E : Finset ℕ) (hE : ∀p∈E, ¬ Matched h r p) :
    Shell20.offPart E (g*d*e) ∣ g*(q*u) := by
  apply Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).prime)
  intro p hp
  obtain ⟨hb,he'⟩ := mem_inter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hb
  have hpe : ((e/1:ℕ):ℤ) ∣ u * C e - a := by simpa using h2
  rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hb) with h | h
  · rcases hpr.dvd_mul.mp h with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (deleted_prime hu hf hd hq h1 hpr h (hE _ he')) _
  · have t := deleted_prime hu hf he (one_dvd e) hpe hpr h (hE _ he')
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by simpa using t : p ∣ u) q) _

/-- The exact fiscal bound for either projection of a dense edge set. -/
lemma projection_density {D E : Finset ℕ} {S : Finset (ℕ × ℕ)} {δ : ℝ}
    (hs : S ⊆ D ×ˢ E) (hd : D.Nonempty) (he : E.Nonempty)
    (hδ : δ*D.card*E.card ≤ S.card) :
    δ * D.card ≤ (S.image Prod.fst).card ∧ δ * E.card ≤ (S.image Prod.snd).card := by
  have h1 : S ⊆ S.image Prod.fst ×ˢ E := fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx, (mem_product.mp (hs hx)).2⟩
  have h2 : S ⊆ D ×ˢ S.image Prod.snd := fun x hx ↦ mem_product.mpr ⟨(mem_product.mp (hs hx)).1,mem_image_of_mem _ hx⟩
  have e1 : S.card ≤ (S.image Prod.fst).card*E.card := by simpa using card_le_card h1
  have e2 : S.card ≤ D.card*(S.image Prod.snd).card := by simpa using card_le_card h2
  refine ⟨le_of_mul_le_mul_right (hδ.trans (by exact_mod_cast e1)) (by exact_mod_cast he.card_pos), ?_⟩
  apply le_of_mul_le_mul_left (a := (D.card:ℝ)) _ (by exact_mod_cast hd.card_pos)
  calc
    _ = δ*D.card*E.card := by ring
    _ ≤ _ := hδ.trans (by exact_mod_cast e2)

/-- A dense family on *one* actual unreduced line gives two dense natural arms
avoiding all off-host primes above the respective denominator/pivot heights. -/
theorem hosted_projections {h : ℚ} {a : ℤ} {u Q : ℕ}
    (hu : 0 < u) (hf : h = Rat.divInt a u) (C r : ℕ → ℤ)
    {D E : Finset ℕ} {S : Finset (ℕ×ℕ)} {δ : ℝ}
    (hs : S ⊆ D ×ˢ E) (hd : D.Nonempty) (he : E.Nonempty)
    (hδ : δ*D.card*E.card ≤ S.card)
    (hcompat : ∀ n∈D∪E, Compatible C r n)
    (hinc : ∀x∈S, (∃q≤Q, 0<q ∧ q∣x.1 ∧ ((x.1/q:ℕ):ℤ) ∣ u*C x.1-a) ∧ (x.2:ℤ) ∣ u*C x.2-a) :
    ∃ D' ⊆ D, ∃ E' ⊆ E, δ*D.card ≤ (D'.card:ℝ) ∧ δ*E.card ≤ (E'.card:ℝ) ∧
      (∀d∈D', ∀p, p.Prime → max Q u < p → ¬Matched h r p → ¬ p ∣ d) ∧
      (∀e∈E', ∀p, p.Prime → u < p → ¬Matched h r p → ¬ p ∣ e) := by
  obtain ⟨h1,h2⟩ := projection_density hs hd he hδ
  refine ⟨S.image Prod.fst, image_subset_iff.mpr (fun x hx ↦ (mem_product.mp (hs hx)).1), S.image Prod.snd,
    image_subset_iff.mpr (fun x hx ↦ (mem_product.mp (hs hx)).2), h1, h2, ?_,?_⟩
  · intro d hdm
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hdm
    intro p hp hb hm hh
    obtain ⟨q,hq,hqp,hqd,hxq⟩ := (hinc _ hxs).1
    have hx0 := hcompat _ (mem_union_left _ (mem_product.mp (hs hxs)).1)
    rcases hp.dvd_mul.mp (deleted_prime hu hf hx0 hqd hxq hp hh hm) with h | h
    · exact (not_le_of_gt (hq.trans_lt ((le_max_left Q u).trans_lt hb))) (Nat.le_of_dvd hqp h)
    · exact (not_le_of_gt ((le_max_right Q u).trans_lt hb)) (Nat.le_of_dvd hu h)
  · intro d hdm
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hdm
    intro p hp hb hm hh
    have hx0 := hcompat _ (mem_union_right _ (mem_product.mp (hs hxs)).2)
    have hy : ((x.2 / 1 : ℕ):ℤ) ∣ u*C x.2-a := by simpa using (hinc _ hxs).2
    have h := deleted_prime hu hf hx0 (one_dvd x.2) hy hp hh hm
    exact (not_le_of_gt hb) (Nat.le_of_dvd hu (by simpa using h))

end Erdos970.HostArm20
