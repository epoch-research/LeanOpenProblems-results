import Submission.Research6.Good
import Submission.Research6.RoundGroup
import Submission.Research6.Majority

/-!
# Stability of an almost multiplicatively closed, separated set of near involutions

All constants are dimension-free and the separation is in a bi-invariant pseudodistance.
-/
namespace Erdos713.Stability
open Finset Fintype
open scoped Classical

variable {G : Type*} [Group G]

/-- Cardinality control for a rounded quotient of `u`-good translations.
Count pairs (quotient element, close-domain point). Their images in `A × A` are distinct. -/
private theorem rounded_upper {D : BiDist G} {A S : Finset G} {r u : ℝ}
    (hA : A.Nonempty) (hS : ∀ g ∈ S, Good D A u g) (hur : 2*u ≤ r)
    (R : RoundedGroup D S r) : (1-u) * Fintype.card R.Γ ≤ (#A : ℝ) := by
  classical
  let repr (g : R.Γ) : S := (R.surjective g).choose
  have hr (g : R.Γ) : R.π (repr g) = g := (R.surjective g).choose_spec
  let P (g : R.Γ) := closeDom D A u (repr g).val
  have hg (g : R.Γ) : (1-u)*(#A:ℝ) ≤ (#(P g) : ℝ) := hS _ (repr g).2
  let Dom := Σ g : R.Γ, ↥(P g)
  have hmatch (v : Dom) : ∃ y, y ∈ A ∧ D.d ((repr v.1).val * v.2.val) y ≤ u :=
    (mem_closeDom.mp v.2.prop).2
  let φ (v : Dom) : ↥A × ↥A := (⟨v.2.val, closeDom_subset v.2.prop⟩,
    ⟨(hmatch v).choose, (hmatch v).choose_spec.1⟩)
  have hφ (v : Dom) : D.d ((repr v.1).val * (φ v).1.val) (φ v).2.val ≤ u :=
    (hmatch v).choose_spec.2
  have hinj : Function.Injective φ := by
    intro p q he
    have hp := hφ p
    have hq := hφ q
    rw [he] at hp
    have hd : D.d (repr p.1).val (repr q.1).val ≤ r := by
      apply le_trans _ hur
      have h := D.tri ((repr p.1).val * (φ q).1.val) (φ q).2.val
        ((repr q.1).val * (φ q).1.val)
      rw [D.right, D.symm (φ q).2.val] at h
      linarith only [h, hp, hq]
    have eq₁ : p.1 = q.1 := (hr _).symm.trans (((R.eq_iff ..).2 hd).trans (hr _))
    have eq₂ : p.2.val = q.2.val := congrArg (fun v => v.1.val) he
    obtain ⟨i,p⟩ := p; obtain ⟨j,q⟩ := q
    dsimp only at eq₁ eq₂
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext eq₂)
  have hn := Fintype.card_le_of_injective _ hinj
  simp only [Dom, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe] at hn
  have hrn : (∑ g, ((P g).card : ℝ)) ≤ (#A:ℝ) * #A := by exact_mod_cast hn
  have hlb := Finset.sum_le_sum (s := univ) (fun g _ => hg g)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hlb
  have hpos : (0:ℝ) < #A := by exact_mod_cast card_pos.mpr hA
  apply (le_of_mul_le_mul_right (a := (#A:ℝ)) _ hpos)
  linarith only [hlb,hrn]

/-- The size of a separated family of approximate involutions that is almost closed on average
under multiplication must be close in relative error to a power of two. -/
theorem stable_card [Fintype G] (D : BiDist G) (A B : Finset G) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/256) (hA : A.Nonempty) (hBA : B ⊆ A)
    (hB : (1-t)*(#A:ℝ) ≤ #B) (hsep : Sep D A (1-t))
    (hgood : ∀ a ∈ B, Good D A t a) (hsq : ∀ a ∈ B, D.d (a*a) 1 ≤ t) :
    ∃ k : ℕ, (1-t)*(#A:ℝ) ≤ (2:ℝ)^k ∧ (1-4*t)*(2:ℝ)^k ≤ #A := by
  classical
  let S := univ.filter (Good D A (4*t))
  have hs {g : G} : g ∈ S ↔ Good D A (4*t) g := mem_filter_univ _
  have hon : (1:G) ∈ S := hs.mpr (good_one D A (by positivity))
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := fun _ hg => hs.mpr (good_inv hsep (hs.mp hg) (by linarith))
  have hgap (g) (hg : g ∈ S) (h) (hh : h ∈ S) : D.d g h ≤ 9*t ∨ 1-9*t ≤ D.d g h := by
    rcases good_gap hsep hA (by linarith : 2*(4*t)<1) (hs.mp hg) (hs.mp hh) with h|h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  have hmul (g) (hg : g ∈ S) (h) (hh : h ∈ S) : ∃ k ∈ S, D.d k (g*h) ≤ 9*t := by
    have gh := good_mul hsep (hs.mp hg) (hs.mp hh) (by linarith : 2*(4*t)<1-t)
    obtain ⟨x,hx,y,hy,hd⟩ := good_round hsep hA hBA hB gh (by linarith) (by linarith)
    refine ⟨y*x⁻¹, hs.mpr ?_, ?_⟩
    · apply good_mono (good_mul hsep (hgood _ hy) (good_inv hsep (hgood _ hx) (by linarith))
        (by linarith)) (by linarith)
    · rw [D.symm]; linarith
  let R := roundGroup D S (9*t) hon hinv hgap hmul (by positivity) (by linarith)
  have upper := rounded_upper hA (fun g hg => hs.mp hg) (by linarith : 2*(4*t) ≤ 9*t) R
  let L := univ.filter (fun g : R.Γ => g*g = 1)
  have hSub (b : ↥B) : b.val ∈ S := hs.mpr (good_mono (hgood _ b.prop) (by linarith))
  let θ (b : ↥B) : ↥S := ⟨b.val, hSub b⟩
  have hI (b : ↥B) : R.π (θ b) ∈ L := by
    apply (mem_filter_univ _).mpr
    have hd : D.d 1 (b.val*b.val) ≤ 9*t := by rw [D.symm]; linarith [hsq _ b.prop]
    exact (R.map_mul (θ b) (θ b) ⟨1,hon⟩ hd).symm.trans (R.map_one hon)
  have hinj : Function.Injective (fun b : ↥B => (⟨R.π (θ b), hI b⟩ : L)) := by
    intro b b' h
    have hclose := (R.eq_iff (θ b) (θ b')).mp (congrArg Subtype.val h)
    by_contra hne
    have := hsep _ (hBA b.prop) _ (hBA b'.prop) (fun h => hne (Subtype.ext h))
    change D.d b.val b'.val ≤ 9*t at hclose
    linarith
  have hbL : #B ≤ #L := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hfull : (#L : ℝ) ≤ Fintype.card R.Γ := by exact_mod_cast card_le_univ L
  have hlow := hB.trans (by exact_mod_cast hbL : (#B:ℝ) ≤ (#L:ℝ))
  have hpos : (0:ℝ) < #A := by exact_mod_cast card_pos.mpr hA
  have hb' : (255/256:ℝ)*#A ≤ #L := (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hlow
  have hu' : (63/64:ℝ)*(Fintype.card R.Γ) ≤ #A := (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans upper
  have hstrict : 3*(Fintype.card R.Γ) < 4*#L := by
    exact_mod_cast (show (3:ℝ)*(Fintype.card R.Γ) < 4*#L by linarith only [hb',hu',hpos])
  obtain ⟨k,hk⟩ := card_pow_two_of_three_fourths_involutions R.Γ hstrict
  have hk' : (Fintype.card R.Γ : ℝ) = (2:ℝ)^k := by exact_mod_cast hk
  exact ⟨k, hk' ▸ hlow.trans hfull, hk' ▸ upper⟩

end Erdos713.Stability
