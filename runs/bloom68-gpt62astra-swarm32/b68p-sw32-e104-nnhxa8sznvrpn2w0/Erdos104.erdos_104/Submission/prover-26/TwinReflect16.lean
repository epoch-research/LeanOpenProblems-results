import FormalConjecturesUtil

/-! # Simultaneous reversal of the two lenses in a twinned carrier

The two first-letter discriminants over a generic input field need not be independent:
nontriviality of *each* suffices. The resulting one field automorphism reverses both,
and sends the output point to its central reflection about the midpoint of the two pins.
-/

namespace Erdos104.TwinReflect

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The square classes are not required to be distinct. The extension may be infinite. -/
theorem simultaneous_negation [IsGalois K L] {a b : K} {x y : L}
    (hx : x ^ 2 = algebraMap K L a) (hy : y ^ 2 = algebraMap K L b)
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    ∃ σ : L ≃ₐ[K] L, σ x = -x ∧ σ y = -y := by
  classical
  have pm {c : K} {z : L} (hz : z ^ 2 = algebraMap K L c) (g : L ≃ₐ[K] L) :
      g z = z ∨ g z = -z := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hz, g.commutes]
  have flip {c : K} {z : L} (hz : z ^ 2 = algebraMap K L c) (hc : ¬ IsSquare c) :
      ∃ g : L ≃ₐ[K] L, g z = -z := by
    by_contra! H
    have hfix : ∀ g : L ≃ₐ[K] L, g z = z := fun g => (pm hz g).resolve_right (H g)
    obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hfix
    apply hc
    refine (isSquare_iff_exists_sq c).mpr ⟨u, (algebraMap K L).injective ?_⟩
    rw [map_pow,hu,hz]
  obtain ⟨g, hg⟩ := flip hx ha
  obtain ⟨h, hh⟩ := flip hy hb
  rcases pm hy g with H | H
  · rcases pm hx h with H' | H'
    · refine ⟨g.trans h, ?_, ?_⟩ <;> simp only [AlgEquiv.trans_apply, hg, hh, H, H', map_neg]
    · exact ⟨h,H',hh⟩
  · exact ⟨g,hg,H⟩

abbrev Pt (E : Type*) := E × E

def mapPt (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] (a : Pt K) : Pt L :=
  ((algebraMap K L) a.1, (algebraMap K L) a.2)

def inc {E : Type*} [Field E] (q a : Pt E) : Prop := (q.1-a.1)*(q.2-a.2) = 1

def dist2 {E : Type*} [Field E] (a c : Pt E) : E := (a.1-c.1)*(a.2-c.2)

def disc {E : Type*} [Field E] (a c : Pt E) : E := dist2 a c * (dist2 a c - 4)

def radical {E : Type*} [Field E] (a c q : Pt E) : E := (2*q.1-a.1-c.1)*(a.2-c.2)

private theorem rad_sq_aux {E : Type*} [Field E] {x y u v : E}
    (hx : x*u = 1) (hy : y*v = 1) :
    ((x+y)*(v-u))^2 = ((y-x)*(v-u))*((y-x)*(v-u)-4) := by
  linear_combination -4*y*(v-u)*hx + 4*x*(v-u)*hy

theorem radical_sq {E : Type*} [Field E] (a c q : Pt E) (h₁ : inc q a) (h₂ : inc q c) :
    (radical a c q)^2 = disc a c := by
  have H := rad_sq_aux h₁ h₂
  unfold radical disc dist2
  linear_combination H

theorem radical_alt {E : Type*} [Field E] (a c q : Pt E) (h₁ : inc q a) (h₂ : inc q c) :
    radical a c q = -(2*q.2-a.2-c.2)*(a.1-c.1) := by
  unfold inc at h₁ h₂
  unfold radical
  linear_combination -2*h₁ + 2*h₂

@[simp] theorem mapPt_disc (a c : Pt K) : disc (mapPt K a : Pt L) (mapPt K c) =
    algebraMap K L (disc a c) := by simp only [disc,dist2,mapPt,map_mul,map_sub,map_ofNat]

private theorem sum_of_neg_rad_aux {E : Type*} [Field E] [CharZero E]
    (p q a b h : E) (h0 : h ≠ 0) (he : (2*p-a-b)*h = -((2*q-a-b)*h)) : p = a+b-q := by
  apply mul_left_cancel₀ (two_ne_zero' E)
  apply mul_right_cancel₀ h0
  linear_combination he

private theorem map_radical_ne {a c : Pt K} (h : ¬ IsSquare (disc a c)) :
    (mapPt K a : Pt L).1 - (mapPt K c).1 ≠ 0 ∧ (mapPt K a : Pt L).2 - (mapPt K c).2 ≠ 0 := by
  have hz : a.1 ≠ c.1 ∧ a.2 ≠ c.2 := by
    constructor <;> intro h' <;> apply h <;> simp [disc,dist2,h']
  constructor
  · exact sub_ne_zero.mpr ((algebraMap K L).injective.ne hz.1)
  · exact sub_ne_zero.mpr ((algebraMap K L).injective.ne hz.2)

theorem flip_lens [CharZero L] (a c : Pt K) (q : Pt L) (σ : L ≃ₐ[K] L)
    (h₁ : inc q (mapPt K a)) (h₂ : inc q (mapPt K c)) (hns : ¬ IsSquare (disc a c))
    (hg : σ (radical (mapPt K a) (mapPt K c) q) = -(radical (mapPt K a) (mapPt K c) q)) :
    σ q.1 = (mapPt K a : Pt L).1 + (mapPt K c).1 - q.1 ∧
    σ q.2 = (mapPt K a : Pt L).2 + (mapPt K c).2 - q.2 := by
  have h0 := map_radical_ne (L := L) hns
  have hs := radical_alt _ _ _ h₁ h₂
  constructor
  · apply sum_of_neg_rad_aux _ _ _ _ _ h0.2
    simpa only [radical, mapPt, map_mul, map_sub, map_ofNat, σ.commutes] using hg
  · apply sum_of_neg_rad_aux _ _ _ _ _ h0.1
    rw [hs] at hg
    simp only [mapPt, map_mul, map_neg, map_sub, map_ofNat, σ.commutes] at hg ⊢
    linear_combination -hg

/-- One automorphism centrally reflects the generic output of the twinned carrier. -/
theorem simultaneous_lens_reflection [IsGalois K L] [CharZero L]
    (a c d : Pt K) (q r : Pt L)
    (hqa : inc q (mapPt K a)) (hqc : inc q (mapPt K c))
    (hra : inc r (mapPt K a)) (hrd : inc r (mapPt K d))
    (hns : ¬ IsSquare (disc a c)) (hnr : ¬ IsSquare (disc a d)) :
    ∃ σ : L ≃ₐ[K] L, ∀ b : Pt L, b = q + r - mapPt K a →
      σ b.1 = algebraMap K L (c.1 + d.1) - b.1 ∧
      σ b.2 = algebraMap K L (c.2 + d.2) - b.2 := by
  obtain ⟨σ, hs, ht⟩ := simultaneous_negation
    ((radical_sq (mapPt K a) (mapPt K c) q hqa hqc).trans (mapPt_disc a c))
    ((radical_sq (mapPt K a) (mapPt K d) r hra hrd).trans (mapPt_disc a d)) hns hnr
  obtain ⟨hqz,hqw⟩ := flip_lens a c q σ hqa hqc hns hs
  obtain ⟨hrz,hrw⟩ := flip_lens a d r σ hra hrd hnr ht
  refine ⟨σ, fun b hb => ?_⟩
  subst b
  constructor <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    mapPt, map_sub, map_add, σ.commutes, hqz, hqw, hrz, hrw] <;> ring

end Erdos104.TwinReflect
