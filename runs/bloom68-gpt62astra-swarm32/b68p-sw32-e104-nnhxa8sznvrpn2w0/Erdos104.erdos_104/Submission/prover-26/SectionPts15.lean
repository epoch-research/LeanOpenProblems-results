import Submission.SectionIrred15
/-! The generic section roots are exactly the actual affine incidence points. -/
open Polynomial Polynomial.Bivariate
open scoped Polynomial.Bivariate
namespace Erdos104.Section
noncomputable section
variable {k E A : Type*} [Field k] [Field E] [Field A]

def centerU (k : Type*) [Field k] : Param k := RatFunc.C (RatFunc.X : RatFunc k)
def centerV (k : Type*) [Field k] : Param k := RatFunc.X
abbrev embedU (φ : Param k →+* E) := φ.comp (algebraMap (RatFunc k) (Param k))
abbrev embedk (φ : Param k →+* E) := (embedU φ).comp (algebraMap k (RatFunc k))
abbrev curveVal (f : A →+* E) (x y : E) (p : A[X][Y]) := p.eval₂ (eval₂RingHom f x) y

private lemma eval_swap (f : A →+* E) (z v : E) (p : A[X][Y]) : curveVal f v z (swap p) = curveVal f z v p := by
  have he : (eval₂RingHom (eval₂RingHom f v) z).comp swap.toRingHom = eval₂RingHom (eval₂RingHom f z) v := by
    ext <;> simp [swap_X,swap_Y,swap_C_C]
  exact DFunLike.congr_fun he p

private lemma eval_map_bi (f : A →+* E) (g : k →+* A) (z w : E) (p : k[X][Y]) :
    curveVal f z w (p.map (mapRingHom g)) = curveVal (f.comp g) z w p := by
  simp only [curveVal, eval₂_map]
  congr 1
  ext <;> simp

private lemma RatFunc_embed_compat (f : Param k →+* E) :
    f.comp (algebraMap (RatFunc k)[X] (Param k)) = eval₂RingHom (embedU f) (f (centerV k)) := by
  ext a <;> simp [embedU,centerV,RatFunc.algebraMap_X,RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C]

lemma section_eval_eq (f : Param k →+* E) (p : k[X][Y]) (z : E) :
    (genericSection p).eval₂ f z = curveVal (embedU f) z (f (centerV k))
      (tilt (p.map (mapRingHom (algebraMap k (RatFunc k)))) (X - C (RatFunc.X : RatFunc k))) := by
  rw [genericSection,eval₂_map,RatFunc_embed_compat]; exact eval_swap ..

lemma section_root_iff (f : Param k →+* E) {p : k[X][Y]} (hp : p ≠ 0) (z : E) :
    (genericSection p).eval₂ f z = 0 ↔ ∃ w : E,
      (z-f (centerU k))*(w-f (centerV k))=1 ∧ curveVal (embedk f) z w p = 0 := by
  let g := embedU f
  let zc := eval₂RingHom g z
  let t : (RatFunc k)[X] := X - C RatFunc.X
  let F := p.map (mapRingHom (algebraMap k (RatFunc k)))
  let u := f (centerU k); let v := f (centerV k)
  have ht : zc t = z-u := by simp [zc,t,u,centerU,g,embedU,RatFunc.algebraMap_eq_C]
  rw [section_eval_eq,curveVal,eval₂_eq_eval_map]
  change (Polynomial.map zc (tilt F t)).eval v = 0 ↔ _
  by_cases he : z = u
  · subst z
    have ht0 : zc t = 0 := by simpa using ht
    rw [map_tilt_zero _ _ ht0,eval_C]
    have hnon : zc F.leadingCoeff ≠ 0 := by
      have hin := map_injective (algebraMap k (RatFunc k)) (algebraMap k (RatFunc k)).injective
      dsimp only [zc,F]; rw [leadingCoeff_map_of_injective hin]
      have eq : (eval₂RingHom g u).comp (mapRingHom (algebraMap k (RatFunc k))) =
          g.comp (algebraMap k[X] (RatFunc k)) := by
        ext a <;> simp [u,centerU,g,embedU,RatFunc.algebraMap_eq_C,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
      change ((eval₂RingHom g u).comp (mapRingHom (algebraMap k (RatFunc k)))) p.leadingCoeff ≠ 0
      rw [eq]
      exact fun h => (leadingCoeff_ne_zero.mpr hp) (IsFractionRing.injective k[X] (RatFunc k)
        (g.injective (h.trans (map_zero _).symm) |>.trans (map_zero _).symm))
    simp [hnon,u]
  · have htu := sub_ne_zero.mpr he
    have ht0 : zc t ≠ 0 := by rwa [ht]
    rw [map_tilt_nonzero _ _ ht0,eval_mul,eval_pow,eval_C,algEquivAevalXAddC_apply,←comp_eq_aeval,
      eval_comp,eval_add,eval_X,eval_C,ht, mul_eq_zero, or_iff_right (pow_ne_zero _ htu),eval_map]
    change curveVal g z (v+(z-u)⁻¹) F = 0 ↔ _
    dsimp only [F]; rw [eval_map_bi]
    constructor
    · intro hm
      exact ⟨v+(z-u)⁻¹, by change (z-u)*(_-v)=1; simp [htu], hm⟩
    · rintro ⟨w,hw,hh⟩
      have heq : w = v + (z-u)⁻¹ := by
        change (z-u)*(w-v) = 1 at hw
        field_simp; linear_combination hw
      simpa only [←heq] using hh

end
end Erdos104.Section
