import Submission.X.Coefficient
import Submission.X.Affine
import Submission.X.Degree
import Submission.X.Discrim
import Submission.X.Divided
import Submission.X.Rational
noncomputable section
namespace Erdos104.Flex
open Erdos104 D A M W T Z H P L B G I J U Ve Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
namespace Pole

abbrev paramT (p : Dots) (u v f : Touch l) (i : ℕ) :=
  coord (chordOff p u v i) (chordSlope p u v i) (v₀ p f i)

abbrev chordScale (d : Row l p) (u v f : Touch l) (i : ℕ) :=
  denom (projected p u v f i)^7 * (coeffD d u v f i/h₀ d u i)

abbrev error (p : Dots) (u v : Touch l) (k : ℕ → ℝ) (f : Touch l) (i : ℕ) :=
  k i * (t₀ p f i - projected p u v f i)

/-- The chord substitution turns the exact normalized error into a polynomial
of bounded degree times a factor tending to one. -/
lemma substitute (hp : Correct z p) (d : Row l p) (u v : Touch l) (huv : V₀ u ≠ V₀ v)
    (k : ℕ → ℝ) : ∃ F : ℕ → ℝ → ℝ, (∀ i, Poly (F i)) ∧ ∀ f : Touch l,
    Tendsto (paramT p u v f) z.U (𝓝 (V₀ f)) ∧
    ∀ᶠ i in z.U, F i (paramT p u v f i) = chordScale d u v f i * error p u v k f i := by
  let F := fun i => func (d.A i) (d.V i) (gapScale z i) (chordOff p u v i) (chordSlope p u v i)
  refine ⟨fun i x => -k i / h₀ d u i * F i x,fun i => ?_,fun f => ?_⟩
  · simpa only [zero_mul,add_zero,zero_add] using add_linear (show Poly (F i) from func_poly _ _ _ _ _)
      0 0 (-k i / h₀ d u i)
  obtain ⟨ha,_,hf⟩ := coord_limit (intercept_zero hp huv) (slope_zero hp huv) (vel hp f)
  refine ⟨ha,?_⟩
  filter_upwards [hf,divided d u v f] with i hi he
  dsimp only [F,paramT]
  rw [func_eq _ _ _ _ _ _ hi,he,chordScale,error]
  have hw (k h D x y b : ℝ) : -k / h * (D^7 * ((x-y)*b)) = D^7 * (b/h) * (k*(y-x)) := by ring
  exact hw _ _ _ _ _ _

lemma steep_limit (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (d : Row l p) (hp : Correct z p)
    (hd : den a.s l.m = 0) {w : Node → Touch l} (hw : Function.Injective (fun j => V₀ (w j)))
    (k : ℕ → ℝ) (hb : ∀ j, Bd z.time (error p (w 0) (w 1) k (w j))) :
    ∃ P : ℝ → ℝ, Poly P ∧ ∀ f : Touch l,
      Tendsto (error p (w 0) (w 1) k f) z.U (𝓝 (P (V₀ f))) := by
  let u := w 0
  let v := w 1
  have huv : V₀ u ≠ V₀ v := hw.ne (by decide)
  have hb' (f) : Tendsto (chordScale d u v f) z.U (𝓝 1) := by
    have hy := (coord_limit (intercept_zero hp huv) (slope_zero hp huv) (vel hp f)).2.1
    simpa only [one_pow,one_mul] using (hy.pow 7).mul (coeff_limit ht hs hl d hp hd u v huv f)
  obtain ⟨F,hF,he⟩ := substitute hp d u v huv k
  have h₁ (j) : Bd z.time (fun i => F i (paramT p u v (w j) i)) := by
    have hn := ((hb' (w j)).mul (hb j).tend).norm
    refine ⟨‖1 * limU z.time (error p (w 0) (w 1) k (w j))‖+1,?_⟩
    filter_upwards [hn.eventually_le_const (lt_add_one _),(he (w j)).2] with i hi hi'
    rwa [hi']
  have h₂ : Tendsto (fun i j => paramT p u v (w j) i) z.U (𝓝 fun j => V₀ (w j)) :=
    tendsto_pi_nhds.mpr fun _ => (he _).1
  obtain ⟨P,hP⟩ := U.interpolate (t:=z.time) F hF hw h₂ h₁
  refine ⟨_,ev_poly P,fun f => ?_⟩
  have hlim := (hP (he f).1).div (hb' f) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [(he f).2,(hb' f).eventually_ne one_ne_zero] with i hi hn
  rw [Pi.div_apply,hi,mul_div_cancel_left₀ _ hn]

lemma steep_develop (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (d : Row l p) (hp : Correct z p)
    (hd : den a.s l.m = 0) (ρ : ℕ → ℝ) (S : Tune) : Develop l p ρ S := by
  intro b c d' σ _ _ _ _ _ w hw hb
  have hw' : Function.Injective (fun j => V₀ (w j)) := fun i j he => by
    by_contra hi;exact sep hd (u:=w i) (v:=w j) (hw.ne hi) he
  obtain ⟨A,B,u,v,hA,hB,he⟩ := Pole.split hp (hw'.ne (by decide)) hb
  let k i := c i / (z.r i * σ i)
  have hb' (j) : Bd z.time (error p (w 0) (w 1) k (w j)) := by
    have ha := ((hb j).tend.sub (hA.add (hB.mul (vel hp (w j))))).norm
    refine ⟨‖limU z.time (fun i => coeff b c d' p (w j) i / σ i) - (u + v * V₀ (w j))‖+1,?_⟩
    filter_upwards [ha.eventually_le_const (lt_add_one _)] with i hi
    rwa [he,add_sub_cancel_left] at hi
  obtain ⟨P,hP,hlim⟩ := steep_limit ht hs hl d hp hd hw' k hb'
  obtain ⟨e,he'⟩ := code_of (poly_pull (add_linear hP u v 1) l.b l.m)
  refine ⟨e,fun hn => (hn hd).elim, fun f => ?_⟩
  rw [←he']
  simp only [one_mul,add_comm l.b]
  exact ((hA.add (hB.mul (vel hp f))).add (hlim f)).congr fun i => (he f i).symm
end Pole
end Erdos104.Flex
