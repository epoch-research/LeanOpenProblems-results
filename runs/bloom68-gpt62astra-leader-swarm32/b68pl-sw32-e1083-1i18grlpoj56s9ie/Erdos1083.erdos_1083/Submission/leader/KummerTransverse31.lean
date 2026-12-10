import Submission.KummerRedirect31
import Submission.OrdinaryCutFamily31
import Submission.KummerFrameCut
import Submission.ShiftedSamples

/-! # Full effective certificates for point and whole-ray Kummer descent

The ordinary component-family estimates, applied to the *full* Kummer pullback of a
candidate, give one bounded equation transverse to at least one of its lifted branches.
Every such equation vanishes on all branches, so an appropriate Kummer piece belongs to
the downstairs prime while its frame derivative does not. This derivative cuts the
noninvariant component properly and still vanishes on every horizontal sample beneath it.
Only one further heavy degree `D` is spent when taking the derivative. The chosen
multiplier depends only on the number of ambient coordinates, not on the sample, branch,
field extension, multiplicity, presentation, derivative or degree `D`.
-/

namespace Erdos1083.KummerCert
open MvPolynomial KummerPieces WeightedDescent
noncomputable section

variable {σ K k₀ : Type*} [Field K] [Field k₀] [Algebra k₀ K] [Fintype σ]
variable [IsAlgClosed K] [CharZero K] [CharZero k₀]
local notation "Pols" => MvPolynomial σ K

/-- Fixed increase in degree at each recursive step, including the final frame-derivative fee. -/
def grow (m : ℕ) := 16*(m+1)^2 + 1

theorem grow_pos (m : ℕ) : 0 < grow m := Nat.zero_lt_succ _

/-- A bounded-weight transverse relation on a nonstable component of an arbitrary
boundedly presented system of weighted equations. This conclusion is about the ordinary
weight of the input relation `g`, before applying the possibly degree-raising derivative. -/
theorem transverse_relation
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (d : Derivation k₀ K K) (v : σ → Pols)
    (hv : ∀ i, w i ≠ 1 → v i = 0) {I P : Ideal Pols} (hP : P ∈ I.minimalPrimes)
    {L : ℕ} (hL : 0 < L) (hpres : Presented (lift w) L I)
    (hX : ∀ i, w i ≠ 1 → X i ∉ P) (hn : ∃ g ∈ P, FrameDerivation.lift d v g ∉ P) :
    ∃ g ∈ P, (lift w g).totalDegree ≤ (16*(Fintype.card σ+1)^2)*L ∧
      FrameDerivation.lift d v g ∉ P := by
  classical
  have hprime : P.IsPrime := hP.isPrime
  let U := KummerAlternatives.liftComponents w P
  have hne : P.map (lift w).toRingHom ≠ ⊤ :=
    (Ideal.map_eq_top_iff _ (kummerLift_injective w hw) (kummerLift_finite w hw).to_isIntegral).not.mpr hprime.ne_top
  have hU : U.Nonempty := by
    obtain ⟨⟨Q,hQ⟩⟩ := Ideal.nonempty_minimalPrimes hne
    exact ⟨Q,Affine.mem_components.mpr hQ⟩
  have hprq := KummerRedirect.lift_primes w hw I P hP
  obtain ⟨E,hE,hdeg⟩ := KummerRedirect.presented_upstairs (lift w) hpres
  have hmin (Q : Ideal Pols) (hQ : Q ∈ U) : Q ∈ (Ideal.span (E : Set Pols)).minimalPrimes ∧
      Affine.dim K Q = Affine.dim K P := by simpa only [hE] using (hprq Q hQ).2
  let m := Fintype.card σ
  let s := 2*(m*L)+1
  let t := (16*(m+1)^2)*L - s
  have hs : s ≤ (2*m+1)*L := by dsimp [s]; nlinarith
  have hsch := KummerAlternatives.degree_schedule m (Affine.dim K P) L (16*(m+1)^2) s hL
    (affineDim_le_card P) hs le_rfl
  have ht : 5*(Affine.dim K P)*(s + Affine.dim K P) ≤ t := hsch.2
  have hsum : s + t = (16*(m+1)^2)*L := Nat.add_sub_of_le hsch.1
  obtain ⟨g,hg,hdg⟩ := hn
  have hn' (Q : Ideal Pols) (hQ : Q ∈ U) : ∃ f ∈ Q, FrameDerivation.lift d (KummerFrameCut.up w v) f ∉ Q := by
    exact ⟨lift w g, KummerFrameCut.nonstable_above d w v hv (hprq _ hQ).1.symm hg hdg⟩
  obtain ⟨F,hF,hUall,Q,hQ,hout⟩ := KummerOrdinary.family_jet d (KummerFrameCut.up w v)
    L E hL hdeg (Affine.dim K P) t U hU hmin hn' ht
  have hrad : F ∈ KummerAlternatives.liftRad w P := by
    rw [KummerAlternatives.liftRad_eq_iInf, Ideal.mem_iInf]
    exact fun q => hUall q.val q.property
  obtain ⟨g,hg,hweight,hg'⟩ := KummerFrameCut.exists_weighted_transverse d w hw v hv P Q
    hX (hprq Q hQ).1.ge hrad hout
  exact ⟨g,hg,(KummerAlternatives.totalDegree_lift_le_weight w g).trans
    (hweight.trans (hF.trans_eq hsum)),hg'⟩

/-- Complete pair of `Certificates` for any family of frame-preserved samples. All degree,
Hilbert-function, dimension, normalized projection, relative separation and bounded-
conormal inputs are constructed here. Only the actual velocity bounds and off-branch
condition refer to the specific differential frame. -/
theorem certificates {ι τ : Type*} (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (d : ι → Derivation k₀ K K) (v : ι → σ → Pols) (s : Samples Pols τ)
    (hhor : s.horizontal = fun P => ∀ i f, f ∈ P → FrameDerivation.lift (d i) (v i) f ∈ P)
    (D G : ℕ) (hD : 0 < D) (hG : grow (Fintype.card σ) ≤ G)
    (hX : ∀ z i, w i ≠ 1 → X i ∉ s.ideal z)
    (hv : ∀ j i, w i ≠ 1 → v j i = 0)
    (hcost : ∀ j f, (lift w (FrameDerivation.lift (d j) (v j) f)).totalDegree ≤ (lift w f).totalDegree+D) :
    Certificates (lift w) (KummerRedirect.geometry w hw) s G D := by
  have hG' : 16*(Fintype.card σ+1)^2 ≤ G := (Nat.le_succ _).trans hG
  refine ⟨KummerRedirect.sample_redirects w hw s KummerOrdinary.family_lower G D hG' hD hX, ?_⟩
  intro I P hP L hDL hpres hnh hsample
  rw [hhor] at hnh
  push Not at hnh
  obtain ⟨i,g,hg,hδg⟩ := hnh
  obtain ⟨z,hz⟩ := hsample
  have hx j hj : X j ∉ P := fun h => hX z j hj (hz h)
  obtain ⟨g',hg',hdeg,hh⟩ := transverse_relation w hw (d i) (v i) (hv i) hP
    (hD.trans_le hDL) hpres hx ⟨g,hg,hδg⟩
  refine ⟨FrameDerivation.lift (d i) (v i) g', (mem_window ..).mpr ?_, hh, ?_⟩
  · refine (hcost _ _).trans ((Nat.add_le_add hdeg hDL).trans ?_)
    exact (Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right L hG)
  · intro z' hz'
    exact (hhor ▸ s.fixed z') i g' (hz' hg')

section Shifted
variable {V H ι τ : Type*} [Fintype H] [Fintype V]
open ShiftedSamples
open TranslationFrame (Pol weight)

/-- Positivity of the light/heavy weights in the chart geometry. -/
theorem positive_weights (V H : Type*) (D : ℕ) (hD : 0 < D) : ∀ i, 0 < weight H V D i :=
  fun i => Sum.recOn i (fun _ => Nat.one_pos) (fun _ => hD)

/-- Actual shifted-sample certificate, uniform in all sample families and frame matrices.
The shift is required to avoid heavy coordinate divisors only on this family, not on all
points or all branches. Use `point`, `rays` or `parametric` to choose it automatically. -/
theorem shifted (ds : ι → Derivation k₀ K K) (M : V → H → K) (c : H → k₀)
    (s : Samples (Pol H V K) τ) (hhor : s.horizontal = Horizontal ds M c)
    (D G : ℕ) (hD : 0 < D) (hG : grow (Fintype.card (V ⊕ H)) ≤ G)
    (hX : ∀ z j, X (Sum.inr j) ∉ s.ideal z) :
    Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD)) s G D := by
  apply certificates (weight H V D) _ ds (fun i => velocity (ds i) M c) s hhor D G hD hG
  · rintro z (j|i) hi
    · exact (hi rfl).elim
    · exact hX z i
  · rintro j (a|h) hheavy
    · exact (hheavy rfl).elim
    · exact velocity_hidden ..
  · exact fun i f => frame_degree (ds i) M c D hD f

/-- Pick one hidden shift and certify all components of every future system for this
unshifted collection of genuine point, parametric, or ray sample primes. -/
theorem choose_shift [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (s : Samples (Pol H V K) τ) (hf : ∀ z, P21FrameSamples.Horizontal ds M (s.ideal z))
    (D G : ℕ) (hD : 0 < D) (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (shiftSamples ds M c s hf).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (shiftSamples ds M c s hf) G D := by
  obtain ⟨c,hc⟩ := exists_unramified ds M s hf
  exact ⟨c,hc,shifted ds M c _ rfl D G hD hG hc⟩

/-- Effective cut/redirect certificates for the true finite translated physical point family. -/
theorem point [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (a : τ → H → k₀) (b : τ → V → k₀) (D G : ℕ) (hD : 0 < D)
    (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (pointSamples ds M c a b).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (pointSamples ds M c a b) G D :=
  choose_shift ds M (P21FrameSamples.pointSamples ds M a b) (P21FrameSamples.pointSamples ds M a b).fixed
    D G hD hG

/-- Effective cut/redirect certificates for the true finite parametric prime sample family. -/
theorem parametric {ρ : Type*} [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (x : τ → V ⊕ H → MvPolynomial ρ k₀) (D G : ℕ) (hD : 0 < D)
    (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (paramSamples ds M c x).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (paramSamples ds M c x) G D :=
  choose_shift ds M (P21FrameSamples.paramSamples ds M x) (P21FrameSamples.paramSamples ds M x).fixed
    D G hD hG

/-- Effective cut/redirect certificates for an entire ray in each label, with one
uniform shift even if many different branches meet a sampled line. -/
theorem rays [Finite τ] (ds : ι → Derivation k₀ K K) (M : V → H → K)
    (u : τ → V ⊕ H → k₀) (D G : ℕ) (hD : 0 < D)
    (hG : grow (Fintype.card (V ⊕ H)) ≤ G) :
    ∃ c : H → k₀, (∀ z j, X (Sum.inr j) ∉ (raySamples ds M c u).ideal z) ∧
      Certificates (lift (weight H V D)) (KummerRedirect.geometry _ (positive_weights V H D hD))
        (raySamples ds M c u) G D :=
  choose_shift ds M (P21FrameSamples.lineSamples ds M 0 u) (P21FrameSamples.lineSamples ds M 0 u).fixed
    D G hD hG

end Shifted
end
end Erdos1083.KummerCert
