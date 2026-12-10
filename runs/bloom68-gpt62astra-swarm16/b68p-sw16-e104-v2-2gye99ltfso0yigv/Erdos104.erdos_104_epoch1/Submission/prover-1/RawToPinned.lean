import Submission.MixedFromRedraw
import Submission.RawRedrawDefs

/-! # A pinned scalar-specialization redraw as two ordinary Cartesian snapshots

Use the old affine complex site as an address for its new pair of complex
Cartesian coordinates. This is well-defined by site injectivity in the first
snapshot. The only tests used are among the default guards. -/

noncomputable section
namespace Erdos104.RawRedraw
open Finset CapturedReal MixedFromRedraw CleanOrdinaryRedraw CircleRadChart
open scoped Classical

private def aff (x : Plane ℝ) : ℂ := ⟨x.1,x.2⟩
private theorem aff_inj : Function.Injective aff := fun _ _ he => Prod.ext (congrArg Complex.re he) (congrArg Complex.im he)
private theorem d2_aff (x y : Plane ℝ) : d2 (aff x) (aff y) = sqDist x y := by
  simp only [d2, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, sqDist, aff, sq]
private theorem swap_sq {R : Type*} [CommRing R] (x y : Plane R) : sqDist x y = sqDist y x := by
  unfold sqDist; ring
private theorem cast_sq (x y : Plane ℝ) : sqDist (castPt x) (castPt y) = ((sqDist x y:ℝ):ℂ) := by
  change ((x.1:ℂ)-y.1)^2+((x.2:ℂ)-y.2)^2 = ↑((x.1-y.1)^2+(x.2-y.2)^2)
  norm_cast

private theorem reflect_side {v h : ℕ} {s : Slots v h} {t : Finset (Test v h)}
    {p : Drawing ℝ v h} {y : Drawing ℂ v h} (D : PinnedRedraw s t p y) (i k : Fin v) :
    Reflects (d2 (aff (p (.inl i))) (aff (p (.inl k)))) (quad (y (.inl i) - y (.inl k))) := by
  have mt : UltraSpread.Matches (guards v h) (scalars (castPt ∘ p)) (scalars y) :=
    fun g hg => D.tests g (mem_union_left _ hg)
  have get (n : ℕ) (hn : n ∈ ({0,1,4} : Finset ℕ)) :
      quad (y (.inl i) - y (.inl k)) = (n:ℂ) → d2 (aff (p (.inl i))) (aff (p (.inl k))) = (n:ℝ) := by
    intro he
    have hr := (guard_dist_iff mt (.inl i) (.inl k) hn).mpr he
    change sqDist (castPt _) (castPt _) = _ at hr
    rw [cast_sq] at hr
    rw [d2_aff]
    exact_mod_cast hr
  exact ⟨by simpa only [Nat.cast_zero] using get 0 (by simp),
    by simpa only [Nat.cast_ofNat] using get 4 (by simp)⟩

private theorem no_dense {v h J m : ℕ}
    (no : ∀ {E : Type} (S : Finset E) (a b c q : E → ℂ) (q' : E → CP) (gB gC : ℂ → CP)
      (n : ℕ), m ≤ n → (S.image a).card ≤ n → (S.image b).card ≤ n → (S.image c).card ≤ n →
        GenuineOn S a b c q → RedrawOn S a b c q' gB gC → n^2 ≤ J*S.card → False)
    (s : Slots v h) {t : Finset (Test v h)} {p : Drawing ℝ v h} {y : Drawing ℂ v h}
    (D : PinnedRedraw s t p y) (hn : m ≤ v) (hd : v^2 ≤ J*h) : False := by
  let x (i : Fin v) := aff (p (.inl i))
  let z (i : Fin v) := y (.inl i)
  let q (e : Fin h) := aff (p (.inr e))
  let q' (e : Fin h) := y (.inr e)
  let u (j : Fin 3) (e : Fin h) := x (s e j)
  let g (w : ℂ) := if hh : ∃ i, x i = w then z hh.choose else (0 : CP)
  have hx : Function.Injective x := aff_inj.comp D.original.sites
  have gx (i : Fin v) : g (x i) = z i := by
    have hw : ∃ k, x k = x i := ⟨i,rfl⟩
    exact (dif_pos hw).trans (congrArg z (hx hw.choose_spec))
  have gu (e : Fin h) (j : Fin 3) : g (u j e) = z (s e j) := gx _
  have pin (e : Fin h) : pt (u 0 e) = z (s e 0) := (D.pinned e).symm
  have cap (j : Fin 3) : (univ.image (u j)).card ≤ v := by
    refine (card_le_card ?_).trans (show (univ.image x).card ≤ v by simpa using card_image_le (f := x) (s := univ))
    intro w hw; obtain ⟨e,_,rfl⟩ := mem_image.mp hw; exact mem_image_of_mem _ (mem_univ (s e j))
  have genuine : GenuineOn univ (u 0) (u 1) (u 2) q := by
    refine ⟨(aff_inj.comp D.original.centers).injOn, fun e _ => ?_,fun e _ => ?_⟩
    · have hi := hx.comp (D.original.distinct e)
      exact ⟨hi.ne (by decide),hi.ne (by decide),hi.ne (by decide)⟩
    · have hu (j : Fin 3) : d2 (q e) (u j e) = 1 :=
        (d2_aff _ _).trans ((swap_sq _ _).trans (D.original.bars e j))
      exact ⟨hu 0,hu 1,hu 2⟩
  have redraw : RedrawOn univ (u 0) (u 1) (u 2) q' g g := by
    refine ⟨fun e _ => ?_,fun e _ => ?_,fun e _ => ?_⟩
    · rw [gu]; exact D.moved e
    · rw [pin,gu,gu]
      have hu (j : Fin 3) : quad (q' e - z (s e j)) = 1 := (swap_sq _ _).trans (D.redraw.bars e j)
      exact ⟨hu 0,hu 1,hu 2⟩
    · change Reflects _ (quad (g (u 1 e) - pt (u 0 e))) ∧ Reflects _ (quad (g (u 2 e) - pt (u 0 e))) ∧ _
      rw [pin,gu,gu]; exact ⟨reflect_side D _ _,reflect_side D _ _,reflect_side D _ _⟩
  exact no univ (u 0) (u 1) (u 2) q q' g g v hn (cap 0) (cap 1) (cap 2) genuine redraw (by simpa using hd)

/-- Density cutoffs for the finite ordinary snapshots imply the real epsilon
estimate on every finite redraw, including all larger named-site capacities. -/
theorem raw_to_pinned (law : RawBound) : PinnedRedrawBound := by
  apply pinnedRedrawBound_of_exact
  intro η hη
  obtain ⟨J,hJ⟩ := exists_nat_ge (1/η)
  have hJpos : 0 < J := by exact_mod_cast (lt_of_lt_of_le (one_div_pos.mpr hη) hJ)
  obtain ⟨m,hm⟩ := law J hJpos
  refine ⟨m,fun v hv h s => ⟨∅,fun p y D => ?_⟩⟩
  have he : (J:ℝ)*(h:ℝ) ≤ (v:ℝ)^2 := by exact_mod_cast (lt_of_not_ge (no_dense hm s D hv)).le
  have hh : 1 ≤ (J:ℝ)*η := (div_le_iff₀ hη).mp hJ
  calc
    (h:ℝ) = 1*h := (one_mul _).symm
    _ ≤ ((J:ℝ)*η)*h := by gcongr
    _ = η*((J:ℝ)*h) := by ring
    _ ≤ η*(v:ℝ)^2 := by gcongr

end Erdos104.RawRedraw
