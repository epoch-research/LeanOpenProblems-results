import Submission.ChipAngle
import Submission.ChipsAsym
import Submission.ChipsHull

/-! Assemble a unit-distance graph from a finite cover of a labeled bipartite graph. -/
open E97Angle EuclideanGeometry Filter Real
open scoped Topology
namespace E97Cloud
noncomputable section

def pole (side : Bool) : ℝ := if side then π else 0

private theorem opp_cos {u v : Bool} (huv : u ≠ v) {c d y : ℝ} (hd : d - c = y ∨ d - c = -y) :
    cos ((pole v - d) - (pole u - c)) = cos (π - y) := by
  have hp : cos (pole v - pole u) = -1 ∧ sin (pole v - pole u) = 0 := by
    cases u <;> cases v <;> simp_all [pole]
  rw [show (pole v - d) - (pole u - c) = (pole v - pole u) - (d - c) by ring,
    cos_sub, hp.1, hp.2, cos_pi_sub]
  rcases hd with hd | hd <;> simp [hd]

/-- A chip on each pose labels a vertex. Distinct colors on the same cap must have strict radial
separation slack, while distinct poses of the same height are allowed to coalesce. -/
theorem make {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    (S : ι → Finset E) (cap : ι → Bool) (h x : ι → ℝ) (a b t : E → ℝ)
    (edgeSq : ∀ e, a e + b e = t e ^ 2) (edgePos : ∀ e, 0 < t e)
    (weighted : ∀ i j, (∑ e ∈ S i, t e) - ∑ e ∈ S j, t e = x j - x i)
    (margin : ∀ i j, cap i = cap j → h i ≠ h j → 0 < h i - h j + 2*(x j-x i)^2)
    (ngh : ∀ i, ∃ J : Finset ι, 4 ≤ J.card ∧ Set.InjOn h J ∧ ∀ j ∈ J, cap j ≠ cap i ∧
      ∃ e, ((h i = a e ∧ h j = b e) ∨ (h i = b e ∧ h j = a e)) ∧
        ∀ F : E → ℝ, (∑ v ∈ S j, F v) - ∑ v ∈ S i, F v = F e ∨
          (∑ v ∈ S j, F v) - ∑ v ∈ S i, F v = -F e) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧
      ∀ p ∈ A, (A.filter (fun q ↦ dist p q = 1)).card ≥ 4 := by
  classical
  let B (i : ι) (z : ℝ) := ∑ e ∈ S i, bend (a e) (b e) z
  let T (i : ι) (z : ℝ) := pole (cap i) - B i z
  have hD (i : ι) : HasDerivAt (B i) (k * ∑ e ∈ S i, t e) 0 := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum fun e _ => bend_deriv (edgeSq e) (edgePos e)
  have hT (i : ι) : HasDerivAt (T i) (-(k * ∑ e ∈ S i, t e)) 0 := by
    simpa only [zero_sub] using (hasDerivAt_const (0:ℝ) (pole (cap i))).fun_sub (hD i)
  have hT0 (i : ι) : T i 0 = pole (cap i) := by simp [T,B]
  have hsup (i j : ι) : ∀ᶠ z in 𝓝[≠] (0:ℝ), h i ≠ h j →
      R (h j) z * cos (T j z - T i z) < R (h i) z := by
    by_cases hh : h i = h j
    · exact Eventually.of_forall fun _ hne => (hne hh).elim
    by_cases hc : cap i = cap j
    · have h0 : T j 0 - T i 0 = 0 := by rw [hT0, hT0, hc, sub_self]
      have hdelta : HasDerivAt (fun z => T j z - T i z) (k * (x j - x i)) 0 := by
        apply ((hT j).fun_sub (hT i)).congr_deriv
        rw [←weighted i j]; ring
      have hs := ChipsAsym.same (a:=h i) (b:=h j) h0 hdelta (by linarith [margin i j hc hh])
      exact hs.mono fun z hz _ => hz
    · have h0 : cos (T j 0 - T i 0) < 1 := by
        rw [hT0, hT0]
        rcases e1 : cap i <;> rcases e2 : cap j <;> simp_all [pole]
      have hs := ChipsAsym.opp (a:=h i) (b:=h j) ((hT j).fun_sub (hT i)).continuousAt h0
      exact (hs.filter_mono nhdsWithin_le_nhds).mono fun z hz _ => hz
  have hu (e : E) : 0 < a e + b e := (edgeSq e).symm ▸ sq_pos_of_pos (edgePos e)
  have hall : ∀ᶠ z in 𝓝[≠] (0:ℝ), z ≠ 0 ∧ (∀ i, 0 < R (h i) z) ∧
      (∀ i j, h i ≠ h j → R (h j) z * cos (T j z - T i z) < R (h i) z) ∧
      ∀ e, R (a e) z ^2 + R (b e) z ^2 - 2*R (a e) z*R (b e) z*cos (π-bend (a e) (b e) z) = 1 := by
    exact (show ∀ᶠ z in 𝓝[≠] (0:ℝ), z ≠ 0 from self_mem_nhdsWithin).and <|
      (eventually_all.mpr (fun i => (ChipsAsym.radial_pos (h i)).filter_mono nhdsWithin_le_nhds)).and <|
      (eventually_all.mpr fun i => eventually_all.mpr (hsup i)).and <|
      eventually_all.mpr fun e => (bend_unit (hu e)).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hr,hs,he⟩ := hall.exists
  apply ChipsHull.make (fun i => R (h i) z) (fun i => T i z) hr
  · intro i j hne; apply hs i j; exact fun eq => hne (congrArg (fun h => R h z) eq)
  · intro i
    obtain ⟨J,hcard,hj,hinc⟩ := ngh i
    refine ⟨J,hcard,?_,?_⟩
    · intro u hu v hv heq
      exact hj hu hv (mul_left_cancel₀ (pow_ne_zero 2 hz) (add_left_cancel heq))
    · intro j hj'
      obtain ⟨hc,e,hp,hstep⟩ := hinc j hj'
      have hcos : cos (T j z - T i z) = cos (π - bend (a e) (b e) z) :=
        opp_cos hc.symm (hstep (fun v => bend (a v) (b v) z))
      rw [hcos]
      rcases hp with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [h1,h2]
      · exact he e
      · linarith only [he e]
end
end E97Cloud
