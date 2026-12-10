import Submission.PlaceRoots

/-! # Exact power reparameterization at a ramified place

If `ord_w π = e > 0`, then after an honest analytic change of coordinate the
meromorphic model of the splitting field sends `π` exactly to `s^e`, not just
to a function asymptotic to a constant times `s^e`. The ramified Euler
operator on ordinary germs is then exactly `s/e * d/ds`.
-/
noncomputable section
open Filter Polynomial TauCeti
open scoped Topology
namespace Erdos104.PlaceSplit
open PlaceShift

/-- A ramified scalar branch straightened by an analytic coordinate with unit derivative. -/
theorem exact_power (f : ℂ → ℂ) (hf : MeromorphicAt f 0) (n : ℕ) (hn : 0 < n)
    (ho : meromorphicOrderAt f 0 = ((n:ℤ) : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ deriv g 0 ≠ 0 ∧
      (f ∘ g) =ᶠ[𝓝[≠] 0] fun s => s^n := by
  obtain ⟨u,hu,hu0,hfu⟩ := (meromorphicOrderAt_eq_int_iff hf).mp ho
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) hn
  have ha0 : a ≠ 0 := by rintro rfl; simp [hn.ne'] at ha; exact hu0 ha.symm
  let h := fun t => a * (u t / u 0)^((n:ℂ)⁻¹)
  have hroot (t : ℂ) : h t ^ n = u t := by
    simp only [h,mul_pow,Complex.cpow_nat_inv_pow _ hn.ne',ha]; field_simp
  have hh : AnalyticAt ℂ h 0 := analyticAt_const.mul <|
    (hu.div analyticAt_const hu0).cpow analyticAt_const (by simp [hu0])
  let j := fun t => t * h t
  have hj : AnalyticAt ℂ j 0 := analyticAt_id.mul hh
  have hj' : deriv j 0 ≠ 0 := by
    have he := ((hasDerivAt_id (0:ℂ)).mul hh.differentiableAt.hasDerivAt).deriv
    change deriv j 0 = _ at he
    rw [he]; simpa [h,hu0] using ha0
  have sj : j 0 = 0 := by simp [j]
  let g := hj.hasStrictDerivAt.localInverse _ _ _ hj'
  have hg0 : g 0 = 0 := by
    simpa only [sj] using (hj.hasStrictDerivAt.eventually_left_inverse hj').self_of_nhds
  have hg : AnalyticAt ℂ g 0 := sj ▸ hj.analyticAt_localInverse hj'
  have hgd : deriv g 0 ≠ 0 := by
    have he := (hj.hasStrictDerivAt.to_localInverse hj').hasDerivAt.deriv
    change deriv g (j 0) = _ at he; rw [sj] at he; rw [he]; exact inv_ne_zero hj'
  have hgn : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) := by simpa only [hg0] using hg.differentiableAt.hasDerivAt.tendsto_nhdsNE hgd
  have hgj : ∀ᶠ t in 𝓝[≠] (0:ℂ), j (g t) = t := by
    exact (sj ▸ hj.hasStrictDerivAt.eventually_right_inverse hj').filter_mono nhdsWithin_le_nhds
  refine ⟨g,hg,hg0,hgd,?_⟩
  filter_upwards [hgn.eventually hfu, hgj] with t ht ht'
  change f (g t) = t^n
  rw [ht]
  conv_rhs => rw [←ht']
  change (g t - 0)^(n:ℤ) • u (g t) = (g t * h (g t))^n
  rw [sub_zero,zpow_natCast,smul_eq_mul, mul_pow, hroot]

private def pre {α β γ : Type*} [CommRing γ] {l : Filter α} {r : Filter β}
    (g : β → α) (hg : Tendsto g r l) : l.Germ γ →+* r.Germ γ where
  toFun f := f.compTendsto g hg
  map_zero' := rfl
  map_one' := rfl
  map_add' f h := Germ.inductionOn₂ f h (fun _ _ => rfl)
  map_mul' f h := Germ.inductionOn₂ f h (fun _ _ => rfl)

variable {F : Type*} [Field F] [Algebra ℂ F] {w : Place ℂ F} (m : Model w)
/-- An unramified analytic change of the local parameter preserves all field identities and
orders of the entire model. -/
def Model.reparam (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0)
    (hgd : deriv g 0 ≠ 0) : Model w := by
  have hgn : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) := by simpa only [hg0] using hg.differentiableAt.hasDerivAt.tendsto_nhdsNE hgd
  exact {
    rep := fun x => m.rep x ∘ g
    hom := (pre g hgn).comp m.hom
    rel := fun x => by rw [RingHom.comp_apply,m.rel]; rfl
    fixed := fun a => by rw [RingHom.comp_apply,m.fixed]; rfl
    mero := fun x => ((show MeromorphicAt (m.rep x) (g 0) by rw [hg0]; exact m.mero x)).comp_analyticAt hg
    ord := fun hx => by rw [meromorphicOrderAt_comp_of_deriv_ne_zero hg hgd,hg0,m.ord hx] }

/-- A splitting field with exact integer ramification chart of a *base* uniformizer. -/
theorem ramified_model {K : Type*} [Field K] [Algebra ℂ K] (hK : IsFunctionField ℂ K)
    (v : Place ℂ K) (π : K) (hπ : v.ord π = 1) (P : K[X]) :
    ∃ (w : Place ℂ P.SplittingField) (e : ℕ) (m : Model w),
      0 < e ∧ (∀ x : K, w.ord (algebraMap K P.SplittingField x) = (e:ℤ) * v.ord x) ∧
      m.rep (algebraMap K P.SplittingField π) =ᶠ[𝓝[≠] (0:ℂ)] (fun t => t^e) := by
  obtain ⟨w,n,_,m,hn,hw,_,_⟩ := splitting_place hK v P
  lift n to ℕ using hn.le
  have hpos : 0 < n := by exact_mod_cast hn
  have hp : π ≠ 0 := by rintro rfl; simp at hπ
  let z := algebraMap K P.SplittingField π
  have hz : z ≠ 0 := by simpa [z] using (algebraMap K P.SplittingField).injective.ne_iff.mpr hp
  have ho := m.ord hz
  simp only [z,hw,hπ,mul_one] at ho
  obtain ⟨g,hg,hg0,hgd,he⟩ := exact_power (m.rep z) (m.mero z) n hpos ho
  exact ⟨w,n,m.reparam g hg hg0 hgd,hpos,hw,he⟩

end Erdos104.PlaceSplit
