import Submission.Cu.WebTangent

/-! Ratios of two balanced variations. Reflection in a plane center would force
all variations there to be proportional. -/
noncomputable section
namespace Erdos104.Cu.Web

variable {K : Type} [Field K] [CharZero K] {k A B C : Subfield K}
  {p a b c u v w u' v' w' : Pt K} {x : K}

theorem variation (W : Web k A B C p a b c) :
    ∃ u v w : Pt K, contained u A ∧ contained v B ∧ contained w C ∧
      balance p a b c u v w ∧ u.1 ≠ 0 := by
  by_contra! h
  apply W.ga.1
  apply (alg_iff_der _ _).mpr
  intro D hd
  simpa using W.mv 1 0 (fun u v w hu hv hw t ↦ by simp [h u v w hu hv hw t]) D hd

/-- Extract the two coefficients of a linear expression in a moving slope. -/
theorem coeff {y s : K} {D : Dr K} (ds : D s ≠ 0) (dx : D x = 0) (dy : D y = 0)
    (e : x + s * y = 0) : x = 0 ∧ y = 0 := by
  have h := congrArg D e
  rw [map_add, D.leibniz, dx, dy, smul_zero, zero_add, zero_add, smul_eq_mul, map_zero] at h
  have hy := (mul_eq_zero.mp h).resolve_right ds
  exact ⟨by simpa [hy] using e, hy⟩

theorem vel_ne (hi : onC a p) (hp : ¬ Alg A p.1) (ma : contained a A)
    (mu : contained u A) (hn : u.1 ≠ 0) : vel p a u ≠ 0 := by
  obtain ⟨D,hd,dp⟩ := Sumset.witness hp
  intro hv
  have e := (normal hi u).symm
  rw [hv, mul_zero] at e
  exact hn (coeff (moves_slope hi (hd _ ma.1) dp) (hd _ mu.1) (hd _ mu.2) e).1

theorem local_vel (ma : contained a A) (mu : contained u A) : Over A p (vel p a u) := by
  intro D hd dp dq
  simp only [vel, map_add, D.leibniz, map_sub, dp, dq, hd _ ma.1, hd _ ma.2,
    hd _ mu.1, hd _ mu.2, sub_zero, smul_zero, add_zero]

theorem local_ratio (ma : contained a A) (mu : contained u A) (mu' : contained u' A) :
    Over A p (vel p a u / vel p a u') := by
  intro D hd dp dq
  rw [D.leibniz_div, local_vel ma mu D hd dp dq, local_vel ma mu' D hd dp dq,
    smul_zero, smul_zero, sub_zero, smul_zero]

theorem common_ratio (cell : Cell p a b c) (W : Web k A B C p a b c)
    (mu : contained u A) (mv : contained v B) (mu' : contained u' A) (mv' : contained v' B)
    (h : balance p a b c u v w) (h' : balance p a b c u' v' w') :
    Over k p (vel p a u / vel p a u') := by
  apply common cell W (local_ratio W.ma mu mu')
  rw [← mul_div_mul_left _ _ cell.bc, h.1, h'.1, mul_div_mul_left _ _ cell.ca]
  exact local_ratio W.mb mv mv'

/-- Transport the differential condition by conjugating the testing derivation. -/
theorem Over.image (h : Over k p x) (f : Aut k) : Over k (f p.1, f p.2) (f x) := by
  intro D hd dp dq
  let g : K →+ K :=
    { toFun := fun z ↦ f.symm (D (f z))
      map_zero' := by simp
      map_add' := by intros; simp }
  let E : Dr K := Derivation.mk' g.toRatLinearMap (by
    intro y z
    change f.symm (D (f (y*z))) = y • f.symm (D (f z)) + z • f.symm (D (f y))
    simp [D.leibniz, smul_eq_mul])
  have e (z) : E z = f.symm (D (f z)) := rfl
  have he : kill k E := by
    intro z hz
    rw [e, Orbit.fix f hz, hd z hz, map_zero]
  apply f.symm.injective
  rw [map_zero]
  exact h E he (by rw [e, show D (f p.1) = 0 from dp, map_zero])
    (by rw [e, show D (f p.2) = 0 from dq, map_zero])

def mirror (p a : Pt K) : Pt K := (a.1 + a.1 - p.1, a.2 + a.2 - p.2)

/-- Reflect the vertex by an automorphism. Only the finitely many coefficients
in the ratio have to be fixed, not the possibly uncountable center field. -/
theorem reflect [IsAlgClosed K] [Uncountable K] [Countable k]
    (hi : onC a p) (hp : ¬ Alg A p.1) (hk : k ≤ A)
    (ma : contained a A) (mu : contained u A) (mu' : contained u' A)
    (h : Over k p (vel p a u / vel p a u')) : Over k (mirror p a) (vel p a u / vel p a u') := by
  let S : Set K := {a.1,a.2,u.1,u.2,u'.1,u'.2}
  have hS : S ⊆ A := by simp [S, Set.insert_subset_iff, ma.1, ma.2, mu.1, mu.2, mu'.1, mu'.2]
  let L := Adj k S
  have hl : L ≤ A := Subfield.closure_le.mpr (Set.union_subset hk hS)
  have : Countable L := Orbit.countableAdj (by simp [S])
  obtain ⟨D,hd,dp⟩ := unitDer hp
  have he : kill L D := fun z hz ↦ hd z (hl hz)
  have t : ¬ Alg L p.1 := fun ht ↦ one_ne_zero (dp.symm.trans ((alg_iff_der _ _).mp ht D he))
  have t' : ¬ Alg L (a.1 + a.1 - p.1) := by
    intro ht
    have e := (alg_iff_der _ _).mp ht D he
    rw [map_sub, map_add, hd _ ma.1, dp, add_zero, zero_sub, neg_eq_zero] at e
    exact one_ne_zero e
  obtain ⟨f,hf⟩ := Orbit.move t t'
  obtain ⟨σ,hσ⟩ := Orbit.restrict (k := k) (fun {_} hz ↦ Orbit.mem_k hz) f
  have fix (z : K) (hz : z ∈ S) : σ z = z := (hσ _).trans (Orbit.fix f (Orbit.mem_s hz))
  have sa := fix a.1 (by simp [S])
  have sb := fix a.2 (by simp [S])
  have sp := (hσ _).trans hf
  have sq : σ p.2 = a.2 + a.2 - p.2 := by
    rw [Orbit.inc_eq hi, map_add, map_inv₀, map_sub, sa, sb, sp,
      show a.1 + a.1 - p.1 - a.1 = -(p.1-a.1) by ring, inv_neg]
    ring
  have neg (v : Pt K) (h1 : v.1 ∈ S) (h2 : v.2 ∈ S) : σ (vel p a v) = -vel p a v := by
    simp only [vel, map_add, map_mul, map_sub, fix _ h1, fix _ h2, sp, sq, sa, sb]
    ring
  have him := h.image σ
  rw [sp, sq, map_div₀, neg u (by simp [S]) (by simp [S]),
    neg u' (by simp [S]) (by simp [S]), neg_div_neg_eq] at him
  exact him

/-- Prescribe a variation at a plane point. -/
theorem prescribe (ha : plane k a) (r s : K) :
    ∃ D : Dr K, kill k D ∧ D a.1 = r ∧ D a.2 = s := by
  obtain ⟨D,hd,da⟩ := unitDer ha.1
  obtain ⟨E,he,eb⟩ := unitDer ha.2
  have ea : E a.1 = 0 := he _ (Orbit.mem_s rfl)
  let F := r • D + (s - r * D a.2) • E
  have e (z) : F z = r * D z + (s - r * D a.2) * E z := rfl
  refine ⟨F, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [e, hd z hz, he z (Orbit.mem_k hz)]; ring
  · rw [e, da, ea]; ring
  · rw [e, eb]; ring

theorem pin {D F : Dr K} (hk : k ≤ A) (hf : kill A F) (fx : F x = 1) (hd : kill k D) :
    ∃ E : Dr K, kill k E ∧ agrees A E D ∧ E x = 0 := by
  let E := D - D x • F
  have e (z) : E z = D z - D x * F z := rfl
  have he : agrees A E D := by
    intro z hz
    rw [e, hf z hz, mul_zero, sub_zero]
  exact ⟨E, fun z hz ↦ (he z (hk hz)).trans (hd z hz), he,
    by rw [e, fx, mul_one, sub_self]⟩

/-- For a plane center, an invariant of both vertices is stationary along the
circle with the center fixed: split that motion into two motions fixing one vertex each. -/
theorem along {F : Dr K} (hi : onC a p) (hk : k ≤ A) (ma : contained a A)
    (ha : plane k a) (hf : kill A F) (fp : F p.1 = 1)
    (h : Over k p x) (h' : Over k (mirror p a) x) : F x = 0 := by
  obtain ⟨G,hg,ga,gb⟩ := prescribe ha 1 (F p.2)
  obtain ⟨D,hd,he,dp⟩ := pin hk hf fp hg
  have da := (he _ ma.1).trans ga
  have db := (he _ ma.2).trans gb
  have dq : D p.2 = 0 := by
    have d := incident hi D
    have f := incident hi F
    rw [fp, hf _ ma.1, hf _ ma.2, mul_zero, add_zero] at f
    rw [dp, da, db, f, zero_add] at d
    exact (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one hi))
  have ht : kill k (D+F+F) := by
    intro z hz
    rw [Derivation.add_apply, Derivation.add_apply, hd z hz, hf z (hk hz), add_zero, add_zero]
  have e := h' _ ht (by
    simp only [mirror, Derivation.add_apply, map_sub, map_add, dp, da, fp, hf _ ma.1]; ring) (by
    simp only [mirror, Derivation.add_apply, map_sub, map_add, dq, db, hf _ ma.2]; ring)
  rw [Derivation.add_apply, Derivation.add_apply, h D hd dp dq, zero_add, ← two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left two_ne_zero

theorem proportional {F : Dr K} (hi : onC a p) (ma : contained a A) (hf : kill A F)
    (fp : F p.1 = 1) (mu : contained u A) (mu' : contained u' A) (hn : vel p a u' ≠ 0)
    (hr : F (vel p a u / vel p a u') = 0) : u'.2 * u.1 + (-u'.1) * u.2 = 0 := by
  let r := vel p a u / vel p a u'
  have e : vel p a u = r * vel p a u' := (div_mul_cancel₀ _ hn).symm
  have eq : u.1 - r*u'.1 + slope p a * (u.2 - r*u'.2) = 0 := by
    linear_combination (p.1-a.1) * e - normal hi u + r * normal hi u'
  have dr : F r = 0 := hr
  have hs := moves_slope hi (hf _ ma.1) (fp.trans_ne one_ne_zero)
  obtain ⟨h1,h2⟩ := coeff hs (x := u.1 - r*u'.1) (y := u.2 - r*u'.2)
    (by rw [map_sub, F.leibniz, hf _ mu.1, hf _ mu'.1, dr]; simp)
    (by rw [map_sub, F.leibniz, hf _ mu.2, hf _ mu'.2, dr]; simp) eq
  linear_combination u'.2 * h1 - u'.1 * h2

/-- Full mobility rules out a plane center: any two allowable variations there
would be proportional, whereas all derivations must lie in their span. -/
theorem center_dep [IsAlgClosed K] [Uncountable K] [Countable k]
    (cell : Cell p a b c) (W : Web k A B C p a b c) (hp : ¬ Alg A p.1) :
    Alg (Adj k {a.1}) a.2 := by
  by_contra hn
  obtain ⟨u',v',w',mu',mv',-,h',ne⟩ := variation W
  have nv := vel_ne cell.ia hp W.ma mu' ne
  obtain ⟨F,hf,fp⟩ := unitDer hp
  obtain ⟨D,hd,db⟩ := unitDer hn
  have da : D a.1 = 0 := hd _ (Orbit.mem_s rfl)
  have e := W.mv u'.2 (-u'.1) (by
    intro u v w mu mv _ h
    have r := common_ratio cell W mu mv mu' mv' h h'
    have s := reflect cell.ia hp W.ab.1 W.ma mu mu' r
    exact proportional cell.ia W.ma hf fp mu mu' nv
      (along cell.ia W.ab.1 W.ma ⟨W.ga.1, hn⟩ hf fp r s)) D (fun z hz ↦ hd z (Orbit.mem_k hz))
  rw [da, db, mul_zero, zero_add, mul_one, neg_eq_zero] at e
  exact ne e

end Erdos104.Cu.Web
