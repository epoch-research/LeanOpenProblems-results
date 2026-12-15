import Submission.Cu.Shapes
import Submission.Cu.Sumset

/-! Differential geometry at the vertex of a web. -/
noncomputable section
namespace Erdos104.Cu.Web

variable {K : Type} [Field K] {k A B C : Subfield K} {p a b c u v w : Pt K}

def slope (p a : Pt K) : K := (p.1 - a.1)^2

theorem rotate (cell : Cell p a b c) : Cell p b c a :=
  ⟨cell.ib, cell.ic, cell.ia, cell.bc, cell.ca, cell.ab⟩

theorem cycle (h : balance p a b c u v w) : balance p b c a v w u :=
  ⟨h.2, (h.1.trans h.2).symm⟩

theorem normal (hi : onC a p) (u : Pt K) :
    (p.1-a.1) * vel p a u = u.1 + slope p a * u.2 := by
  unfold vel slope
  unfold onC at hi
  linear_combination u.1 * hi

theorem transverse (cell : Cell p a b c) : slope p a ≠ slope p b := by
  intro e
  apply cell.ab
  have ha := cell.ia
  have hb := cell.ib
  unfold onC at ha hb
  unfold slope at e
  unfold deltaN
  linear_combination -(p.2-a.2)*(p.2-b.2)*e - (p.2-a.2)*(p.1-b.1)*hb +
    (p.1-a.1)*(p.2-b.2)*ha

theorem lock {x y : K} (cell : Cell p a b c) (ha : x + slope p a * y = 0)
    (hb : x + slope p b * y = 0) : x = 0 ∧ y = 0 := by
  have e : (slope p a - slope p b) * y = 0 := by linear_combination ha - hb
  have hy := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (transverse cell))
  exact ⟨by simpa [hy] using ha, hy⟩

variable [CharZero K]

theorem unitDer {x : K} (hx : ¬ Alg k x) : ∃ D : Dr K, kill k D ∧ D x = 1 := by
  obtain ⟨D,hD,hn⟩ := Sumset.witness hx
  refine ⟨(D x)⁻¹ • D, fun z hz ↦ ?_, ?_⟩
  · rw [Derivation.smul_apply, hD z hz, smul_zero]
  · rw [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hn]

theorem incident (hi : onC a p) (D : Dr K) :
    D p.1 + slope p a * D p.2 = D a.1 + slope p a * D a.2 := by
  unfold onC at hi
  have h := congrArg D hi
  rw [D.leibniz, map_sub, map_sub, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold slope
  linear_combination (p.1 - a.1) * h - (D p.1 - D a.1) * hi

theorem fixed_snd (hi : onC a p) {D : Dr K} (dp : D p.1 = 0)
    (da : D a.1 = 0) (da' : D a.2 = 0) : D p.2 = 0 := by
  rw [Orbit.inc_eq hi, map_add, D.leibniz_inv, map_sub, dp, da, da', sub_zero, smul_zero, add_zero]

theorem moves_slope (hi : onC a p) {D : Dr K} (da : D a.1 = 0) (dp : D p.1 ≠ 0) :
    D (slope p a) ≠ 0 := by
  rw [slope, sq, D.leibniz, map_sub, da, sub_zero, smul_eq_mul, ← two_mul]
  exact mul_ne_zero two_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one hi) dp)

/-- A differential relation whose coefficient can be moved while its coordinates
are fixed has to be trivial. Differentiate it and subtract the commutator relation. -/
theorem flat {x y s : K} (h : ∀ D : Dr K, kill k D → D x + s * D y = 0)
    {F : Dr K} (hf : kill k F) (fx : F x = 0) (fy : F y = 0) (fs : F s ≠ 0)
    (D : Dr K) (hd : kill k D) : D x = 0 ∧ D y = 0 := by
  have ht : kill k ⁅F,D⁆ := by
    intro z hz
    rw [Derivation.commutator_apply, hd z hz, hf z hz, map_zero, map_zero, sub_zero]
  have he := h ⁅F,D⁆ ht
  simp only [Derivation.commutator_apply, fx, fy, map_zero, sub_zero] at he
  have e := congrArg F (h D hd)
  rw [map_add, F.leibniz, smul_eq_mul, smul_eq_mul, map_zero] at e
  have dy : D y = 0 := (mul_eq_zero.mp (show F s * D y = 0 by linear_combination e - he)).resolve_left fs
  exact ⟨by simpa [dy] using h D hd, dy⟩

/-- The vertex coordinate is free even over the entire field of one center.
Otherwise every variation of the other center is tangent to its incidence, though
the tangent direction can be varied independently. -/
theorem free (cell : Cell p a b c) (pr : generic k p) (W : Web k A B C p a b c) :
    ¬ Alg A p.1 := by
  intro hp
  have h0 : kill k (0 : Dr K) := fun _ _ ↦ rfl
  have tang (D : Dr K) (hd : kill k D) : D b.1 + slope p b * D b.2 = 0 := by
    obtain ⟨E,he,hb⟩ := W.ab.2.2 0 D h0 hd
    have ha : kill A E := fun z hz ↦ he z hz
    have ep := (alg_iff_der _ _).mp hp E ha
    have eq := fixed_snd cell.ia ep (ha _ W.ma.1) (ha _ W.ma.2)
    simpa only [ep, eq, hb _ W.mb.1, hb _ W.mb.2, mul_zero, add_zero] using
      (incident cell.ib E).symm
  obtain ⟨D, hd, dp⟩ := Sumset.witness pr.1
  obtain ⟨F, fa, fb⟩ := W.ab.2.2 D 0 hd h0
  have hf : kill k F := fun z hz ↦ fb z (W.ab.2.1 hz)
  have he : kill A (F-D) := fun z hz ↦ sub_eq_zero.mpr (fa z hz)
  have fp : F p.1 = D p.1 := sub_eq_zero.mp ((alg_iff_der _ _).mp hp _ he)
  have hs := moves_slope cell.ib (D := F) (fb _ W.mb.1) (fp.symm ▸ dp)
  apply W.gb.1
  exact (alg_iff_der _ _).mpr fun E hE ↦ (flat tang hf (fb _ W.mb.1) (fb _ W.mb.2) hs E hE).1

theorem vertex_plane (cell : Cell p a b c) (pr : generic k p)
    (W : Web k A B C p a b c) (ha : ¬ Alg A p.1) (hb : ¬ Alg B p.1) : plane k p := by
  refine ⟨pr.1, fun dep ↦ ?_⟩
  obtain ⟨D,hd,dp⟩ := unitDer ha
  obtain ⟨E,he,ep⟩ := unitDer hb
  have hk : kill k (D-E) := by
    intro z hz
    rw [Derivation.sub_apply, hd z (W.ab.1 hz), he z (W.ab.2.1 hz), sub_zero]
  have eq : D p.2 = E p.2 := sub_eq_zero.mp (Orbit.diff hk dep (by
    rw [Derivation.sub_apply, dp, ep, sub_self]))
  have ta := incident cell.ia D
  have tb := incident cell.ib E
  rw [dp, hd _ W.ma.1, hd _ W.ma.2, mul_zero, add_zero] at ta
  rw [ep, ← eq, he _ W.mb.1, he _ W.mb.2, mul_zero, add_zero] at tb
  exact one_ne_zero (lock cell ta tb).1

/-- Differential form of algebraicity over the vertex field. -/
def Over (k : Subfield K) (p : Pt K) (x : K) : Prop :=
  ∀ D : Dr K, kill k D → D p.1 = 0 → D p.2 = 0 → D x = 0

/-- A variation fixing the vertex splits into two such variations, one fixing each
center field. Transversality ensures that splicing does not move the vertex. -/
theorem common {x : K} (cell : Cell p a b c) (W : Web k A B C p a b c)
    (ha : Over A p x) (hb : Over B p x) : Over k p x := by
  intro D hd dp dq
  obtain ⟨F, he, hb'⟩ := W.ab.2.2 0 D (fun _ _ ↦ rfl) hd
  have hf : kill A F := fun z hz ↦ he z hz
  have ht : kill B (D-F) := fun z hz ↦ sub_eq_zero.mpr (hb' z hz).symm
  have ta := incident cell.ia F
  have tb := incident cell.ib F
  rw [hf _ W.ma.1, hf _ W.ma.2, mul_zero, add_zero] at ta
  rw [hb' _ W.mb.1, hb' _ W.mb.2, ← incident cell.ib D, dp, dq, mul_zero, add_zero] at tb
  obtain ⟨fp,fq⟩ := lock cell ta tb
  have e := hb _ ht (sub_eq_zero.mpr (dp.trans fp.symm)) (sub_eq_zero.mpr (dq.trans fq.symm))
  rwa [Derivation.sub_apply, ha F hf fp fq, sub_zero] at e

end Erdos104.Cu.Web
