import Submission.HN.Core
import Submission.HN.PlanarHex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Nonseparation in the plane

A thin closed rectangular corridor around a segment in an open set is parametrized
by the coordinate square. A totally disconnected obstacle cannot cross its long
sides; continuous Hex supplies a path between its short sides. Local corridors
then yield path connectedness in an arbitrary connected open region.
-/

open Set Metric Topology Function

namespace HN.Planar

/-- If `[x,y]` lies in an open region and its endpoints avoid a relatively closed totally
disconnected obstacle, the endpoints can be joined in the region avoiding the obstacle. -/
theorem joinedIn_diff_of_segment_subset {O Z : Set ℂ} (hO : IsOpen O)
    (hW : IsOpen (O \ Z)) (hZ : IsTotallyDisconnected (O ∩ Z)) {x y : ℂ}
    (hseg : segment ℝ x y ⊆ O) (hxZ : x ∉ Z) (hyZ : y ∉ Z) : JoinedIn (O \ Z) x y := by
  have hx : x ∈ O \ Z := ⟨hseg (left_mem_segment ℝ x y), hxZ⟩
  have hy : y ∈ O \ Z := ⟨hseg (right_mem_segment ℝ x y), hyZ⟩
  by_cases hxy : x = y
  · exact hxy ▸ JoinedIn.refl hx
  let φ (p : ℝ × ℝ) := x + (y - x) * Complex.equivRealProd.symm (p.2, p.1)
  have hφ : Continuous φ := continuous_const.add <| continuous_const.mul <|
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hiφ : Injective φ := by
    intro a b h
    have he := Complex.equivRealProd.symm.injective
      (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hxy)) (add_left_cancel h))
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hφ_center (t : ℝ) : φ (0, t) = x + t • (y - x) := by
    simp [φ, Complex.equivRealProd_symm_apply, Complex.real_smul, mul_comm]
  have hφ₀ : φ (0, 0) = x := by rw [hφ_center]; simp
  have hφ₁ : φ (0, 1) = y := by rw [hφ_center, one_smul]; abel
  have hcorr : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ φ ⁻¹' O := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hs' : s = 0 := hs
    subst s
    apply hseg
    rw [segment_eq_image' ℝ x y, hφ_center]
    exact mem_image_of_mem _ ht
  obtain ⟨L, R, hL, _, h0L, hIR, hLR⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (hO.preimage hφ) hcorr
  let V : Set ℝ := L ∩ ((fun s => φ (s, 0)) ⁻¹' (O \ Z)) ∩ ((fun s => φ (s, 1)) ⁻¹' (O \ Z))
  have hV : IsOpen V := (hL.inter (hW.preimage (hφ.comp (continuous_id.prodMk continuous_const)))).inter
    (hW.preimage (hφ.comp (continuous_id.prodMk continuous_const)))
  have h0V : (0 : ℝ) ∈ V := ⟨⟨h0L (mem_singleton _), by simpa [hφ₀] using hx⟩,
    by simpa [hφ₁] using hy⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let ψ (p : Square) := φ (r * (p.val.1 - 1 / 2), p.val.2)
  have htrans (p : Square) : r * (p.val.1 - 1 / 2) ∈ V := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> nlinarith [mul_nonneg hr.le p.2.1.1, mul_nonneg hr.le (sub_nonneg.mpr p.2.1.2)]
  have hψ : Continuous ψ := hφ.comp (by fun_prop)
  have hiψ : Injective ψ := by
    intro a b h
    have he := hiφ h
    apply Subtype.ext
    have h1 : r * (a.val.1 - 1 / 2) = r * (b.val.1 - 1 / 2) := congrArg Prod.fst he
    have h2 := congrArg (@Prod.snd ℝ ℝ) he
    exact Prod.ext (sub_left_inj.mp (mul_left_cancel₀ hr.ne' h1)) h2
  have hψO (p : Square) : ψ p ∈ O := hLR ⟨(htrans p).1.1, hIR p.2.2⟩
  have hψb (p : Square) (hp : p ∈ bottomSide) : ψ p ∈ O \ Z := by
    change p.val.2 = 0 at hp
    change φ (r * (p.val.1 - 1 / 2), p.val.2) ∈ O \ Z
    rw [hp]
    exact (htrans p).1.2
  have hψt (p : Square) (hp : p ∈ topSide) : ψ p ∈ O \ Z := by
    change p.val.2 = 1 at hp
    change φ (r * (p.val.1 - 1 / 2), p.val.2) ∈ O \ Z
    rw [hp]
    exact (htrans p).2
  let K := ψ ⁻¹' Z
  have hK : IsClosed K := by
    rw [show K = (ψ ⁻¹' (O \ Z))ᶜ by ext p; simp [K, hψO p]]
    exact (hW.preimage hψ).isClosed_compl
  rcases continuous_hex hK with ⟨C, hC, _, hc, ⟨u, hu, h₀⟩, ⟨v, hv, h₁⟩⟩ | ⟨u, hu, v, hv, huv⟩
  · have hs := hZ (ψ '' C) (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hψO p, hC hp⟩)
      (hc.isPreconnected.image _ hψ.continuousOn)
    have heq := hiψ (hs (mem_image_of_mem _ hu) (mem_image_of_mem _ hv))
    exact (disjoint_left.mp disjoint_left_right h₀ (heq ▸ h₁)).elim
  · let u₀ : Square := ⟨(1 / 2, 0), by norm_num [unitBox]⟩
    let v₀ : Square := ⟨(1 / 2, 1), by norm_num [unitBox]⟩
    have hc₀ : IsPathConnected bottomSide := isPathConnected_horizontalSide (by norm_num)
    have hc₁ : IsPathConnected topSide := isPathConnected_horizontalSide (by norm_num)
    have j₀ := (hc₀.joinedIn u₀ rfl u hu).mono (fun p hp => (hψb p hp).2 : bottomSide ⊆ Kᶜ)
    have j₁ := (hc₁.joinedIn v hv v₀ rfl).mono (fun p hp => (hψt p hp).2 : topSide ⊆ Kᶜ)
    have j := (((j₀.trans huv).trans j₁).map hψ).mono
      (show ψ '' Kᶜ ⊆ O \ Z by rintro _ ⟨p, hp, rfl⟩; exact ⟨hψO p, hp⟩)
    have hu₀ : ψ u₀ = x := by
      change φ (r * (1 / 2 - 1 / 2), 0) = x
      simpa using hφ₀
    have hv₀ : ψ v₀ = y := by
      change φ (r * (1 / 2 - 1 / 2), 1) = y
      simpa using hφ₁
    rwa [hu₀, hv₀] at j

private theorem ball_not_subset_of_totallyDisconnected {Z : Set ℂ} (hZ : IsTotallyDisconnected Z)
    (c : ℂ) {r : ℝ} (hr : 0 < r) : ¬ ball c r ⊆ Z := by
  intro hs
  have h := hZ (ball c r) hs
    ((convex_ball c r).isPathConnected (nonempty_ball.mpr hr)).isConnected.isPreconnected
  let y := c + ((r / 2 : ℝ) : ℂ)
  have hy : y ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, show y - c = ((r / 2 : ℝ) : ℂ) by dsimp [y]; abel,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  have heq : (0 : ℂ) = ((r / 2 : ℝ) : ℂ) := add_left_cancel (by
    simpa only [add_zero, y] using h (mem_ball_self hr) hy)
  have : (0 : ℝ) = r / 2 := by simpa using congrArg Complex.re heq
  linarith

/-- A relatively closed totally disconnected set does not separate any connected open
region of the complex plane. The complement is path connected. -/
theorem isPathConnected_diff_of_totallyDisconnected {O Z : Set ℂ}
    (hO : IsOpen O) (hconn : IsConnected O) (hW : IsOpen (O \ Z))
    (hZ : IsTotallyDisconnected (O ∩ Z)) : IsPathConnected (O \ Z) := by
  let W := O \ Z
  have hD : O ⊆ closure W := by
    intro z hz
    refine _root_.mem_closure_iff.mpr fun U hU hzU => ?_
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp (hU.inter hO) z ⟨hzU, hz⟩
    by_contra he
    apply ball_not_subset_of_totallyDisconnected hZ z hr
    intro w hw
    refine ⟨(hs hw).2, ?_⟩
    by_contra hwZ
    exact he ⟨w, (hs hw).1, (hs hw).2, hwZ⟩
  obtain ⟨z, hz⟩ := hconn.nonempty
  obtain ⟨x, _, hx⟩ := _root_.mem_closure_iff.mp (hD hz) univ isOpen_univ (mem_univ z)
  let C := pathComponentIn W x
  have hxC : x ∈ C := mem_pathComponentIn_self hx
  have hlocal (p : ℂ) {r : ℝ} (hr : 0 < r) (hrO : ball p r ⊆ O) (hpc : p ∈ closure C) :
      ball p r ∩ W ⊆ C := by
    obtain ⟨q, hq₀, hqC⟩ := _root_.mem_closure_iff.mp hpc (ball p r) isOpen_ball (mem_ball_self hr)
    intro y hy
    have hB : IsOpen (ball p r \ Z) := by
      rw [show ball p r \ Z = ball p r ∩ W by ext a; exact ⟨fun h => ⟨h.1, hrO h.1, h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩]
      exact isOpen_ball.inter hW
    have hj := joinedIn_diff_of_segment_subset isOpen_ball hB
      (fun s hs hc => hZ s (hs.trans (inter_subset_inter_left _ hrO)) hc)
      ((convex_ball p r).segment_subset hq₀ hy.1) (pathComponentIn_subset hqC).2 hy.2.2
    exact JoinedIn.trans hqC (hj.mono (fun _ h => ⟨hrO h.1, h.2⟩))
  have hclOpen : IsOpen (O ∩ closure C) := by
    apply Metric.isOpen_iff.mpr
    rintro p ⟨hp, hpc⟩
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO p hp
    refine ⟨r, hr, fun q hq => ⟨hrO hq, ?_⟩⟩
    apply _root_.mem_closure_iff.mpr
    intro U hU hqU
    obtain ⟨y, hy, hyW⟩ := _root_.mem_closure_iff.mp (hD (hrO hq)) (ball p r ∩ U)
      (isOpen_ball.inter hU) ⟨hq, hqU⟩
    exact ⟨y, hy.2, hlocal p hr hrO hpc ⟨hy.1, hyW⟩⟩
  have : ConnectedSpace O := isConnected_iff_connectedSpace.mp hconn
  have hcl : IsClopen ((Subtype.val : O → ℂ) ⁻¹' closure C) := by
    refine ⟨isClosed_closure.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val : O → ℂ) ⁻¹' closure C = Subtype.val ⁻¹' (O ∩ closure C) := by
      ext p
      exact ⟨fun h => ⟨p.2, h⟩, fun h => h.2⟩
    rw [heq]
    exact hclOpen.preimage continuous_subtype_val
  have hcu := hcl.eq_univ ⟨⟨x, hx.1⟩, subset_closure hxC⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  have hyc : y ∈ closure C := show (⟨y, hy.1⟩ : O) ∈ Subtype.val ⁻¹' closure C by rw [hcu]; trivial
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO y hy.1
  exact hlocal y hr hrO hyc ⟨mem_ball_self hr, hy⟩

/-- Ball version, allowing an obstacle that is only relatively closed in the ball. -/
theorem isPathConnected_ball_diff_of_totallyDisconnected {c : ℂ} {r : ℝ} (hr : 0 < r)
    {Z : Set ℂ} (hW : IsOpen (ball c r \ Z)) (hZ : IsTotallyDisconnected (ball c r ∩ Z)) :
    IsPathConnected (ball c r \ Z) :=
  isPathConnected_diff_of_totallyDisconnected isOpen_ball (isConnected_ball hr) hW hZ

/-- In particular, a closed totally disconnected subset of the plane cannot separate a ball. -/
theorem isPathConnected_ball_diff_of_isClosed {c : ℂ} {r : ℝ} (hr : 0 < r)
    {Z : Set ℂ} (hZ : IsClosed Z) (ht : IsTotallyDisconnected Z) :
    IsPathConnected (ball c r \ Z) :=
  isPathConnected_ball_diff_of_totallyDisconnected hr (isOpen_ball.sdiff hZ)
    (fun s hs hc => ht s (hs.trans inter_subset_right) hc)

/-- The relative nonseparation theorem can equivalently be used with a no-continuum
hypothesis on the obstacle. -/
theorem isPathConnected_diff_of_no_compact_connected {O Z : Set ℂ}
    (hO : IsOpen O) (hconn : IsConnected O) (hW : IsOpen (O \ Z))
    (hZ : ∀ K ⊆ O ∩ Z, IsCompact K → IsConnected K → K.Subsingleton) :
    IsPathConnected (O \ Z) := by
  apply isPathConnected_diff_of_totallyDisconnected hO hconn hW
  let P := (Subtype.val : O → ℂ) ⁻¹' Z
  have : LocallyCompactSpace O := hO.locallyCompactSpace
  have hP : IsClosed P := by
    rw [show P = ((Subtype.val : O → ℂ) ⁻¹' (O \ Z))ᶜ by
      ext x; simp [P]]
    exact (hW.preimage continuous_subtype_val).isClosed_compl
  have htd : IsTotallyDisconnected P := isTotallyDisconnected_of_no_compact_connected hP
    (fun K hk hcomp hc a ha b hb => Subtype.ext (hZ (Subtype.val '' K)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z.2, hk hz⟩) (hcomp.image continuous_subtype_val)
      (hc.image _ continuous_subtype_val.continuousOn) (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)))
  have him := IsEmbedding.subtypeVal.isTotallyDisconnected_image.mpr htd
  rwa [Subtype.image_preimage_coe] at him

end HN.Planar
