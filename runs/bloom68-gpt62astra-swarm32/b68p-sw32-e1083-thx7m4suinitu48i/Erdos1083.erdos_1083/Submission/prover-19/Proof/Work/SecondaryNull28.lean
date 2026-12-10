import Submission.Proof.AffineImage28Client
import Submission.Proof.FreshRed28Client
import Submission.Proof.SecantEnvelope

/-! # The secondary null-parent split on a single clean opposite patch







-/
noncomputable section
namespace Erdos1083.SecondaryNull28
open RQE RealRank SplitShore32 SplitEndpoint32 NativeTransport28 NativeShore28
open AffineImage28Client SecantEnvelope SecantSupport SecantRealData SecantBad
open Set Module Submodule MvPolynomial PolarClaims5
universe u


abbrev Clean₁ {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin n) ℝ, p.totalDegree ≤ 1 →
    (∀ x ∈ S, eval x p = 0) ∨ ∀ J : Finset (Fin n), dim S ≤ J.card →
      ¬ OpenProjection {x ∈ S | eval x p = 0} J



theorem linearlyClean_image {V : Type*} [AddCommGroup V] [Module ℝ V] {m N : ℕ}
    {ell : V →ₗ[ℝ] ℝ} {G : Submodule ℝ V} (c : RootSlice.Chart ell G m)
    (L : V ≃ₗ[ℝ] (Fin N → ℝ)) {S : Set (Fin m → ℝ)}
    (hS : Semialgebraic (RingHom.id ℝ) S) (hc : Clean₁ S) :
    LinearlyClean (nativeImage L c S) (dim S) := by
  classical
  intro a hne
  let l := (dotProductBilin ℝ ℝ a).comp L.toLinearMap
  let p := c.affinePoly l
  have he (z) : eval z p = dotProduct a (affF L c z) := c.eval_affinePoly l z
  rcases hc p (c.totalDegree_affinePoly_le l) with full | drop
  · exact False.elim (hne (fun _ ⟨z,hz,h⟩ ↦ h ▸ (he z).symm.trans (full z hz)))
  let T := {x ∈ S | eval x p = 0}
  have hT : Semialgebraic (RingHom.id ℝ) T := hS.and _ (by
    simpa only [eval₂_id, map_zero] using Semialgebraic.poly_eq (RingHom.id ℝ) p 0)
  have him : nativeImage L c S ∩ hyperplane a = affF L c '' T := by
    ext w
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,⟨hx,(he x).trans hz⟩,rfl⟩
    · rintro ⟨x,⟨hx,hz⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(he x).symm.trans hz⟩
  rw [him, AffineImage28.dim_affineMap_image_eq hT _ (affF_injective L c)]
  apply Finset.sup_le
  intro J hJ
  have hn : ¬ dim S ≤ J.card := fun h ↦ drop J h (mem_active.mp hJ)
  omega



theorem exists_detects {V : Type*} [AddCommGroup V] [Module ℝ V] {m N fmt : ℕ}
    {ell : V →ₗ[ℝ] ℝ} {G : Submodule ℝ V} (c : RootSlice.Chart ell G m)
    (L : V ≃ₗ[ℝ] (Fin N → ℝ)) {S : Set (Fin m → ℝ)} (hS : HasFormat (RingHom.id ℝ) S fmt)
    (hc : Clean₁ S) (hp : 0 < dim S) :
    ∃ k : Subfield ℝ, Countable k ∧ Detects k (nativeImage L c S) (dim S) := by
  obtain ⟨_, funfmt⟩ := native_format_dim m N fmt
  obtain ⟨fmt',hr⟩ := funfmt L c S hS
  obtain ⟨k,hk,hs⟩ := fmt'.exists_countable_model ℚ
  exact ⟨k.toSubfield,hk, Detects.of_presented hp hs.choose_spec.semialgebraic
    (linearlyClean_image c L hS.choose_spec.semialgebraic hc) hr.le⟩

theorem dim_hit_native {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {d t N fmt : ℕ} {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)}
    (s : Shore B X Y t) (hd : finrank ℝ V = 2*d+2) (L : V ≃ₗ[ℝ] (Fin N → ℝ))
    {S : Set (Pt (width d t))} (hs : HasFormat (RingHom.id ℝ) S fmt) (U : Space V) :
    dim (nativeImage L (chart s hd) S ∩ ((pushB L B).orthogonal (pushSpace L U) : Set _)) =
    dim (S ∩ {z | eval z (hit s hd U) = 0}) := by
  have ht : {z | eval z (hit s hd U) = 0} = (chart s hd).F ⁻¹' (B.orthogonal U : Set V) :=
    Set.ext (eval_hit s hd U)
  rw [ht]
  exact native_cut_dim L B (chart s hd) (Y:=S) hs.choose_spec.semialgebraic U




theorem exists_resection (d e fmt : ℕ) (ha : 2 ≤ d-e) : ∃ D : ℕ,
    ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V), B.Nondegenerate → B.IsSymm →
    ∀ (hd : finrank ℝ V = 2*d+2) (X Y : Finset (Space V))
      (blue : Shore B Y X 0) (S : Set (Pt (width d 0))),
    (∀ U∈X, finrank ℝ U = e+1) → HasFormat (RingHom.id ℝ) S fmt → Clean₁ S →
    dim S = (d-e)+d-1 → S ⊆ root blue hd 0 →
    let K := sourceK B (chart blue hd) S
    finrank ℝ K ≤ e+1 ∧ (∀ b ∈ Y, point blue hd b ∈ S → b ≤ B.orthogonal K) ∧
    ∃ red : Shore B X Y e, ∃ Z : Set (Pt (width d e)), Z ⊆ root red hd 0 ∧
      HasFormat (RingHom.id ℝ) Z D ∧ dim Z ≤ (d-e)+d-1 ∧
      ∀ U ∈ X, (∀ u∈U, B u u=0) → 2 ≤ finrank ℝ (U.map K.mkQ) →
        (d-e)+d-2 ≤ dim (S ∩ {z | eval z (hit blue hd U) = 0}) → point red hd U ∈ Z := by
  classical
  let N := 2*d+2
  let j := (d-e)+d-1
  obtain ⟨fmtA, hA⟩ := native_format_dim.{u} (width d 0) N fmt
  obtain ⟨fmtZ,hZ⟩ := uniform_resection_envelope (Fin N) fmtA
  obtain ⟨fmtR,hR⟩ := FreshRed28Client.exists_fresh_points.{u} N d e fmtZ
  refine ⟨max (fmtR+1) 2, ?_⟩
  intro V _ _ _ B hn hs hd X Y blue S hX hS hc hj hroot
  let b := finBasisOfFinrankEq ℝ V hd
  let L := b.equivFun
  let c := chart blue hd
  let A := nativeImage L c S
  let form := pushB L B
  let Z := bad form A j
  obtain ⟨hfmt,hdim⟩ := hA L c S hS
  have hj' : dim A = j := hdim.trans hj
  obtain ⟨k, hcount, hdet⟩ := exists_detects c L hS hc (by omega)
  let _ := hcount
  have hnj : 3 ≤ j := by dsimp only [j]; omega
  have hnN : 3 ≤ Fintype.card (Fin N) := by simp only [Fintype.card_fin, N]; omega
  have det : Detects k A j := by rw [show j = dim S from hj.symm]; exact hdet
  have hbase := hZ k A j det hfmt hnj hnN form (pushB_nondegenerate L B hn)
    (pushB_symm L B hs) (pushGrade L blue.ell)
  have hnorm := nativeImage_grade L c S
  have hproj (t : Fin N) := hbase (LinearMap.proj t) hnorm
  have hunit (t : Fin N) : HasFormat (RingHom.id ℝ) (Z ∩ {x | x t = 1}) fmtZ ∧
      dim (Z ∩ {x | x t = 1}) ≤ N-3 := by
    refine ⟨(hproj t).2.1, ?_⟩
    have h := (hproj t).2.2.1
    rw [Fintype.card_fin] at h
    exact h
  obtain ⟨k',_,_,go⟩ := hR k Z (fun i ↦ (hunit i).1)
  obtain ⟨red,_,W,hWdim,hWfmt,_,hW⟩ := go (N-3) (fun i ↦ (hunit i).2) b B hs hd X Y hX (by omega)
  have hk := (span_bounds_of_root L blue hd ha hs hn hroot hj'.ge).2.2
  refine ⟨hk, fun z hz hp ↦ (bare_line_endpoint blue hd hs hroot ⟨z,hz⟩ hp).1,
    red, W ∩ root red hd 0, Set.inter_subset_right, ?_, ?_, ?_⟩
  · change HasFormat _ {x ∈ W | eval x (guard red hd 0) = 0} _
    simpa only [Matrix.one_mulVec] using LinearGate6.hasFormat_pullbackWall hWfmt
      (1 : Matrix (Fin (width d e)) (Fin (width d e)) ℝ) (guard red hd 0) (guard_degree red hd 0)
  · have h := Finset.sup_mono (f:=Finset.card) (active_mono (Set.inter_subset_left (s:=W) (t:=root red hd 0)))
    change dim (W ∩ root red hd 0) ≤ dim W at h
    dsimp only [N] at hWdim
    omega
  · intro U hU hu hr ht
    have hwhole := (hbase 0 hnorm).2.2.2.2 (pushSpace L U) ((pushSpace_null_iff L B U).mpr hu)
      (by rw [dim_hit_native blue hd L hS U]; dsimp only [j]; omega)
      (by change 2 ≤ finrank ℝ ((pushSpace L U).map (nativeK L B c S).mkQ); rw [← finrank_quotientImage]; exact hr)
    have hmem := hW ({U} : Set (Space V)) (Set.singleton_subset_iff.mpr hU)
      (fun v hv ↦ (Set.mem_singleton_iff.mp hv) ▸ hwhole)
    refine ⟨hmem ⟨U,Set.mem_singleton _,rfl⟩, (mem_root red hd _).mpr fun _ ↦ ?_⟩
    simpa only [F_point red hd ⟨U,hU⟩] using hu (red.x ⟨U,hU⟩) (red.x_mem ⟨U,hU⟩).1

end Erdos1083.SecondaryNull28
