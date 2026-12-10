import Submission.UnisolventWall
import Submission.MatchingCount
import Submission.ShiftGraphChart
namespace Erdos104.MatchingWall
open Function Set Filter Topology
section Projections
variable {I A B U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
def endpoints (a : I → A) (b : I → B) (h : (A → U) × (B → V)) (i : I) : U × V :=
  (h.1 (a i), h.2 (b i))
theorem continuous_endpoints (a : I → A) (b : I → B) :
    Continuous (endpoints (U := U) (V := V) a b) :=
  continuous_pi fun i ↦ ((continuous_apply (a i)).comp continuous_fst).prodMk
    ((continuous_apply (b i)).comp continuous_snd)
theorem isOpenMap_endpoints {a : I → A} {b : I → B} (ha : Injective a) (hb : Injective b) :
    IsOpenMap (endpoints (U := U) (V := V) a b) := by
  classical
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨h, hh, rfl⟩
  let lift (z : I → U × V) : (A → U) × (B → V) :=
    (extend a (fun i ↦ (z i).1) h.1, extend b (fun i ↦ (z i).2) h.2)
  have hc : Continuous lift := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      by_cases hj : ∃ i, a i = j
      · obtain ⟨i, rfl⟩ := hj
        simp only [ha.extend_apply]
        exact (continuous_apply i).fst
      · simpa only [extend_apply' _ _ _ hj] using (continuous_const :
          Continuous (fun _ : I → U × V ↦ h.1 j))
    · apply continuous_pi
      intro j
      by_cases hj : ∃ i, b i = j
      · obtain ⟨i, rfl⟩ := hj
        simp only [hb.extend_apply]
        exact (continuous_apply i).snd
      · simpa only [extend_apply' _ _ _ hj] using (continuous_const :
          Continuous (fun _ : I → U × V ↦ h.2 j))
  have hbase : lift (endpoints a b h) = h := by
    apply Prod.ext <;> apply funext <;> intro j
    · by_cases hj : ∃ i, a i = j
      · obtain ⟨i, rfl⟩ := hj
        simp only [lift, ha.extend_apply, endpoints]
      · simp [lift, extend_apply' _ _ _ hj]
    · by_cases hj : ∃ i, b i = j
      · obtain ⟨i, rfl⟩ := hj
        simp only [lift, hb.extend_apply, endpoints]
      · simp [lift, extend_apply' _ _ _ hj]
  refine mem_of_superset ((hS.preimage hc).mem_nhds (by simpa only [mem_preimage, hbase] using hh)) ?_
  intro z hz
  exact ⟨lift z, hz, funext fun i ↦ by simp only [endpoints, lift, ha.extend_apply, hb.extend_apply]⟩
end Projections
section Charts
variable {I E A B U V X : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace X]
def pointsAt (a : E → A) (b : E → B) (C : E → OpenPartialHomeomorph (U × V) X)
    (h : (A → U) × (B → V)) (e : E) : X := C e (endpoints a b h e)
theorem matching_readout [Finite I] {a : E → A} {b : E → B}
    (C : E → OpenPartialHomeomorph (U × V) X) (f : I → E)
    (ha : Injective (a ∘ f)) (hb : Injective (b ∘ f))
    {S : Set ((A → U) × (B → V))} (hS : IsOpen S)
    (hs : ∀ z ∈ S, ∀ i, endpoints a b z (f i) ∈ (C (f i)).source) :
    Continuous (fun z : S ↦ pointsAt a b C z.val ∘ f) ∧
      IsOpenMap (fun z : S ↦ pointsAt a b C z.val ∘ f) := by
  let p := endpoints (U := U) (V := V) (a ∘ f) (b ∘ f)
  let L := OpenPartialHomeomorph.pi (fun i ↦ C (f i))
  have hmap : MapsTo p S L.source := fun z hz i _ ↦ hs z hz i
  refine ⟨?_, ?_⟩
  · exact L.continuousOn.comp_continuous ((continuous_endpoints _ _).comp continuous_subtype_val)
      (fun z ↦ hmap z.prop)
  · intro T hT
    have hopen := hS.isOpenEmbedding_subtypeVal.isOpenMap T hT
    have hp := isOpenMap_endpoints ha hb _ hopen
    have hsub : p '' (Subtype.val '' T) ⊆ L.source := by
      rintro _ ⟨_, ⟨z, _, rfl⟩, rfl⟩
      exact hmap z.prop
    change IsOpen ((fun z : S ↦ L (p z.val)) '' T)
    simpa only [image_image] using L.isOpen_image_of_subset_source hp hsub
theorem exists_shift_of_dense_matching_test [Finite I] [Finite E]
    (a : E → A) (b : E → B) (C : E → OpenPartialHomeomorph (U × V) X)
    {S : Set ((A → U) × (B → V))} (hS : IsOpen S) (hSn : S.Nonempty)
    (hs : ∀ z ∈ S, ∀ e, endpoints a b z e ∈ (C e).source)
    {T : Set (I → X)} (hT : IsOpen T) (hd : Dense T) :
    ∃ z ∈ S, ∀ f : I ↪ E, Injective (a ∘ f) → Injective (b ∘ f) → pointsAt a b C z ∘ f ∈ T := by
  classical
  let F := {f : I ↪ E // Injective (a ∘ f) ∧ Injective (b ∘ f)}
  let L (f : F) (z : S) := pointsAt a b C z.val ∘ f.val
  have hbnd (f : F) : Continuous (L f) ∧ IsOpenMap (L f) :=
    matching_readout C f.val f.prop.1 f.prop.2 hS fun z hz i ↦ hs z hz (f.val i)
  let H (f : F) := L f ⁻¹' T
  have hopen (f : F) : IsOpen (H f) := hT.preimage (hbnd f).1
  have hdense (f : F) : Dense (H f) := hd.preimage (hbnd f).2
  have hfin : (range H).Finite := finite_range H
  have hall : Dense (⋂₀ range H) := hfin.dense_sInter
    (by rintro s ⟨f, rfl⟩; exact hopen f) (by rintro s ⟨f, rfl⟩; exact hdense f)
  have : Nonempty S := hSn.to_subtype
  obtain ⟨z, hz⟩ := hall.nonempty
  exact ⟨z, z.prop, fun f hf hg ↦ hz _ (mem_range_self (⟨f, hf, hg⟩ : F))⟩
end Charts
section Graphs
abbrev Plane := ℝ × ℝ
theorem exists_shifted_graph_pairs {E A B : Type*} [Fintype E] [DecidableEq A] [DecidableEq B]
    (a : E → A) (b : E → B) (Gu : A → Plane → Plane) (Gv : B → Plane → Plane)
    (x : E → Plane) {D N : ℕ}
    (ha : ∀ i, (Finset.univ.filter fun e ↦ a e = i).card ≤ N)
    (hb : ∀ i, (Finset.univ.filter fun e ↦ b e = i).card ≤ N)
    (hu : ∀ e, ContDiffAt ℝ 1 (Gu (a e)) (x e))
    (hv : ∀ e, ContDiffAt ℝ 1 (Gv (b e)) (x e))
    (hr : ∀ e, Gu (a e) (x e) = Gv (b e) (x e))
    (ht : ∀ e, Bijective (fderiv ℝ (Gu (a e) - Gv (b e)) (x e)))
    {W : Set ((A → Plane) × (B → Plane))} (hW : W ∈ 𝓝 0)
    (O : E → Set (Plane × Plane)) (hO : ∀ e, O e ∈ 𝓝 (x e, Gu (a e) (x e))) :
    ∃ h ∈ W, ∃ q : E → Plane × Plane,
      (∀ e, q e ∈ O e ∧ (q e).2 = Gu (a e) (q e).1 + h.1 (a e) ∧
        (q e).2 = Gv (b e) (q e).1 + h.2 (b e)) ∧
      ∀ p : MvPolynomial (Fin 4) ℝ, p ≠ 0 → p.totalDegree ≤ D →
        (Finset.univ.filter fun e ↦ MvPolynomial.eval (planePairHomeomorphFin4 (q e)) p = 0).card
          ≤ 2 * N * ((D + 1)^4 - 1) := by
  classical
  choose C hC using fun e ↦ exists_shiftChart (hu e) (hv e) (hr e) (ht e)
  let R := (A → Plane) × (B → Plane)
  let J (e : E) (z : R) := endpoints a b z e
  have hcont (e : E) : Continuous (J e) := (continuous_apply e).comp (continuous_endpoints a b)
  have hlocal (e : E) : {z | J e z ∈ (C e).source ∧ C e (J e z) ∈ O e} ∈ 𝓝 (0 : R) := by
    have h0 : J e 0 ∈ (C e).source := (hC e).1
    have hO' : O e ∈ 𝓝 (C e (J e 0)) := by
      rw [show C e (J e 0) = (x e, Gu (a e) (x e)) from (hC e).2.1]; exact hO e
    exact Filter.inter_mem ((hcont e).continuousAt.preimage_mem_nhds ((C e).open_source.mem_nhds h0))
      (((C e).continuousAt h0).comp (hcont e).continuousAt |>.preimage_mem_nhds hO')
  have hall : {z | ∀ e, J e z ∈ (C e).source ∧ C e (J e z) ∈ O e} ∈ 𝓝 (0 : R) :=
    Filter.eventually_all.2 hlocal
  obtain ⟨S, hsub, hS, hz⟩ := mem_nhds_iff.mp (Filter.inter_mem hW hall)
  let m := (D + 1)^4
  let phi : (Fin m → Plane × Plane) ≃ₜ (Fin m → Fin 4 → ℝ) :=
    Homeomorph.piCongrRight fun _ ↦ planePairHomeomorphFin4
  let T := phi ⁻¹' UnisolventWall.freeLocus 4 D
  have hoT : IsOpen T := (UnisolventWall.isOpen_freeLocus 4 D).preimage phi.continuous
  have hdT : Dense T := (UnisolventWall.dense_freeLocus 4 D).preimage phi.isOpenMap
  obtain ⟨h, hh, hg⟩ := exists_shift_of_dense_matching_test a b C hS ⟨0, hz⟩
    (fun z hzin e ↦ ((hsub hzin).2 e).1) hoT hdT
  have hc (e : E) := (hC e).2.2.1 (J e h) (((hsub hh).2 e).1)
  refine ⟨h, (hsub hh).1, pointsAt a b C h, fun e ↦ ⟨((hsub hh).2 e).2, hc e⟩, ?_⟩
  intro p hp hdeg
  let s := Finset.univ.filter fun e ↦ MvPolynomial.eval (planePairHomeomorphFin4 (pointsAt a b C h e)) p = 0
  apply card_le_of_no_matching_sub_one s a b
  · exact fun i ↦ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans
      (by simpa only using ha i)
  · exact fun i ↦ (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans
      (by simpa only using hb i)
  · intro f hf hfa hfb
    have hgood (p : MvPolynomial (Fin 4) ℝ) := @hg f hfa hfb p
    exact hp (hgood p hdeg fun j ↦ (Finset.mem_filter.mp (hf j)).2)
end Graphs
end Erdos104.MatchingWall
