import Submission.Cross
import Submission.Projection
/-! # Varying a fixed center of projection -/
noncomputable section
namespace Erdos1083
open Module
variable {I K L : Type} [Field K] [CharZero K] [Uncountable K] [Fintype I] [Field L]
    [Algebra K L] [IsAlgClosed L] [IsAlgClosure K L]
    {G : Subfield K} {B : LinearMap.BilinForm K (I → K)} {M A : Plane I K} {w : I → K}

/-- Move a linearly independent family to one independent over the field of
parameters on the left. -/
private lemma tilt_fresh (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [IsAlgClosure K L]
    (hc : Countable G) (hg : acl G = G) (x : Finset K) {z : I → K}
    (hi : LinearIndependent G z) :
    ∃ τ : K →+* L, (∀ a ∈ G, τ a = algebraMap K L a) ∧
      LinearIndependent ((adj G x).map (algebraMap K L)) (τ ∘ z) := by
  classical
  let φ := algebraMap K L
  have : Uncountable L := φ.injective.uncountable
  have cg : Countable (G.map φ) := (FreeLinear.scalar_surj φ G).countable
  obtain ⟨ρ, hρ, hr⟩ := fresh_copy cg ((vals z).image φ) (x.image φ)
  let τ := ρ.comp φ
  have hτ (a : K) (ha : a ∈ G) : τ a = φ a := hρ _ ((Subfield.map_mem_map φ).mpr ha)
  have hfr : Free (G.map φ) (x.image φ) (((vals z).image φ).image ρ) :=
    free_iff.mpr (hr.trans (Fixes.rk hρ _).symm)
  rw [Finset.image_image] at hfr
  have hmv : FreeLinear.Movable (G.map φ) (adj (G.map φ) (x.image φ)) := by
    rw [← adj_map]
    exact FreeLinear.movable_map hg
  have he : G.map τ = G.map φ := by
    ext a
    rw [Subfield.mem_map, Subfield.mem_map]
    exact exists_congr fun b ↦ and_congr_right fun hb ↦ by rw [hτ b hb]
  have hind : LinearIndependent (G.map φ) (τ ∘ z) := by
    rw [← he]
    exact hi.map_of_surjective_injective _ τ.toAddMonoidHom (FreeLinear.scalar_surj τ G)
      (fun _ hz ↦ τ.injective (hz.trans τ.map_zero.symm)) (fun a b ↦ τ.map_mul a b)
  refine ⟨τ, hτ, ?_⟩
  rw [adj_map]
  exact FreeLinear.linear cg hmv hfr.symm
    (fun j ↦ mem_adj (Finset.mem_image_of_mem τ ((mem_vals z _).mpr ⟨j, rfl⟩))) hind

section
omit [CharZero K] [Uncountable K] [Algebra K L] [IsAlgClosed L] [IsAlgClosure K L]

/-- Separate the coordinates of `w` in a basis over `G`. -/
private lemma tilt_split (G : Subfield K) (w : I → K) :
    ∃ (J : Type) (_ : Fintype J) (z : J → K) (u : J → I → K),
      LinearIndependent G z ∧ (∀ j, Over G (u j)) ∧ ∑ j, z j • u j = w := by
  obtain ⟨J, a, ha, hspan, hi⟩ := exists_linearIndependent' G w
  let := Fintype.ofInjective a ha
  let z := w ∘ a
  have hcoord (i : I) : ∃ c : J → G, ∑ j, c j • z j = w i := by
    apply (Submodule.mem_span_range_iff_exists_fun G).mp
    rw [show z = w ∘ a from rfl, hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose c hc using hcoord
  refine ⟨J, inferInstance, z, fun j i ↦ c i j, hi, fun j i ↦ (c i j).2, ?_⟩
  funext i
  simpa only [Finset.sum_apply, Pi.smul_apply, Subfield.smul_def, smul_eq_mul, mul_comm]
    using hc i

variable {F : Subfield K} {φ τ : K →+* L} {N : Plane I K}
    {J : Type} [Fintype J] {z : J → K} {u : J → I → K} {z' : J → L} {w' : I → L}

omit [Fintype I] in
private lemma tilt_expand (hτ : ∀ a ∈ G, τ a = φ a)
    (hu : ∀ j, Over G (u j)) (hw : ∑ j, z j • u j = w) :
    ∑ j, τ (z j) • (φ ∘ u j) = τ ∘ w := by
  funext i
  have h := congrArg τ (congrFun hw i)
  have he (j : J) : τ (u j i) = φ (u j i) := hτ _ (hu j i)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    map_sum, map_mul, he] using h

private lemma tilt_coeff (hi : LinearIndependent (F.map φ) z') (b : J → K)
    (hb : ∀ j, b j ∈ F) (h : ∑ j, z' j * φ (b j) = 0) : ∀ j, b j = 0 := by
  let c (j : J) : F.map φ := ⟨φ (b j), (Subfield.map_mem_map φ).mpr (hb j)⟩
  have hc : ∀ j, c j = 0 := by
    apply Fintype.linearIndependent_iff.mp hi c
    simpa only [c, Subfield.smul_def, smul_eq_mul, mul_comm] using h
  intro j
  exact φ.injective ((congrArg Subtype.val (hc j)).trans φ.map_zero.symm)

/-- If the fresh vector annihilates all projections of `G`-vectors, the
coefficient vectors annihilate `A`, and hence also its `G`-hull. -/
private lemma tilt_direction (h : IsCompl A N) (hp : LOver F (A.projection N h))
    (hle : G ≤ F) (hb : BOver G B) (hn : w ∉ ann B.flip (hull G A))
    (hu : ∀ j, Over G (u j)) (hw : ∑ j, z j • u j = w)
    (hw' : ∑ j, z' j • (φ ∘ u j) = w') (hi : LinearIndependent (F.map φ) z') :
    ∃ v, Over G v ∧ sendB φ B (φ ∘ A.projection N h v) w' ≠ 0 := by
  classical
  by_contra! hall
  have hcoeff (v : I → K) (hv : Over G v) : ∀ j, B (A.projection N h v) (u j) = 0 := by
    apply tilt_coeff hi _ (fun j ↦ hb.mono hle _ _ (hp v (fun i ↦ hle (hv i)))
      (fun i ↦ hle (hu j i)))
    have hzero := hall v hv
    rw [← hw'] at hzero
    simpa only [map_sum, map_smul, smul_eq_mul, sendB_apply] using hzero
  apply hn
  rw [← hw]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  have hD : DOver G (B.flip (u j)) := fun y hy ↦ hb y _ hy (hu j)
  have hker : A ≤ LinearMap.ker (B.flip (u j)) := by
    intro a ha
    rw [LinearMap.mem_ker, ← Submodule.projection_apply_of_mem_left h ha,
      ← (Pi.basisFun K I).sum_repr a, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have he : Over G (Pi.basisFun K I i) := by
      intro k
      rw [Pi.basisFun_apply, Pi.single_apply]
      split <;> simp
    have hi0 : B.flip (u j) (A.projection N h (Pi.basisFun K I i)) = 0 := hcoeff _ he j
    rw [map_smul, map_smul, hi0, smul_zero]
  exact mem_ann.mpr fun y hy ↦ hull_le hD.ker hker hy

/-- Containment in a `G`-defined center would force the fresh projection to
vanish too, so there is no extra exceptional parameter to avoid. -/
private lemma tilt_avoid (h : IsCompl A N) (hN : DefOver G N)
    (hτ : ∀ a ∈ G, τ a = φ a)
    (hne : sendB φ B (sendLin φ (A.projection N h) (τ ∘ w)) (τ ∘ w) ≠ 0) : w ∉ N := by
  intro hw
  obtain ⟨p⟩ := exists_chart N (Fintype.card_fin _)
  have he := tilt_expand hτ (p.def_iff.mp hN) (p.reconstruct w hw)
  have hzero : sendLin φ (A.projection N h) (τ ∘ w) = 0 := by
    rw [← he, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, sendLin_apply, Submodule.projection_apply_of_mem_right h (p.mem j)]
    simp
  exact hne (by simp [hzero])

/-- Transport a rank-one change of projection to the fresh vector. The
coefficient of the change there cannot vanish since it did not vanish at `w`. -/
private lemma tilt_change {C P : (I → K) →ₗ[K] (I → K)} {f : (I → K) →ₗ[K] K} {v : I → K}
    (hw : ∑ j, z j • u j = w) (hw' : ∑ j, z' j • (φ ∘ u j) = w')
    (hi : LinearIndependent (F.map φ) z') (hf : ∀ j, f (u j) ∈ F) (hfw : f w ≠ 0)
    (heq : ∀ x, C x = P x + f x • P v) (l : (I → L) →ₗ[L] L) (hv : l (φ ∘ C v) ≠ 0)
    (h0 : l (sendLin φ C w') = 0) : l (sendLin φ P w') ≠ 0 := by
  have hval (x : I → K) : l (φ ∘ C x) = l (φ ∘ P x) + φ (f x) * l (φ ∘ P v) := by
    have h : φ ∘ C x = φ ∘ P x + φ (f x) • (φ ∘ P v) := by
      rw [heq]
      funext i
      simp
    rw [h, map_add, map_smul, smul_eq_mul]
  have hv' : l (φ ∘ P v) ≠ 0 := by
    intro h
    exact hv (by rw [hval, h, mul_zero, add_zero])
  have he : ∑ j, z' j * φ (f (u j)) ≠ 0 := by
    intro h
    have hz := tilt_coeff hi _ hf h
    apply hfw
    rw [← hw, map_sum]
    simp only [map_smul, hz, smul_zero, Finset.sum_const_zero]
  intro hP
  apply mul_ne_zero he hv'
  rw [← hw', map_sum, map_sum] at h0 hP
  simp only [map_smul, sendLin_apply, smul_eq_mul] at h0 hP
  simp only [hval, mul_add, Finset.sum_add_distrib, hP, zero_add] at h0
  simpa only [Finset.sum_mul, mul_assoc] using h0

/-- Shear the old center `N` by `n ↦ n + e(n)v`, fixing `M`. Recording the
new projection on the right side avoids dividing by the shear determinant. -/
private lemma tilt_shear (h : IsCompl A N) (hN : DefOver G N) (hm : M ≤ N)
    {e : (I → K) →ₗ[K] K} (he : DOver G e) (hk : M ≤ LinearMap.ker e)
    {v : I → K} (hv : Over G v) (hd : 1 + e (N.projection A h.symm v) ≠ 0) :
    ∃ (U : Plane I K) (h' : IsCompl A U), DefOver G U ∧ M ≤ U ∧
      ∀ x, A.projection N h x = A.projection U h' x +
        e (N.projection A h.symm x) • A.projection U h' v := by
  let C := A.projection N h
  let D := N.projection A h.symm
  let T : (I → K) →ₗ[K] (I → K) := LinearMap.id + e.smulRight v
  let U := N.map T
  have ht (x : I → K) : T x = x + e x • v := rfl
  have hT : LOver G T := fun x hx i ↦ G.add_mem (hx i) (G.mul_mem (he x hx) (hv i))
  have hM : M ≤ U := by
    intro x hx
    have hx0 : e x = 0 := hk hx
    exact ⟨x, hm hx, by rw [ht, hx0, zero_smul, add_zero]⟩
  have hTU (x : I → K) : T (D x) ∈ U := ⟨_, Submodule.projection_apply_mem h.symm x, rfl⟩
  have hsum (x : I → K) : C x + T (D x) = x + e (D x) • v := by
    rw [ht, ← add_assoc, show C x + D x = x from Submodule.projection_add_projection_eq_self h x]
  have h' : IsCompl A U := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
    · rintro _ ha ⟨n, hn, rfl⟩
      have hdn : D n = n := Submodule.projection_apply_of_mem_left h.symm hn
      have hzero : D (T n) = 0 := Submodule.projection_apply_of_mem_right h.symm ha
      rw [ht, map_add, map_smul, hdn] at hzero
      have hz := congrArg e hzero
      rw [map_add, map_smul, smul_eq_mul, map_zero, ← mul_one_add] at hz
      have hen := (mul_eq_zero.mp hz).resolve_right hd
      rw [ht, hen, zero_smul, add_zero]
      simpa only [hen, zero_smul, add_zero] using hzero
    · have hin (x : I → K) : x + e (D x) • v ∈ A ⊔ U := by
        rw [← hsum]
        exact Submodule.add_mem_sup (Submodule.projection_apply_mem h x) (hTU x)
      have hvU : v ∈ A ⊔ U := by
        apply ((A ⊔ U : Plane I K).smul_mem_iff hd).mp
        rw [add_smul, one_smul]
        exact hin v
      intro x _
      exact ((A ⊔ U : Plane I K).add_mem_iff_left
        ((A ⊔ U : Plane I K).smul_mem _ hvU)).mp (hin x)
  refine ⟨U, h', hT.map hN, hM, fun x ↦ ?_⟩
  have eq := congrArg (A.projection U h') (hsum x)
  rw [map_add, Submodule.projection_apply_of_mem_left h' (Submodule.projection_apply_mem h x),
    Submodule.projection_apply_of_mem_right h' (hTU x), add_zero, map_add, map_smul] at eq
  exact eq

end

omit [Uncountable K] [Fintype I] [Algebra K L] [IsAlgClosed L] [IsAlgClosure K L] in
/-- One of the two signs of the direction has nonzero shear determinant. -/
private lemma tilt_sign {φ : K →+* L} {C : (I → K) →ₗ[K] (I → K)}
    {l : (I → L) →ₗ[L] L} {v : I → K} (f : (I → K) →ₗ[K] K)
    (hv : Over G v) (hne : l (φ ∘ C v) ≠ 0) :
    ∃ v, Over G v ∧ l (φ ∘ C v) ≠ 0 ∧ 1 + f v ≠ 0 := by
  by_cases h : 1 + f v = 0
  · refine ⟨-v, fun i ↦ G.neg_mem (hv i), ?_, ?_⟩
    · have e : φ ∘ C (-v) = -(φ ∘ C v) := by funext i; simp
      rw [e, map_neg]
      exact neg_ne_zero.mpr hne
    · rw [map_neg, eq_neg_of_add_eq_zero_right h, neg_neg]
      norm_num
  exact ⟨v, hv, hne, h⟩

lemma tilt (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [IsAlgClosure K L]
    (hc : Countable G) (hg : acl G = G) (hb : BOver G B) (hm : DefOver G M)
    (hd : Disjoint A M) (hw : w ∉ A ⊔ M)
    (hn : w ∉ ann B.flip (hull G A)) :
    ∃ (N : Plane I K) (h : IsCompl A N) (τ : K →+* L),
      DefOver G N ∧ M ≤ N ∧ w ∉ N ∧ (∀ a ∈ G, τ a = algebraMap K L a) ∧
      sendB (algebraMap K L) B (sendLin (algebraMap K L) (A.projection N h) (τ ∘ w)) (τ ∘ w) ≠ 0 := by
  let φ := algebraMap K L
  have ha : A ≠ ⊥ := by
    intro heq
    have hbot : DefOver G (⊥ : Plane I K) :=
      le_antisymm (Submodule.span_le.mpr fun _ hy ↦ hy.1) bot_le
    apply hn
    refine mem_ann.mpr fun a hmem ↦ ?_
    have ha0 : a = 0 := hull_le hbot heq.le hmem
    rw [ha0, map_zero]
  have hwM : w ∉ M := fun h ↦ hw (Submodule.mem_sup_right h)
  obtain ⟨N, hN, hMN, h, hwN⟩ := extend_compl G hm ha hd hwM
  obtain ⟨p⟩ := exists_chart A (Fintype.card_fin _)
  let x := entries p.vec
  let F := adj G x
  have hle : G ≤ F := le_adj G x
  let C := A.projection N h
  let D := N.projection A h.symm
  have hC : LOver F C := (p.defined G).proj (hN.mono hle) h
  have hD : LOver F D := (hN.mono hle).proj (p.defined G) h.symm
  obtain ⟨J, _, z, u, hz, hu, hu0⟩ := tilt_split G w
  obtain ⟨τ, hτ, hi⟩ := tilt_fresh L hc hg x hz
  have huw := tilt_expand hτ hu hu0
  let l : (I → L) →ₗ[L] L := (sendB φ B).flip (τ ∘ w)
  by_cases h0 : l (sendLin φ C (τ ∘ w)) = 0
  case neg => exact ⟨N, h, τ, hN, hMN, hwN, hτ, h0⟩
  have hwD : D w ∉ M := by
    intro hdw
    apply hw
    rw [← Submodule.projection_add_projection_eq_self h w]
    exact Submodule.add_mem_sup (Submodule.projection_apply_mem h w) hdw
  obtain ⟨e, he, hk, hne⟩ := hm.dual hwD
  let f := e.comp D
  have hf (j : J) : f (u j) ∈ F := he.mono hle _ (hD _ (fun i ↦ hle (hu j i)))
  obtain ⟨v, hv, hve⟩ := tilt_direction h hC hle hb hn hu hu0 huw hi
  obtain ⟨v, hv, hve, hdv⟩ := tilt_sign (φ := φ) (C := C) (l := l) f hv hve
  obtain ⟨U, h', hU, hMU, heq⟩ := tilt_shear h hN hMN he hk hv hdv
  have hne' : l (sendLin φ (A.projection U h') (τ ∘ w)) ≠ 0 :=
    tilt_change (f := f) (v := v) hu0 huw hi hf hne heq l hve h0
  exact ⟨U, h', τ, hU, hMU, tilt_avoid (B := B) h' hU hτ hne', hτ, hne'⟩

end Erdos1083
