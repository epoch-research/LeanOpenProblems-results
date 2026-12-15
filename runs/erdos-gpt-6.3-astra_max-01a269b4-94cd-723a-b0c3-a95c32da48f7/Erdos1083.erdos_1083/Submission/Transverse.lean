import Submission.Label

/-! # Maximal totally isotropic subspaces through a prescribed subspace -/

noncomputable section
namespace Erdos1083
open Module
variable {I K : Type} [Field K] [CharZero K] [Fintype I] {F : Subfield K}
    {A C H M : Plane I K} {d : ℕ} {B : LinearMap.BilinForm K (I → K)}

omit [CharZero K] in
/-- Extend `H` to a maximal totally isotropic plane defined over `F`. -/
lemma max_through (hd : Fintype.card I = 2*d+2) (hn : B.Nondegenerate) (hs : B.IsSymm)
    (hb : BOver F B) (hm : DefOver F M) (hi : IsoPlane B M) (hr : finrank K M = d+1)
    (hh : DefOver F H) (hh' : IsoPlane B H) :
    ∃ P : Plane I K, DefOver F P ∧ IsoPlane B P ∧ finrank K P = d+1 ∧ H ≤ P := by
  have hM : M = ann B M := by
    apply Submodule.eq_of_le_of_finrank_eq (show M ≤ ann B M from hi)
    have := ann_finrank hn M
    omega
  refine ⟨H ⊔ (M ⊓ ann B H), hh.sup (hm.inf (hh.ann hb)), ?_, ?_, le_sup_left⟩
  · change H ⊔ (M ⊓ ann B H) ≤ ann B (H ⊔ (M ⊓ ann B H))
    rw [ann_sup]
    have ho : Perp B (M ⊓ ann B H) H := (show M ⊓ ann B H ≤ ann B H from inf_le_right)
    have ht : IsoPlane B (M ⊓ ann B H) := hi.sub inf_le_left
    exact sup_le (le_inf hh' (ho.swap hs)) (le_inf inf_le_right ht)
  · -- Since `M` is self-annihilating, `M ⊓ ann B H` is the annihilator of `H ⊔ M`.
    have h₁ := ann_finrank hn (H ⊔ M)
    rw [ann_sup, ← hM, inf_comm] at h₁
    have h₂ := H.finrank_sup_add_finrank_inf_eq M
    have h₃ := H.finrank_sup_add_finrank_inf_eq (M ⊓ ann B H)
    have hl : H ⊓ M ≤ ann B H := inf_le_left.trans (show H ≤ ann B H from hh')
    rw [← inf_assoc, inf_eq_left.mpr hl] at h₃
    omega

omit [Fintype I] in
/-- A normal over `F` can avoid both the polar hyperplane of `w` and the null cone. -/
private lemma tran_normal (hs : B.IsSymm) (ha : DefOver F A) (hna : ¬IsoPlane B A)
    {w : I → K} (hw : w ∉ ann B A) :
    ∃ n ∈ A, Over F n ∧ B n w ≠ 0 ∧ B n n ≠ 0 := by
  unfold DefOver at ha
  obtain ⟨u, hu, huF, huw⟩ : ∃ u ∈ A, Over F u ∧ B u w ≠ 0 := by
    by_contra! h
    apply hw
    change A ≤ LinearMap.ker (B w)
    refine ha.ge.trans (Submodule.span_le.mpr ?_)
    rintro x ⟨hx, hxF⟩
    change B w x = 0
    rw [hs.eq]
    exact h x hx hxF
  by_contra! hz
  -- If `v` is orthogonal to `w`, then both `u + v` and `u - v` avoid the hyperplane.
  have hnull (v : I → K) (hv : v ∈ A) (hvF : Over F v) : B v v = 0 := by
    by_cases hvw : B v w = 0
    · have hp := hz (u + v) (A.add_mem hu hv) (fun i => F.add_mem (huF i) (hvF i))
        (by simpa [hvw] using huw)
      have hm := hz (u - v) (A.sub_mem hu hv) (fun i => F.sub_mem (huF i) (hvF i))
        (by simpa [hvw] using huw)
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hz u hu huF huw]
        at hp hm
      apply mul_left_cancel₀ (two_ne_zero' K)
      linear_combination hp + hm
    · exact hz v hv hvF hvw
  -- Polarize on the spanning vectors over `F`.
  apply hna
  change A ≤ ann B A
  refine ha.ge.trans (Submodule.span_le.mpr ?_)
  rintro x ⟨hx, hxF⟩
  change A ≤ LinearMap.ker (B x)
  refine ha.ge.trans (Submodule.span_le.mpr ?_)
  rintro y ⟨hy, hyF⟩
  change B x y = 0
  have hxy := hnull (x + y) (A.add_mem hx hy) (fun i => F.add_mem (hxF i) (hyF i))
  simp only [map_add, LinearMap.add_apply, hnull x hx hxF, hnull y hy hyF, hs.eq y x] at hxy
  apply mul_left_cancel₀ (two_ne_zero' K)
  linear_combination hxy

omit [Fintype I] in
/-- Reflect `A` across the hyperplane orthogonal to `n`. The reflection fixes `H`,
and the new intersection with `C` is contained in the old one but omits `w`. -/
private lemma tran_reduce (hs : B.IsSymm) (hb : BOver F B) (ha : DefOver F A)
    (hi : IsoPlane B A) (hc : IsoPlane B C) (hl : H ≤ A) {w n : I → K}
    (hw : w ∈ A ⊓ C) (hnH : n ∈ ann B H) (hnF : Over F n) (hnw : B n w ≠ 0)
    (hnn : B n n ≠ 0) :
    ∃ Q : Plane I K, DefOver F Q ∧ IsoPlane B Q ∧ finrank K Q = finrank K A ∧ H ≤ Q ∧
      Q ⊓ C < A ⊓ C := by
  let f : Dual K (I → K) := (2 / B n n) • B n
  have hf (x : I → K) : f x = 2 / B n n * B n x := rfl
  have hf₂ : f n = 2 := by rw [hf, div_mul_cancel₀ _ hnn]
  let σ := reflection hf₂
  have hσ (x : I → K) : σ x = x - f x • n := reflection_apply _ hf₂
  let Q := A.map σ.toLinearMap
  have memQ (x : I → K) : x ∈ Q ↔ σ x ∈ A := A.mem_map_equiv (e := σ)
  refine ⟨Q, ?_, ?_, σ.finrank_map_eq A, ?_, ?_⟩
  · have hF (x : I → K) (hx : Over F x) : Over F (σ x) := by
      intro i
      rw [hσ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf]
      exact F.sub_mem (hx i) (F.mul_mem (F.mul_mem
        (F.div_mem (ofNat_mem F 2) (hb _ _ hnF hnF)) (hb _ _ hnF hx)) (hnF i))
    unfold DefOver at ha ⊢
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
    refine (Submodule.map_mono (f := σ.toLinearMap) ha.ge).trans ?_
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    exact ⟨Submodule.mem_map.mpr ⟨x, hx, rfl⟩, hF x hxF⟩
  · have hB (x y : I → K) : B (σ x) (σ y) = B x y := by
      simp only [hσ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hs.eq x n, hf]
      field_simp
      ring
    intro x hx y hy
    rw [← hB]
    exact hi _ ((memQ x).mp hx) _ ((memQ y).mp hy)
  · intro x hx
    rw [memQ, hσ, hf, (mem_ann.mp hnH) x hx, mul_zero, zero_smul, sub_zero]
    exact hl hx
  · have hzero (x : I → K) (hx : x ∈ Q ⊓ C) : f x = 0 := by
      have e := hi _ ((memQ x).mp hx.1) w hw.1
      rw [hσ, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hc x hx.2 w hw.2, zero_sub, neg_eq_zero] at e
      exact (mul_eq_zero.mp e).resolve_right hnw
    refine lt_of_le_not_ge ?_ ?_
    · intro x hx
      have h := (memQ x).mp hx.1
      rw [hσ, hzero x hx, zero_smul, sub_zero] at h
      exact ⟨h, hx.2⟩
    · intro h
      exact mul_ne_zero (div_ne_zero two_ne_zero hnn) hnw (hzero w (h hw))

/-- The extension can be chosen to meet the null plane `C` exactly in `H`,
even when `C` itself is not defined over `F`. -/
lemma transverse_max (hd : Fintype.card I = 2*d+2) (hn : B.Nondegenerate) (hs : B.IsSymm)
    (hb : BOver F B) (hm : DefOver F M) (hi : IsoPlane B M) (hr : finrank K M = d+1)
    (hh : DefOver F H) (hc : IsoPlane B C) (hl : H ≤ C) (hsmall : finrank K H ≤ d) :
    ∃ P : Plane I K, DefOver F P ∧ IsoPlane B P ∧ finrank K P = d+1 ∧ P ⊓ C = H := by
  obtain ⟨P, hmin⟩ := exists_minimalFor_of_wellFoundedLT _
    (fun P : Plane I K => finrank K ↥(P ⊓ C)) (max_through hd hn hs hb hm hi hr hh (hc.sub hl))
  obtain ⟨hp, hpi, hpr, hhp⟩ := hmin.prop
  refine ⟨P, hp, hpi, hpr, ?_⟩
  by_contra hne
  have hlt : H < P ⊓ C := lt_of_le_of_ne (le_inf hhp hl) (Ne.symm hne)
  obtain ⟨w, hw, hwH⟩ := SetLike.exists_of_lt hlt
  have hna : ¬IsoPlane B (ann B H) := by
    intro ha
    have h₁ := iso_dim hn ha
    have h₂ := ann_finrank hn H
    omega
  obtain ⟨n, hnH, hnF, hnw, hnn⟩ := tran_normal hs (hh.ann hb) hna
    (w := w) (by rwa [ann_ann hn hs H])
  obtain ⟨Q, hq, hqi, hqr, hhq, hlt'⟩ := tran_reduce hs hb hp hpi hc hhp hw hnH hnF hnw hnn
  exact hmin.not_lt (j := Q) ⟨hq, hqi, hqr.trans hpr, hhq⟩
    (Submodule.finrank_lt_finrank_of_lt hlt')

end Erdos1083
