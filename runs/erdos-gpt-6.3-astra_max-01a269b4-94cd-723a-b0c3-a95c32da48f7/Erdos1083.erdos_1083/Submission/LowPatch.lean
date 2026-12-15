import Submission.Bridge

/-! # A low-rank null plane in a patch -/
noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]
    {F : Subfield K} {B : LinearMap.BilinForm K (I → K)} {W : Plane I K}
    {z w : I → K} {a : ℕ}

namespace LowPatch

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma cut_dim (P : Plane I K) (l : Space I K →ₗ[K] K) :
    finrank K P ≤ finrank K (P ⊓ LinearMap.ker l : Plane I K) + 1 := by
  have hd := P.finrank_sup_add_finrank_inf_eq (LinearMap.ker l)
  have ht := Submodule.finrank_le (P ⊔ LinearMap.ker l)
  have hl := l.finrank_range_add_finrank_ker
  have hr := (LinearMap.range l).finrank_le
  rw [finrank_self] at hr
  omega

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma orthogonal_vector {C P : Plane I K} (hnd : B.Nondegenerate)
    (hd : finrank K C < finrank K P) :
    ∃ x ∈ P, x ∈ ann B C ∧ x ≠ 0 := by
  by_contra! he
  have hdj : Disjoint P (ann B C) := Submodule.disjoint_def.mpr he
  have hle := Submodule.finrank_add_finrank_le_of_disjoint hdj
  rw [finrank_pi] at hle
  have := ann_finrank hnd C
  omega

omit [Fintype I] in
/-- On an indefinite two-plane solve the quadratic without normalizing the two vectors.
The pairing with the positive vector witnesses that the result is not in the radical. -/
private lemma null_vector (hF : Euclid F) (hs : B.IsSymm) {V : Plane I K} {x y : I → K}
    (hx : x ∈ V) (hy : y ∈ V) (hpos : 0 < B x x) (hneg : B y y < 0) :
    ∃ q ∈ V, B q q = 0 ∧ B x q ≠ 0 := by
  have hd : 0 < (B x y)^2 - B x x * B y y :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg hpos hneg).trans_le (sq_nonneg _))
  obtain ⟨r, hr⟩ := hF.root _ hd.le
  have hr0 : r ≠ 0 := fun he => hd.ne' (hr.symm.trans (by simp [he]))
  refine ⟨(r - B x y) • x + B x x • y, V.add_mem (V.smul_mem _ hx) (V.smul_mem _ hy), ?_, ?_⟩
  · simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hs.eq y x]
    linear_combination B x x * hr
  · rw [B.add_right, B.smul_right, B.smul_right, sub_mul, mul_comm (B x y), sub_add_cancel]
    exact mul_ne_zero hr0 hpos.ne'

/-- First impose the annihilator equations of `C`. Projecting the positive vector off
`p` then preserves all these equations, and can only increase its norm. -/
private lemma extend_vector (h : Patch F B W z w a) (hF : Euclid F) (hs : B.IsSymm)
    (hnd : B.Nondegenerate) {C : Plane I K} (hdC : finrank K C + 1 = a)
    (hpC : h.p ∈ ann B C) :
    ∃ q ∈ h.D ⊓ ann B C ⊓ LinearMap.ker (B h.p), B q q = 0 ∧ q ∉ C := by
  let U := h.D ⊓ ann B C
  let V := U ⊓ LinearMap.ker (B h.p)
  obtain ⟨P, hPD, hdP, hP⟩ := h.plus
  obtain ⟨u, huP, huC, hu0⟩ := orthogonal_vector (C := C) (P := P) hnd (by omega)
  let t := B h.p u / B h.p h.p
  let x := u - t • h.p
  have ht : t * B h.p h.p = B h.p u := div_mul_cancel₀ _ h.neg.ne
  have hxV : x ∈ V := by
    refine ⟨U.sub_mem ⟨hPD huP, huC⟩ (U.smul_mem _ ⟨h.unit, hpC⟩), LinearMap.mem_ker.mpr ?_⟩
    rw [B.sub_right, B.smul_right, ht, sub_self]
  have hpos : 0 < B x x := by
    have he : B x x = B u u - t^2 * B h.p h.p := by
      simp only [x, B.sub_left, B.sub_right, B.smul_left, B.smul_right, hs.eq u h.p, ← ht]
      ring
    rw [he]
    exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.neg.le).trans_lt
      (hP u huP hu0))
  obtain ⟨N, hND, hdN, hN⟩ := h.minus
  have hcut := cut_dim N (B h.p)
  obtain ⟨y, hyN, hyC, hy0⟩ := orthogonal_vector (C := C) (P := N ⊓ LinearMap.ker (B h.p))
    hnd (by omega)
  have hyV : y ∈ V := ⟨⟨hND hyN.1, hyC⟩, hyN.2⟩
  obtain ⟨q, hq, hq0, hne⟩ := null_vector hF hs hxV hyV hpos (hN y hyN.1 hy0)
  exact ⟨q, hq, hq0, fun hqC => hne (mem_ann.mp hxV.1.2 q hqC)⟩

/-- The radical `C` costs at most `a-2` parameters. In `D ∩ Cᗮ`, the new line
modulo `C` satisfies a nontrivial quadratic, so costs at most one more. -/
private lemma short_extension (h : Patch F B W z w a) (hu : Uncountable F)
    (hb : BOver F B) (hs : B.IsSymm) (hnd : B.Nondegenerate) (ha : 2 ≤ a)
    {C A : Plane I K} (hdC : finrank K C + 1 = a) (hpC : h.p ∈ ann B C)
    (hC : Short F C (a-2)) (hl : C ≤ A) (hr : A ≤ h.D ⊓ ann B C)
    (hdA : finrank K A = finrank K C + 1) (hiA : IsoPlane B A) :
    Short F A (a-1) := by
  let U := h.D ⊓ ann B C
  have hCD : C ≤ h.D := hl.trans (hr.trans inf_le_left)
  have hsupD : h.D ⊔ ann B h.D = ⊤ := by
    apply Submodule.eq_top_of_disjoint
    · rw [finrank_pi, add_comm, ann_finrank hnd]
    · exact disjoint_iff.mpr h.nd
  have hsup : h.D ⊔ ann B C = ⊤ :=
    top_unique (hsupD.ge.trans (sup_le_sup_left (ann_anti B hCD) _))
  have hdU : finrank K U = a+2 := by
    have hd := h.D.finrank_sup_add_finrank_inf_eq (ann B C)
    rw [hsup, finrank_top, finrank_pi] at hd
    have := h.dimD
    have := ann_finrank hnd C
    unfold U
    omega
  have hpU : h.p ∈ U := ⟨h.unit, hpC⟩
  have hn : ¬IsoPlane B U := fun hi => h.neg.ne (hi _ hpU _ hpU)
  have hrad : Perp B C U := (show Perp B U C from fun _ hx => hx.2).swap hs
  obtain ⟨t, ht, hdefC⟩ := hC
  have huG : Uncountable (adj F t) := (Subfield.inclusion (le_adj F t)).injective.uncountable
  have hbG := hb.mono (le_adj F t)
  have hdefU : DefOver (adj F t) U := (h.defD.mono (le_adj F t)).inf (hdefC.ann hbG)
  obtain ⟨q⟩ := exists_chart A (Fintype.card_fin _)
  have hq := rank_extension_quad huG hdefU hdefC hl hr hdA hbG hs hiA hn hrad q
  -- Use the same equality instance for the union as in `rk_union` and `adj_union`.
  let : DecidableEq K := fun _ _ => Classical.propDecidable _
  refine ⟨t ∪ entries q.vec, ?_, ?_⟩
  · rw [rk_union]
    omega
  · rw [adj_union]
    exact q.defined _

end LowPatch

lemma Patch.low (h : Patch F B W z w a) (hu : Uncountable F) (hF : Euclid F)
    (hb : BOver F B) (hs : B.IsSymm) (hnd : B.Nondegenerate) (ha : 2 ≤ a) :
    ∃ A : Plane I K, A ≤ W ∧ finrank K A = a ∧ IsoPlane B A ∧ h.v ∈ A ∧
      (∀ u ∈ A, B (z - h.t • w) u = 0) ∧ Short F A (a-1) := by
  have cut {A : Plane I K} (hAD : A ≤ h.D) (hAp : A ≤ LinearMap.ker (B h.p)) :
      ∀ u ∈ A, B (z - h.t • w) u = 0 := by
    intro u hu
    have he := mem_ann.mp h.aux u (hAD hu)
    rw [B.sub_left, LinearMap.mem_ker.mp (hAp hu), sub_zero] at he
    exact he
  by_cases hkill : h.M ≤ LinearMap.ker (B h.p)
  · refine ⟨h.M, h.le.trans h.sub, h.dimM, h.iso, h.mem, cut h.le hkill,
      ∅, ?_, h.defM.mono (le_adj F _)⟩
    exact (rk_le_card _ _).trans (by simp)
  -- The proper cut of `M` is a hyperplane containing the fixed line through `v`.
  let C := h.M ⊓ LinearMap.ker (B h.p)
  have hCM : C ≤ h.M := inf_le_left
  have hCp : C ≤ LinearMap.ker (B h.p) := inf_le_right
  have hpC : h.p ∈ ann B C := fun _ hc => hCp hc
  have hdC : finrank K C + 1 = a := by
    have hlt : C < h.M := lt_of_le_not_ge hCM (fun he => hkill (he.trans hCp))
    exact (Nat.le_antisymm (Submodule.finrank_lt_finrank_of_lt hlt)
      (LowPatch.cut_dim h.M (B h.p))).trans h.dimM
  have hvC : h.v ∈ C := ⟨h.mem, h.atv⟩
  have hC : Short F C (a-2) := by
    have hv0 : h.v ≠ 0 := fun he => h.nonzero (by rw [he, map_zero])
    refine short_hyperplane hu hb hs hnd h.defM (DefOver.line h.param)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hvC) hCM (hdC.trans h.dimM.symm) ?_
    rw [finrank_span_singleton hv0, h.dimM]
    omega
  -- Extend inside the cut of `D`, keeping the new vector orthogonal to `C`.
  obtain ⟨q, hq, hq0, hqC⟩ := LowPatch.extend_vector h hF hs hnd hdC hpC
  let L := Submodule.span K {q}
  let A := C ⊔ L
  have hdA : finrank K A = finrank K C + 1 := Submodule.finrank_sup_span_singleton hqC
  have hiC := h.iso.sub hCM
  have hAV : A ≤ h.D ⊓ ann B C ⊓ LinearMap.ker (B h.p) :=
    sup_le (le_inf (le_inf (hCM.trans h.le) hiC) hCp)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hq)
  have hAU : A ≤ h.D ⊓ ann B C := hAV.trans inf_le_left
  have hAD : A ≤ h.D := hAU.trans inf_le_left
  have hiL : IsoPlane B L := by
    change L ≤ ann B L
    refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
    change L ≤ LinearMap.ker (B q)
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr hq0
  have hperp : Perp B L C := (Submodule.span_singleton_le_iff_mem _ _).mpr hq.1.2
  have hiA : IsoPlane B A := hiC.sup hs hiL (hperp.swap hs)
  exact ⟨A, hAD.trans h.sub, hdA.trans hdC, hiA, Submodule.mem_sup_left hvC,
    cut hAD (hAV.trans inf_le_right),
    LowPatch.short_extension h hu hb hs hnd ha hdC hpC hC le_sup_left hAU hdA hiA⟩

end Erdos1083
