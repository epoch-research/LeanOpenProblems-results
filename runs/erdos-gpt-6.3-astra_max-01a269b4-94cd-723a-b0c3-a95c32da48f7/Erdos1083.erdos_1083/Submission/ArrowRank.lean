import Submission.Arrow
/-! # Arrowhead witness and dimensions -/
noncomputable section
namespace Erdos1083.Arrow
open Module
variable {I K : Type} [Field K] [CharZero K] [Fintype I] {F G : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {M A N R : Plane I K} {a b : ℕ}
    {x y : Finset K} {u : I → K} {e l : Dual K (I → K)}

omit [CharZero K] [Fintype I] in
/-- Expanding the two null relations gives the height of the chord. -/
private lemma null_height {v z : I → K} {t : K} (hs : B.IsSymm) (ht : t ≠ 0)
    (hv : B v v = 0) (hw : B (v - t • z) (v - t • z) = 0) :
    2 * B z v = B z z * t := by
  rw [B.sub_left, B.sub_right v, B.sub_right (t • z), hs.eq v (t • z),
    B.smul_left, B.smul_left, B.smul_right, hv] at hw
  apply mul_left_cancel₀ ht
  linear_combination -hw

omit [CharZero K] in
/-- Either endpoint, together with the normalized direction, defines all the data. -/
private lemma data_over {P : End I K} {z w : I → K}
    (hP : LOver G P) (he : DOver G e) (hb : BOver G B) (hle : G ≤ F)
    (hz : Over F z) (hw : Over F w) :
    ∀ k ∈ data z (trace P e z w) (emit B e z w), k ∈ F := by
  have ht := he.mono hle w hw
  have hb' := hb.mono hle
  intro k hk
  simp only [data, Finset.mem_union, Finset.mem_singleton, mem_vals] at hk
  rcases hk with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
  · exact hz i
  · exact F.sub_mem (hP.mono hle w hw i) (F.mul_mem ht (hz i))
  · exact F.sub_mem (F.mul_mem (by simp) (hb' _ _ hz hw)) (F.mul_mem (hb' _ _ hz hz) ht)

open scoped Classical in
lemma packet (hF : Uncountable F) (hGF : G ≤ F)
    (hs : B.IsSymm) (hb : BOver G B)
    (hm : DefOver G M) (hi : IsoPlane B M) (hr : DefOver G R) (hRM : IsCompl R M)
    (hn : DefOver G N) (hMN : M ≤ N) (ha : DefOver (adj G x) A) (hAN : IsCompl A N)
    {U : Plane I K} (hU : DefOver F U) (hMU : M ≤ U) (huU : u ∈ U) (haU : A ≤ U)
    (hd : finrank K (N ⊓ U : Plane I K) = finrank K M + a) (hda : finrank K A + a = b + 1)
    (hu : Over (adj G y) u) (hq : B u u = 0) (huA : u ∈ ann B A) (hia : IsoPlane B A)
    (hl : DOver G l) (hlN : N ≤ LinearMap.ker l) (hl1 : l u = 1)
    (he : DOver G e) (heM : M ≤ LinearMap.ker e) (he' : e (u - A.projection N hAN u) ≠ 0) :
    ∃ (z r : I → K) (s : K), Packet B (R.projection M hRM) (A.projection N hAN) e u z r s ∧
      (∀ w ∈ data z r s, w ∈ adj G (x ∪ y)) ∧
      rk (adj F x) (data z r s) < b ∧ rk (adj F y) (data z r s) < a := by
  let P := R.projection M hRM
  let p := A.projection N hAN
  let v := u - p u
  let t := e v
  have ht : t ≠ 0 := he'
  have hpu : p u ∈ A := Submodule.projection_apply_mem hAN u
  have hv : v ∈ N := Submodule.sub_projection_mem hAN u
  have hM (w) : w - P w ∈ M := Submodule.sub_projection_mem hRM w
  have hPvN : P v ∈ N := (N.sub_mem_iff_right hv).mp (hMN (hM v))
  -- Normalize the representative of the chord in the complement of M.
  let z := t⁻¹ • P v
  have hPv : P v = t • z := (smul_inv_smul₀ ht (P v)).symm
  have hz : z ∈ R ⊓ N := (R ⊓ N : Plane I K).smul_mem _
    ⟨Submodule.projection_apply_mem hRM v, hPvN⟩
  have hez : e z = 1 := by
    have h : e (v - P v) = 0 := heM (hM v)
    rw [map_sub, sub_eq_zero] at h
    dsimp only [z, t]
    rw [map_smul, smul_eq_mul, ← h, inv_mul_cancel₀ ht]
  have hlp : l (p u) = 1 := by
    have h : l (u - p u) = 0 := hlN hv
    rw [map_sub, hl1, sub_eq_zero] at h
    exact h.symm
  have hnull (w w') : B (w - P w) (w' - P w') = 0 := hi _ (hM w) _ (hM w')
  have hfac (w) : p (P w) = p w := by
    have h : p (w - P w) = 0 := Submodule.projection_apply_of_mem_right hAN (hMN (hM w))
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hgap : e (p u) ≠ e u := by
    have h : e (u - p u) ≠ 0 := ht
    rw [map_sub, sub_ne_zero] at h
    exact h.symm
  have hx0 : B (p u) (p u) = 0 := hia _ hpu _ hpu
  have hv0 : B v v = 0 := by
    have h := mem_ann.mp huA _ hpu
    dsimp only [v]
    rw [B.sub_left, B.sub_right, B.sub_right, hs.eq (p u) u, hq, hx0, h]
    simp
  let r := trace P e z u
  let s := emit B e z u
  have pkt : Packet B P p e u z r s := by
    refine ⟨hs, hnull, hfac, Submodule.projection_apply_of_mem_right hAN hz.2,
      hgap, hx0, hq, ?_, rfl, ?_, rfl⟩
    · have h : P (u - p u) = e (u - p u) • z := hPv
      rw [map_sub, map_sub, sub_smul] at h
      exact (sub_eq_sub_iff_sub_eq_sub.mpr h).symm
    · have h := hnull v v
      rw [hPv] at h
      have h' := null_height hs ht hv0 h
      dsimp only [t, v] at h'
      rw [map_sub, map_sub, mul_sub, mul_sub] at h'
      exact (sub_eq_sub_iff_sub_eq_sub.mpr h').symm
  -- In the ambient slice of N the two complementary summands are M and R ∩ N.
  have hzrk : rk F (vals z) + 1 ≤ a := by
    have hvu : v ∈ U := U.sub_mem huU (haU hpu)
    have hpvu : P v ∈ U := (U.sub_mem_iff_right hvu).mp (hMU (hM v))
    have hz' : z ∈ R ⊓ (N ⊓ U) := ⟨hz.1,hz.2,U.smul_mem _ hpvu⟩
    have hsum : M ⊔ R ⊓ (N ⊓ U) = N ⊓ U := by
      rw [← sup_inf_assoc_of_le R (le_inf hMN hMU), hRM.symm.sup_eq_top, top_inf_eq]
    have hdim := M.finrank_sup_add_finrank_inf_eq (R ⊓ (N ⊓ U))
    rw [hsum, (hRM.symm.disjoint.mono_right inf_le_left).eq_bot,
      finrank_bot, add_zero, hd] at hdim
    rw [Nat.add_left_cancel hdim]
    exact rank_normal hF ((hr.mono hGF).inf ((hn.mono hGF).inf hU)) hz' (p := e) (he.mono hGF) hez
  have hP : LOver G P := hr.proj hm hRM
  refine ⟨z, r, s, pkt, ?_, ?_, ?_⟩
  · let D := adj G (x ∪ y)
    have hGD : G ≤ D := le_adj G _
    have hxD : adj G x ≤ D := adj_mono le_rfl (Finset.subset_union_left ..)
    have hyD : adj G y ≤ D := adj_mono le_rfl (Finset.subset_union_right ..)
    have huD : Over D u := fun i ↦ hyD (hu i)
    have hpD : LOver D p := (ha.mono hxD).proj (hn.mono hGD) hAN
    have hvD : Over D v := fun i ↦ D.sub_mem (huD i) (hpD _ huD i)
    have hzD : Over D z := fun i ↦
      D.mul_mem (D.inv_mem (he.mono hGD v hvD)) (hP.mono hGD v hvD i)
    exact data_over hP he hb hGD hzD huD
  · -- Given x, it suffices to adjoin the normalized points p u and z.
    have hFx := hGF.trans (le_adj F x)
    have hunc : Uncountable (adj F x) := (Subfield.inclusion (le_adj F x)).injective.uncountable
    have hprk := rank_normal hunc (ha.mono (adj_mono hGF (Finset.Subset.refl x))) hpu
      (p := l) (hl.mono hFx) hlp
    have hle : rk (adj F x) (data z r s) ≤ rk (adj F x) (vals (p u) ∪ vals z) := by
      apply rk_le_adj
      rw [← pkt.left, ← pkt.left', adj_union]
      have hD := hFx.trans (le_adj _ (vals (p u)))
      exact data_over hP he hb (hD.trans (le_adj _ (vals z))) (adj_mem z)
        (fun i ↦ le_adj _ _ (adj_mem (p u) i))
    rw [rk_union] at hle
    have := rk_anti ((le_adj F x).trans (le_adj _ (vals (p u)))) (vals z)
    omega
  · -- Given y, the original endpoint is already defined.
    have hle : rk (adj F y) (data z r s) ≤ rk (adj F y) (vals z) := by
      apply rk_le_adj
      have hD := (hGF.trans (le_adj F y)).trans (le_adj _ (vals z))
      exact data_over hP he hb hD (adj_mem z)
        (fun i ↦ le_adj _ _ (adj_mono hGF (Finset.Subset.refl y) (hu i)))
    exact lt_of_le_of_lt (hle.trans (rk_anti (le_adj F y) (vals z))) hzrk
end Erdos1083.Arrow
