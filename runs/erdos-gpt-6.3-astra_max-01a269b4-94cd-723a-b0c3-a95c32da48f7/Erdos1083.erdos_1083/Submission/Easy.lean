import Submission.Bridge

/-! # A bridge from a fixed null direction outside the common core -/
noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [CharZero K] [Fintype I] {F : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {G H X Y M : Plane I K} {x y : Finset K} {d a b : ℕ}

namespace Easy

omit [CharZero K] [Fintype I] in
private lemma outside {A C : Plane I K} (ha : DefOver F A) (hn : ¬A ≤ C) :
    ∃ v ∈ A, Over F v ∧ v ∉ C := by
  by_contra! he
  unfold DefOver at ha
  exact hn (ha.ge.trans (Submodule.span_le.mpr fun v hv => he v hv.1 hv.2))

omit [CharZero K] in
/-- Interpolate between two fixed planes by adjoining one fixed vector at a time. -/
private lemma between {C A : Plane I K} {n : ℕ} (hc : DefOver F C) (ha : DefOver F A)
    (hl : C ≤ A) (hcn : finrank K C ≤ n) (hna : n ≤ finrank K A) :
    ∃ T : Plane I K, DefOver F T ∧ C ≤ T ∧ T ≤ A ∧ finrank K T = n := by
  induction n, hcn using Nat.le_induction with
  | base => exact ⟨C, hc, le_rfl, hl, rfl⟩
  | succ n _ ih =>
    obtain ⟨T, ht, hct, hta, hd⟩ := ih (by omega)
    have hne : ¬A ≤ T := by
      intro h
      have := Submodule.finrank_mono h
      omega
    obtain ⟨v, hv, hvo, hvt⟩ := outside ha hne
    refine ⟨_, ht.sup (DefOver.line hvo), hct.trans le_sup_left,
      sup_le hta ((Submodule.span_singleton_le_iff_mem _ _).mpr hv), ?_⟩
    rw [Submodule.finrank_sup_span_singleton hvt, hd]

omit [CharZero K] in
/-- In a maximal null plane through `rad B G` and `u`, the annihilator of `G`
exceeds the intersection with `G` by `a` dimensions. Keep a fixed vector outside
`G` when trimming this annihilator to the dimension needed for the cut. -/
private lemma null_plane (h : Ridge F B G H X Y x y d a b) (hm : DefOver F M)
    (hi : IsoPlane B M) (hd : finrank K M = d+1)
    {u : I → K} (hu : u ∈ G) (ho : Over F u) (hn : u ∉ H) (hq : B u u = 0) :
    ∃ v, Over F v ∧ v ∉ G ∧ ∃ T : Plane I K, DefOver F T ∧ IsoPlane B T ∧
      H ⊔ Submodule.span K {v} ≤ T ∧ T ≤ ann B G ∧ finrank K T = finrank K H + a + 1 := by
  let R := G ⊓ ann B G
  have hHR : H ≤ R := le_inf h.hg ((h.edge.swap h.sym).sub h.hy.2.1 h.gx.2.1)
  have hR : DefOver F R := h.gx.1.inf (h.gx.1.ann h.form)
  have hRG : Perp B R G := (show R ≤ ann B G from inf_le_right)
  have hiR : IsoPlane B R := hRG.sub le_rfl inf_le_left
  have huG := (Submodule.span_singleton_le_iff_mem _ _).mpr hu
  have hiu : IsoPlane B (Submodule.span K {u}) := by
    intro v hv w hw
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [B.smul_left, B.smul_right, hq, mul_zero, mul_zero]
  obtain ⟨P, hP, hiP, hdP, hl⟩ := max_through h.dim h.nd h.sym h.form hm hi hd
    (hR.sup (DefOver.line ho)) (hiR.sup h.sym hiu (hRG.sub le_rfl huG))
  have hHP : H ≤ P := hHR.trans (le_sup_left.trans hl)
  let N := P ⊓ ann B G
  have hN : DefOver F N := hP.inf (h.gx.1.ann h.form)
  have hdN : finrank K N = finrank K (P ⊓ G : Plane I K) + a := by
    have := h.dim
    have hself : P = ann B P := by
      apply Submodule.eq_of_le_of_finrank_eq (show P ≤ ann B P from hiP)
      have := ann_finrank h.nd P
      omega
    have he := ann_finrank h.nd (P ⊔ G)
    rw [ann_sup, ← hself] at he
    have := P.finrank_sup_add_finrank_inf_eq G
    have := h.gdim
    have := h.ad
    unfold N
    omega
  have hNG : ¬N ≤ G := by
    intro he
    have := Submodule.finrank_mono (show N ≤ P ⊓ G from le_inf inf_le_left he)
    have := h.ha
    omega
  obtain ⟨v, hv, hvo, hvG⟩ := outside hN hNG
  have hHN : H ≤ N := le_inf hHP (hHR.trans inf_le_right)
  have hbig : finrank K H + a + 1 ≤ finrank K N := by
    have hle : H ⊔ Submodule.span K {u} ≤ P ⊓ G :=
      le_inf (sup_le hHP (le_sup_right.trans hl)) (sup_le h.hg huG)
    have := Submodule.finrank_mono hle
    rw [Submodule.finrank_sup_span_singleton hn] at this
    rw [hdN, Nat.add_right_comm]
    exact Nat.add_le_add_right this a
  obtain ⟨T, hT, hCT, hTN, hdT⟩ := between (h.hy.1.sup (DefOver.line hvo)) hN
    (sup_le hHN ((Submodule.span_singleton_le_iff_mem _ _).mpr hv))
    (by rw [Submodule.finrank_sup_span_singleton (show v ∉ H from fun e => hvG (h.hg e))]; omega)
    hbig
  exact ⟨v, hvo, hvG, T, hT, hiP.sub (hTN.trans inf_le_left), hCT, hTN.trans inf_le_right, hdT⟩

omit [CharZero K] in
/-- Cut `T` by a functional vanishing on `C`. If the equation is redundant,
choose a fixed hyperplane containing `C` instead. -/
private lemma hyperplane {C T : Plane I K} {p : (I → K) →ₗ[K] K}
    (hc : DefOver F C) (ht : DefOver F T) (hl : C ≤ T) (hd : finrank K C < finrank K T)
    (hk : C ≤ LinearMap.ker p) :
    ∃ A : Plane I K, C ≤ A ∧ A ≤ T ∧ A ≤ LinearMap.ker p ∧ finrank K A + 1 = finrank K T := by
  by_cases he : T ≤ LinearMap.ker p
  · obtain ⟨A, -, hCA, hAT, hdA⟩ := between (n := finrank K T - 1) hc ht hl
      (by omega) (Nat.sub_le _ _)
    exact ⟨A, hCA, hAT, hAT.trans he, by omega⟩
  obtain ⟨w, hw, -, hwp⟩ := outside ht he
  have hw' : w ∉ T ⊓ LinearMap.ker p := fun e => hwp e.2
  have hsum : T ⊓ LinearMap.ker p ⊔ Submodule.span K {w} = T := by
    have hwT := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
    rw [sup_comm, inf_comm, ← sup_inf_assoc_of_le _ hwT,
      p.span_singleton_sup_ker_eq_top (show p w ≠ 0 from hwp), top_inf_eq]
  refine ⟨_, le_inf hl hk, inf_le_left, inf_le_right, ?_⟩
  rw [← Submodule.finrank_sup_span_singleton hw', hsum]

end Easy

lemma Ridge.easy (h : Ridge F B G H X Y x y d a b) (hm : DefOver F M)
    (hi : IsoPlane B M) (hd : finrank K M = d+1)
    {u : I → K} (hu : u ∈ G) (ho : Over F u) (hn : u ∉ H) (hq : B u u = 0) :
    Nonempty (Bridge F B G H X Y a) := by
  obtain ⟨v, hvo, hvG, T, hT, hiT, hCT, hTG, hdT⟩ := Easy.null_plane h hm hi hd hu ho hn hq
  let C := H ⊔ Submodule.span K {v}
  have hC : DefOver F C := h.hy.1.sup (DefOver.line hvo)
  have hdC : finrank K C = finrank K H + 1 :=
    Submodule.finrank_sup_span_singleton (show v ∉ H from fun e => hvG (h.hg e))
  have hvC : v ∈ C := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  obtain ⟨x₀, hx₀, hxG, -⟩ := h.gx.rep h.xdef
  obtain ⟨y₀, hy₀, hyH, -⟩ := h.hy.rep h.ydef
  -- If the fixed vector `v` killed `Y`, it would kill its entire hull, forcing `v ∈ G`.
  have hvy : B v y₀ ≠ 0 := by
    intro e
    apply hvG
    rw [← ann_ann h.nd h.sym G, ← h.yhull]
    change hull F Y ≤ LinearMap.ker (B v)
    have hl : DOver F (B v) := fun w hw => h.form _ _ hvo hw
    apply hull_le hl.ker
    rw [← h.hy.plus hy₀ hyH]
    exact sup_le (h.hg.trans (show G ≤ LinearMap.ker (B v) from hTG (hCT hvC)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
  let t := B v x₀ / B v y₀
  let z := x₀ - t • y₀
  have hker : C ≤ LinearMap.ker (B.flip z) := by
    refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · intro w hw
      change B w (x₀ - t • y₀) = 0
      rw [B.sub_right, B.smul_right, h.edge.swap h.sym _ (h.hy.2.1 hw) _ hx₀,
        h.iso _ (h.hy.2.1 hw) _ hy₀, mul_zero, sub_zero]
    · change B v (x₀ - t • y₀) = 0
      rw [B.sub_right, B.smul_right, show t * B v y₀ = B v x₀ from div_mul_cancel₀ _ hvy, sub_self]
  have := h.ha
  obtain ⟨A, hCA, hAT, hAz, hdA⟩ := Easy.hyperplane hC hT hCT (by omega) hker
  have hAG := hAT.trans hTG
  have hlow : Short F A (a-1) :=
    short_hyperplane h.big h.form h.sym h.nd hT hC hCA hAT hdA (by omega)
  refine ⟨⟨A, by omega, hlow, hiT.sub hAT, le_sup_left.trans hCA, hAG, ?_, ?_⟩⟩
  · exact fun he => hvy (mem_ann.mp (he (hCA hvC)) _ hy₀)
  · intro w hw
    change X ≤ LinearMap.ker (B w)
    rw [← h.gx.plus hx₀ hxG]
    have he : B w (x₀ - t • y₀) = 0 := hAz hw.1
    rw [B.sub_right, B.smul_right, mem_ann.mp hw.2 _ hy₀, mul_zero, sub_zero] at he
    exact sup_le (show G ≤ LinearMap.ker (B w) from hAG hw.1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr he)

end Erdos1083
