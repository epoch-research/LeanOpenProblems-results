import Submission.Easy
import Submission.NoBridge

/-! # Definiteness of the ridge core and the signature of its orthogonal complement -/

noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] {F : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {G H X Y M W : Plane I K} {x y : Finset K} {d a b : ℕ}

namespace Hard

variable {C : Plane I K} {u v : I → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma complement (hh : DefOver F H) (hg : DefOver F G) (hle : H ≤ G) :
    ∃ C : Plane I K, DefOver F C ∧ Disjoint H C ∧ H ⊔ C = G := by
  obtain ⟨D, hD, hc⟩ := hh.compl
  refine ⟨D ⊓ G, hD.inf hg, hc.disjoint.mono_right inf_le_left, ?_⟩
  rw [← sup_inf_assoc_of_le _ hle, hc.sup_eq_top, top_inf_eq]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] in
private lemma over_nonzero (hc : DefOver F C) (hne : C ≠ ⊥) :
    ∃ u ∈ C, Over F u ∧ u ≠ 0 := by
  by_contra! h
  unfold DefOver at hc
  exact hne (bot_unique (hc.ge.trans (Submodule.span_le.mpr fun v hv => h v hv.1 hv.2)))

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] in
private lemma q_add (hs : B.IsSymm) (huv : B u v = 0) :
    B (u + v) (u + v) = B u u + B v v := by
  rw [B.add_left, B.add_right, B.add_right, hs.eq v u, huv, add_zero, zero_add]

omit [LinearOrder K] [IsStrictOrderedRing K] [Fintype I] in
private lemma q_add_smul (hs : B.IsSymm) (huv : B u v = 0) (t : K) :
    B (v + t • u) (v + t • u) = B v v + t^2 * B u u := by
  have h : B v (t • u) = 0 := by rw [B.smul_right, hs.eq v u, huv, mul_zero]
  rw [q_add hs h, B.smul_left, B.smul_right, sq, mul_assoc]

omit [Fintype I] in
/-- Opposite signs on two fixed orthogonal lines would give a fixed null line. -/
private lemma orthogonal_pos (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm)
    (hn : ∀ v ∈ C, Over F v → v ≠ 0 → B v v ≠ 0)
    (hu : u ∈ C) (huo : Over F u) (hu0 : u ≠ 0)
    (hv : v ∈ C) (hvo : Over F v) (hv0 : v ≠ 0) (huv : B u v = 0) :
    0 < B u u * B v v := by
  by_contra! h
  have hou := hb _ _ huo huo
  obtain ⟨r, hr, hr2⟩ := hF.rootF _ (F.neg_mem (F.mul_mem hou (hb _ _ hvo hvo)))
    (neg_nonneg.mpr h)
  refine hn (B u u • v + r • u) (C.add_mem (C.smul_mem _ hv) (C.smul_mem _ hu))
    (fun i => F.add_mem (F.mul_mem hou (hvo i)) (F.mul_mem hr (huo i))) ?_ ?_
  · intro he
    have e := congrArg (B v) he
    rw [B.add_right, B.smul_right, B.smul_right, hs.eq v u, huv, mul_zero, add_zero,
      map_zero] at e
    exact mul_ne_zero (hn _ hu huo hu0) (hn _ hv hvo hv0) e
  · have hperp : B u (B u u • v) = 0 := by rw [B.smul_right, huv, mul_zero]
    rw [q_add_smul hs hperp, B.smul_left, B.smul_right, hr2]
    ring

omit [Fintype I] in
/-- Extend strict positivity of `s * B` from the orthogonal residual and the pivot. -/
private lemma lift_sign (hs : B.IsSymm) {s : K} (hu : u ∈ C) (hp : 0 < s * B u u)
    (hres : ∀ v ∈ C ⊓ LinearMap.ker (B u), v ≠ 0 → 0 < s * B v v) :
    ∀ v ∈ C, v ≠ 0 → 0 < s * B v v := by
  intro v hv hv0
  have huq := (mul_ne_zero_iff.mp hp.ne').2
  let t := B u v / B u u
  let w := v - t • u
  have hw : w ∈ C ⊓ LinearMap.ker (B u) := by
    refine ⟨C.sub_mem hv (C.smul_mem _ hu), LinearMap.mem_ker.mpr ?_⟩
    rw [show w = v - t • u from rfl, B.sub_right, B.smul_right,
      show t * B u u = B u v from div_mul_cancel₀ _ huq, sub_self]
  have he : w + t • u = v := sub_add_cancel ..
  rw [← he, q_add_smul hs (show B u w = 0 from hw.2), mul_add, mul_left_comm s (t^2)]
  by_cases hw0 : w = 0
  · have ht : t ≠ 0 := by
      intro ht
      apply hv0
      rw [← he, hw0, ht, zero_smul, zero_add]
    simp only [hw0, map_zero, mul_zero, zero_add]
    exact mul_pos (sq_pos_of_ne_zero ht) hp
  · exact add_pos_of_pos_of_nonneg (hres w hw hw0) (mul_nonneg (sq_nonneg _) hp.le)

/-- A strict sign condition on the `F`-points of a fixed plane persists over `K`.
At each step the pivot and its orthogonal residual are defined over `F`. -/
private lemma sign_of_over (hb : BOver F B) (hs : B.IsSymm) {s : K} (hc : DefOver F C)
    (hp : ∀ v ∈ C, Over F v → v ≠ 0 → 0 < s * B v v) :
    ∀ v ∈ C, v ≠ 0 → 0 < s * B v v := by
  induction hd : finrank K C using Nat.strong_induction_on generalizing C with
  | h n ih =>
    intro v hv hv0
    obtain ⟨u, hu, ho, hu0⟩ := over_nonzero hc ((Submodule.ne_bot_iff C).mpr ⟨v, hv, hv0⟩)
    have hup := hp _ hu ho hu0
    have huq := (mul_ne_zero_iff.mp hup.ne').2
    have hk : DOver F (B u) := fun w hw => hb _ _ ho hw
    have hlt : C ⊓ LinearMap.ker (B u) < C :=
      lt_of_le_not_ge inf_le_left (fun he => huq (he hu).2)
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hd] at hdim
    refine lift_sign hs hu hup ?_ v hv hv0
    exact ih _ hdim (hc.inf hk.ker) (fun w hw => hp w hw.1) rfl

/-- Anisotropy on the fixed vectors forces definiteness, up to a common factor. -/
private lemma signed (hF : Euclid F) (hb : BOver F B) (hs : B.IsSymm) (hc : DefOver F C)
    (hn : ∀ v ∈ C, Over F v → v ≠ 0 → B v v ≠ 0) :
    ∃ s : K, ∀ v ∈ C, v ≠ 0 → 0 < s * B v v := by
  by_cases hbot : C = ⊥
  · exact ⟨1, fun _ hv hv0 => (hv0 ((Submodule.eq_bot_iff C).mp hbot _ hv)).elim⟩
  obtain ⟨u, hu, ho, hu0⟩ := over_nonzero hc hbot
  have hk : DOver F (B u) := fun w hw => hb _ _ ho hw
  refine ⟨B u u, lift_sign hs hu (mul_self_pos.mpr (hn _ hu ho hu0))
    (sign_of_over hb hs (hc.inf hk.ker) ?_)⟩
  intro v hv hvo hv0
  exact orthogonal_pos hF hb hs hn hu ho hu0 hv.1 hvo hv0 hv.2

/-- There is a single strict sign away from `H`, even on the `K`-points of `G`. -/
private lemma definite (h : Ridge F B G H X Y x y d a b) (hF : Euclid F) (hm : DefOver F M)
    (hi : IsoPlane B M) (hd : finrank K M = d+1) :
    ∃ s : K, ∀ v ∈ G, v ∉ H → 0 < s * B v v := by
  obtain ⟨C, hc, hdis, he⟩ := complement h.hy.1 h.gx.1 h.hg
  have hl : C ≤ G := le_sup_right.trans he.le
  have hn : ∀ v ∈ C, Over F v → v ≠ 0 → B v v ≠ 0 := by
    intro v hv ho hv0 hq
    have hnH : v ∉ H := fun hh => hv0 (Submodule.disjoint_def.mp hdis _ hh hv)
    exact h.no_bridge (h.easy hm hi hd (hl hv) ho hnH hq).some
  obtain ⟨s, hs⟩ := signed hF h.form h.sym hc hn
  refine ⟨s, ?_⟩
  intro v hv hvH
  obtain ⟨r, hr, c, hc', rfl⟩ := Submodule.mem_sup.mp (he.ge hv)
  have hperp : Perp B H G := (h.edge.swap h.sym).sub h.hy.2.1 h.gx.2.1
  rw [q_add h.sym (hperp _ hr _ (hl hc')), hperp _ hr _ (h.hg hr), zero_add]
  exact hs c hc' (fun e => hvH (by rw [e, add_zero]; exact hr))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma rank_sup (hd : Disjoint G W) :
    finrank K (G ⊔ W : Plane I K) = finrank K G + finrank K W := by
  have he := G.finrank_sup_add_finrank_inf_eq W
  rw [hd.eq_bot, finrank_bot, add_zero] at he
  exact he

/-- Once the radical is exactly `H`, a complement to it in `ann B G` is
nondegenerate and also complements `G` in `ann B H`. -/
private lemma residual (h : Ridge F B G H X Y x y d a b) {s : K}
    (hs : ∀ v ∈ G, v ∉ H → 0 < s * B v v) :
    ∃ W : Plane I K, DefOver F W ∧ Disjoint H W ∧ H ⊔ W = ann B G ∧
      Disjoint G W ∧ G ⊔ W = ann B H ∧ W ⊓ ann B W = ⊥ := by
  have hhG : H ≤ ann B G := (h.edge.swap h.sym).sub h.hy.2.1 h.gx.2.1
  have hrad : G ⊓ ann B G = H := by
    refine le_antisymm ?_ (le_inf h.hg hhG)
    intro v hv
    by_contra hvH
    exact (mul_ne_zero_iff.mp (hs v hv.1 hvH).ne').2 (mem_ann.mp hv.2 _ hv.1)
  obtain ⟨W, hw, hHW, hh⟩ := complement h.hy.1 (h.gx.1.ann h.form) hhG
  have hwG : W ≤ ann B G := le_sup_right.trans hh.le
  have hwH : W ≤ ann B H := hwG.trans (ann_anti _ h.hg)
  have hGW : Disjoint G W := Submodule.disjoint_def.mpr fun v hvG hvW =>
    Submodule.disjoint_def.mp hHW v (hrad.le ⟨hvG, hwG hvW⟩) hvW
  refine ⟨W, hw, hHW, hh, hGW, ?_, ?_⟩
  · have hgH : G ≤ ann B H := h.edge.sub h.gx.2.1 h.hy.2.1
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hgH hwH)
    have hdim := rank_sup hHW
    rw [hh] at hdim
    rw [rank_sup hGW]
    have := ann_finrank h.nd G
    have := ann_finrank h.nd H
    omega
  · have hl : W ⊓ ann B W ≤ G := by
      rw [← ann_ann h.nd h.sym G, ← hh, ann_sup]
      exact inf_le_inf hwH le_rfl
    exact bot_unique ((le_inf hl inf_le_left).trans hGW.eq_bot.le)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The null vectors span `X`, and cannot all belong to `H + K z`.
A null vector outside that space relates the signs on `G` and on `z`. -/
private lemma null_witness (h : Ridge F B G H X Y x y d a b) {z : I → K}
    (hz : z ∈ X) (hn : z ∉ G) (hp : z ∈ ann B G) :
    ∃ g ∈ G, g ∉ H ∧ ∃ t : K, B g g = t^2 * (-B z z) := by
  have hnot : ¬X ≤ H ⊔ Submodule.span K {z} := by
    intro he
    have hdim := Submodule.finrank_mono he
    rw [Submodule.finrank_sup_span_singleton (show z ∉ H from fun hzH => hn (h.hg hzH))] at hdim
    rw [← h.gx.2.2, h.gdim, h.hdim] at hdim
    have := h.ab
    have := h.bd
    omega
  obtain ⟨v, hv, hq, hv'⟩ : ∃ v ∈ X, B v v = 0 ∧ v ∉ H ⊔ Submodule.span K {z} := by
    by_contra! he
    apply hnot
    rw [← h.left.span]
    exact Submodule.span_le.mpr fun v hv => he v hv.1 hv.2
  obtain ⟨g, hg, w, hw, rfl⟩ := Submodule.mem_sup.mp ((h.gx.plus hz hn).ge hv)
  have hgH : g ∉ H := fun hh => hv' (Submodule.mem_sup.mpr ⟨g, hh, w, hw, rfl⟩)
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [q_add_smul h.sym (mem_ann.mp hp _ hg)] at hq
  refine ⟨g, hg, hgH, t, ?_⟩
  rwa [mul_neg, ← sub_eq_zero, sub_neg_eq_add]

/-- A negative transverse vector determines the sign of `G` modulo `H`. -/
private lemma positive (h : Ridge F B G H X Y x y d a b) {s : K}
    (hs : ∀ v ∈ G, v ∉ H → 0 < s * B v v) {z : I → K}
    (hz : z ∈ X) (hp : z ∈ ann B G) (hzq : B z z < 0) :
    ∀ v ∈ G, v ∉ H → 0 < B v v := by
  have hzG : z ∉ G := fun he => hzq.ne (mem_ann.mp hp _ he)
  obtain ⟨g, hg, hgH, t, he⟩ := null_witness h hz hzG hp
  have hnn : 0 ≤ B g g := by
    rw [he]
    exact mul_nonneg (sq_nonneg _) (neg_nonneg.mpr hzq.le)
  have hspos := pos_of_mul_pos_left (hs g hg hgH) hnn
  exact fun v hv hn => pos_of_mul_pos_right (hs v hv hn) hspos.le

/-- Adjoining a positive subspace of the residual adds no null vectors. -/
private lemma meet_pos (h : Ridge F B G H X Y x y d a b)
    (hg : ∀ v ∈ G, v ∉ H → 0 < B v v) {P L : Plane I K} (hi : IsoPlane B L)
    (hpg : P ≤ ann B G) (hp : ∀ v ∈ P, v ≠ 0 → 0 < B v v) :
    (G ⊔ P) ⊓ L ≤ H := by
  intro v hv
  obtain ⟨hA, hL⟩ := hv
  obtain ⟨g, hgm, p, hpm, rfl⟩ := Submodule.mem_sup.mp hA
  have hn := hi _ hL _ hL
  by_cases h0 : p = 0
  · rw [h0, add_zero] at hn ⊢
    exact by_contra fun hh => (hg _ hgm hh).ne' hn
  have hnn : 0 ≤ B g g := by
    by_cases hh : g ∈ H
    · exact (h.edge _ (h.gx.2.1 hgm) _ (h.hy.2.1 hh)).ge
    exact (hg _ hgm hh).le
  have hgp : B g p = 0 := (h.sym.eq _ _).trans (mem_ann.mp (hpg hpm) _ hgm)
  rw [q_add h.sym hgp] at hn
  exact False.elim ((add_pos_of_nonneg_of_pos hnn (hp p hpm h0)).ne' hn)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Count against a maximal null plane `L` through `H`, inside `ann B H`.
This gives both index bounds without passing to a quotient. -/
private lemma rank_bound (h : Ridge F B G H X Y x y d a b) {L A : Plane I K}
    (hi : IsoPlane B L) (hd : finrank K L = d+1) (hh : H ≤ L) (ha : A ≤ ann B H) :
    finrank K A + finrank K H ≤ d+1 + finrank K (A ⊓ L : Plane I K) := by
  have hl : L ≤ ann B H := fun _ hv _ hw => hi _ hv _ (hh hw)
  have hsup := Submodule.finrank_mono (sup_le ha hl)
  have hr := A.finrank_sup_add_finrank_inf_eq L
  have hc := ann_finrank h.nd H
  rw [h.dim] at hc
  omega

end Hard

/-- Pick a sign to make G positive and choose the residual W. -/
lemma Ridge.hard (h : Ridge F B G H X Y x y d a b) (hF : Euclid F) (hm : DefOver F M)
    (hi : IsoPlane B M) (hd : finrank K M = d+1) :
    ∃ W : Plane I K, DefOver F W ∧ Disjoint H W ∧ H ⊔ W = ann B G ∧
      Disjoint G W ∧ G ⊔ W = ann B H ∧ W ⊓ ann B W = ⊥ ∧
      (∃ z ∈ X ⊓ W, B z z ≠ 0) := by
  obtain ⟨s, hs⟩ := Hard.definite h hF hm hi hd
  obtain ⟨W, hw, hHW, hh, hGW, hg, hnd⟩ := Hard.residual h hs
  refine ⟨W, hw, hHW, hh, hGW, hg, hnd, ?_⟩
  obtain ⟨u, hu, huG, -⟩ := h.gx.rep h.xdef
  have huH : u ∈ ann B H := h.edge.sub le_rfl h.hy.2.1 u hu
  obtain ⟨v, hv, z, hzW, rfl⟩ := Submodule.mem_sup.mp (hg.ge huH)
  have hzX : z ∈ X := by
    simpa only [add_sub_cancel_left] using X.sub_mem hu (h.gx.2.1 hv)
  have hzG : z ∉ G := fun he => huG (G.add_mem hv he)
  have hwG : W ≤ ann B G := le_sup_right.trans hh.le
  obtain ⟨g, hgm, hgn, t, he⟩ := Hard.null_witness h hzX hzG (hwG hzW)
  refine ⟨z, ⟨hzX, hzW⟩, ?_⟩
  intro hq
  exact (mul_ne_zero_iff.mp (hs g hgm hgn).ne').2 (by rw [he, hq, neg_zero, mul_zero])

/-- The sign fixes the signature. -/
lemma Ridge.bright (h : Ridge F B G H X Y x y d a b) (hF : Euclid F) (hm : DefOver F M)
    (hi : IsoPlane B M) (hd : finrank K M = d+1)
    (hHW : Disjoint H W) (hh : H ⊔ W = ann B G) (hGW : Disjoint G W) (hg : G ⊔ W = ann B H)
    {z : I → K} (hz : z ∈ X ⊓ W) (hzq : B z z < 0) :
    Bright B W a (b+1-a) := by
  have hwG : W ≤ ann B G := le_sup_right.trans hh.le
  have hwH : W ≤ ann B H := le_sup_right.trans hg.le
  obtain ⟨s, hs⟩ := Hard.definite h hF hm hi hd
  have hgpos := Hard.positive h hs hz.1 (hwG hz.2) hzq
  obtain ⟨L, -, hiL, hdL, hHL⟩ := max_through h.dim h.nd h.sym h.form hm hi hd
    h.hy.1 (h.iso.sub h.hy.2.1)
  refine ⟨?_, ?_, ?_⟩
  · have hr := ann_finrank h.nd G
    rw [← hh, Hard.rank_sup hHW, h.gdim, h.hdim, h.dim] at hr
    have := h.ab
    have := h.ad
    have := h.bd
    omega
  · intro P hPW hp
    have hA : G ⊔ P ≤ ann B H := (sup_le_sup_left hPW G).trans hg.le
    have hr := Hard.rank_bound h hiL hdL hHL hA
    rw [Hard.rank_sup (hGW.mono_right hPW), h.gdim] at hr
    have hl := Submodule.finrank_mono (Hard.meet_pos h hgpos hiL (hPW.trans hwG) hp)
    have := h.ad
    omega
  · intro P hPW hp
    have hdis : Disjoint P L := by
      refine Submodule.disjoint_def.mpr ?_
      intro v hv hl
      exact by_contra fun hn => (hp v hv hn).ne (hiL v hl v hl)
    have hr := Hard.rank_bound h hiL hdL hHL (hPW.trans hwH)
    rw [hdis.eq_bot, finrank_bot, h.hdim] at hr
    have := h.ab
    have := h.bd
    omega

end Erdos1083
