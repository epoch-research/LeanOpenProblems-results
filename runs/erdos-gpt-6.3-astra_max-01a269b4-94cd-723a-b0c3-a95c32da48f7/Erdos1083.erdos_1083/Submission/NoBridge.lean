import Submission.Bridge

/-! # Excluding a low-rank null bridge at a ridge -/
noncomputable section
namespace Erdos1083
open Module
variable {K I : Type} [Field K] [CharZero K] [Fintype I] {F : Subfield K}
    {B : LinearMap.BilinForm K (I → K)} {G H X Y : Plane I K} {x y : Finset K} {d a b : ℕ}

namespace NoBridge

omit [CharZero K] [Fintype I] in
private lemma normalized {A : Plane I K} (hd : DefOver F A) (hn : ¬A ≤ ann B Y) :
    ∃ v ∈ A, Over F v ∧ ∃ w ∈ Y, B v w = 1 := by
  have hex : ∃ v ∈ A, Over F v ∧ v ∉ ann B Y := by
    by_contra! h
    unfold DefOver at hd
    exact hn (hd.ge.trans (Submodule.span_le.mpr fun z hz => h z hz.1 hz.2))
  obtain ⟨v,hv,hvo,hn⟩ := hex
  rw [mem_ann] at hn
  push Not at hn
  obtain ⟨w,hw,hn⟩ := hn
  exact ⟨v,hv,hvo,_,Y.smul_mem (B v w)⁻¹ hw,by rw [B.smul_right, inv_mul_cancel₀ hn]⟩

omit [CharZero K] [Fintype I] in
private lemma same_line {S : Plane I K} {w z : I → K} (h : w - z ∈ S) :
    S ⊔ Submodule.span K {w} = S ⊔ Submodule.span K {z} := by
  have lift {p q : I → K} (hp : p - q ∈ S) :
      S ⊔ Submodule.span K {p} ≤ S ⊔ Submodule.span K {q} := by
    refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact Submodule.mem_sup.mpr ⟨_,hp,_,Submodule.mem_span_singleton_self q,sub_add_cancel ..⟩
  exact le_antisymm (lift h) (lift (by simpa using S.neg_mem h))

/-- Exchange the direction `v` in the bridge for the direction `u + q` in `Y`.
The component `u` in the bridge disappears modulo the common hyperplane,
except for its coefficient along `v`, which is determined by nullity. -/
private lemma exchange (h : Ridge F B G H X Y x y d a b) (g : Bridge F B G H X Y a)
    {E : Subfield K} (hFE : F ≤ E) (hA : DefOver E g.A) {u v q : I → K}
    (hu : u ∈ g.A) (hv : v ∈ g.A) (hw : u + q ∈ Y) (hvq : B v q = 1)
    (hvo : Over E v) (hqo : Over E q) :
    let T := g.A ⊓ ann B Y ⊔ Y
    IsoPlane B T ∧ finrank K T = finrank K g.A ∧ DefOver E T := by
  intro T
  let S := g.A ⊓ ann B Y
  have hvw : B v (u + q) = 1 := by rw [B.add_right, g.iso _ hv _ hu, zero_add, hvq]
  have hwA : u + q ∉ g.A := fun hz => one_ne_zero (hvw.symm.trans (g.iso _ hv _ hz))
  have hy := h.hy.plus hw (fun hz => hwA (g.le hz))
  have hHS : H ≤ S := le_inf g.le (h.hy.2.1.trans (show Y ≤ ann B Y from h.iso))
  have hT : T = S ⊔ Submodule.span K {u + q} := by
    change S ⊔ Y = _
    rw [← hy, ← sup_assoc, sup_eq_left.mpr hHS]
  have hS : S = g.A ⊓ LinearMap.ker (B.flip q) := by
    ext z
    rw [Submodule.mem_inf, Submodule.mem_inf]
    refine and_congr_right fun hz => ?_
    have hzH : H ≤ LinearMap.ker (B z) := fun _ h' => g.iso _ hz _ (g.le h')
    change Y ≤ LinearMap.ker (B z) ↔ B z q = 0
    rw [← hy, sup_le_iff, and_iff_right hzH, Submodule.span_singleton_le_iff_mem,
      LinearMap.mem_ker, B.add_right, g.iso _ hz _ hu, zero_add]
  have hi : IsoPlane B T := (g.iso.sub (show S ≤ g.A from inf_le_left)).sup h.sym h.iso
    (show S ≤ ann B Y from inf_le_right)
  refine ⟨hi,?_,?_⟩
  · have hvS : v ∉ S := fun hz => one_ne_zero (hvw.symm.trans (mem_ann.mp hz.2 _ hw))
    have hwS : u + q ∉ S := fun hz => hwA hz.1
    have he : S ⊔ Submodule.span K {v} = g.A := by
      have htop := (B.flip q).span_singleton_sup_ker_eq_top
        (show B v q ≠ 0 from hvq.trans_ne one_ne_zero)
      have hl := (Submodule.span_singleton_le_iff_mem _ _).mpr hv
      rw [hS, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ hl, htop, top_inf_eq]
    have hd := Submodule.finrank_sup_span_singleton hvS
    rw [he] at hd
    rw [hT, Submodule.finrank_sup_span_singleton hwS, hd]
  · let c := -B q q / 2
    have hc : B u q = c := by
      have h0 := h.iso _ hw _ hw
      rw [B.add_left, B.add_right, B.add_right, g.iso _ hu _ hu, h.sym.eq q u] at h0
      apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
      linear_combination h0
    have hdiff : u + q - (q + c • v) ∈ S := by
      rw [add_comm q, add_sub_add_right_eq_sub, hS]
      refine ⟨g.A.sub_mem hu (g.A.smul_mem _ hv), ?_⟩
      change B (u - c • v) q = 0
      rw [B.sub_left, B.smul_left, hvq, mul_one, hc, sub_self]
    have hq : DOver E (B.flip q) := fun z hz => h.form.mono hFE z q hz hqo
    have hco : c ∈ E := E.div_mem (E.neg_mem (hq q hqo)) (by simp)
    rw [hT, same_line hdiff, hS]
    exact (hA.inf hq.ker).sup (DefOver.line fun i =>
      E.add_mem (hqo i) (E.mul_mem hco (hvo i)))

/-- The complement of the bridge inside the annihilator of `G` has dimension
`b + 1`. Normalizing its vector saves one of these parameters. -/
private lemma short_plane (h : Ridge F B G H X Y x y d a b) (g : Bridge F B G H X Y a) :
    ∃ T : Plane I K, Y ≤ T ∧ T ≤ ann B X ∧ IsoPlane B T ∧
      finrank K T = finrank K H + a ∧ Short F T (a+b-1) := by
  classical
  obtain ⟨t,ht,hA⟩ := g.low
  obtain ⟨v,hv,hvo,w,hw,hvw⟩ := normalized hA g.meets
  let U := ann B G
  obtain ⟨C,hC,hAC⟩ := hA.compl
  let D := C ⊓ U
  have hD : DefOver (adj F t) D := hC.inf ((h.gx.1.ann h.form).mono (le_adj F t))
  have hsum : g.A ⊔ D = U := by
    dsimp only [D]
    rw [← sup_inf_assoc_of_le C (show g.A ≤ U from g.sub), hAC.sup_eq_top, top_inf_eq]
  have hdD : finrank K D = b + 1 := by
    have hd := g.A.finrank_sup_add_finrank_inf_eq D
    have hdis : Disjoint g.A D := hAC.disjoint.mono_right inf_le_left
    rw [hsum, hdis.eq_bot, finrank_bot, add_zero] at hd
    have hdU : finrank K U + finrank K G = Fintype.card I := ann_finrank h.nd G
    have := g.dim
    have := h.dim
    have := h.gdim
    have := h.hdim
    have := h.ad
    have := h.bd
    omega
  have hwU : w ∈ U := fun _ hz => h.edge.swap h.sym _ hw _ (h.gx.2.1 hz)
  obtain ⟨u,hu,q,hq,rfl⟩ := Submodule.mem_sup.mp (hsum.ge hwU)
  have hvq : B v q = 1 := by rwa [B.add_right, g.iso _ hv _ hu, zero_add] at hvw
  have hbig : Uncountable (adj F t) := by
    have := h.big
    exact (Subfield.inclusion (le_adj F t)).injective.uncountable
  have hr := rank_normal hbig hD hq (p := B v)
    (fun z hz => h.form.mono (le_adj F t) _ _ hvo hz) hvq
  have hE := le_adj (adj F t) (vals q)
  obtain ⟨hi,hdT,hdef⟩ := exchange h g ((le_adj F t).trans hE) (hA.mono hE)
    hu hv hw hvq (fun i => hE (hvo i)) (adj_mem q)
  refine ⟨g.A ⊓ ann B Y ⊔ Y, le_sup_right, sup_le g.edge (h.edge.swap h.sym),
    hi, hdT.trans g.dim, t ∪ vals q, ?_, ?_⟩
  · rw [rk_union]
    have := h.ha
    omega
  · rwa [adj_union]

/-- Pass the one-dimensional extension bound from chart entries to the
parameters of a label, using their minimality over the base field. -/
private lemma extension_bound {A : Plane I K} {t : Finset K} (hu : Uncountable F)
    (hc : Core F X G) (hs : ∀ E : Subfield K, F ≤ E → DefOver E X → ∀ z ∈ x, z ∈ E)
    (hA : DefOver (adj F t) A) (hl : X ≤ A) :
    rk (adj F t) x + finrank K G + 1 ≤ finrank K A := by
  have hu' : Uncountable (adj F t) := (Subfield.inclusion (le_adj F t)).injective.uncountable
  obtain ⟨p⟩ := exists_chart X (Fintype.card_fin _)
  have hp := rank_extension hu' hA (hc.1.mono (le_adj F t)) hc.2.1 hl hc.2.2.symm p
  have hx : rk (adj F t) x ≤ rk (adj F t) (entries p.vec) :=
    rk_le_adj (hs _ ((le_adj F t).trans (le_adj _ _)) (p.defined (adj F t)))
  omega

omit [CharZero K] in
/-- The upper bound on the rank of the triple is already attained by `x ∪ y`.
Thus `t` is algebraic over the pair and attains its own rank bound. -/
private lemma joint_conflict (h : Ridge F B G H X Y x y d a b) {t : Finset K}
    (ht : rk F t ≤ a+b-1) (hx : rk (adj F t) x ≤ b) (hy : rk (adj F t) y ≤ a-1) : False := by
  classical
  have pair (z : Finset K) : rk F z + rk (adj F z) t = rk F t + rk (adj F t) z := by
    rw [← rk_union, Finset.union_comm, rk_union]
  have := h.ha
  have := h.hb
  have htight : rk (adj F (x ∪ y)) t = 0 ∧ rk F t = a+b-1 := by
    have := h.joint
    have := pair (x ∪ y)
    have := rk_subadd (adj F t) x y
    omega
  apply h.ban.joint t (rk_zero.mp htight.1) (i := b-1) (j := a-1) (d := 1) Nat.one_pos (by omega)
  · have := pair x
    have := h.xrk
    omega
  · have := pair y
    have := h.yrk
    omega
  · rw [mul_one]; omega
  · rw [mul_one]; omega

end NoBridge

lemma Ridge.no_bridge (h : Ridge F B G H X Y x y d a b) (g : Bridge F B G H X Y a) : False := by
  obtain ⟨T,hYT,hTX,-,hdT,t,ht,hT⟩ := NoBridge.short_plane h g
  have hXT : X ≤ ann B T := (show Perp B T X from hTX).swap h.sym
  have hx := NoBridge.extension_bound h.big h.gx h.xsmall (hT.ann (h.form.mono (le_adj F t))) hXT
  have hy := NoBridge.extension_bound h.big h.hy h.ysmall hT hYT
  have := ann_finrank h.nd T
  have := h.dim
  have := h.hdim
  have := h.gdim
  have := h.ad
  have := h.bd
  exact NoBridge.joint_conflict h ht (by omega) (by omega)

end Erdos1083
