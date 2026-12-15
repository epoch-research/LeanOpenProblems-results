import Submission.Tilt
import Submission.ArrowRank
import Submission.Mixed
import Submission.Transverse

/-! # Excluding a pair of totally null labels -/
noncomputable section
namespace Erdos1083
open Module

variable {I K : Type} [Field K] [Fintype I]
    {F G : Subfield K} {B : LinearMap.BilinForm K (I → K)}
    {A H X Y M : Plane I K} {d a b : ℕ} {x y t : Finset K} {w : I → K}

open scoped Classical in
omit [Fintype I] in
lemma Pressure.gain (h : Pressure F x y a b)
    (ht : ∀ z ∈ t, z ∈ adj F (x ∪ y))
    (hi : rk (adj F x) t < b) (hj : rk (adj F y) t < a)
    (hr : rk (adj F x) t + rk (adj F y) t < rk F t) : False := by
  let c := rk F t - (rk (adj F x) t + rk (adj F y) t)
  have hc : 0 < c := Nat.sub_pos_of_lt hr
  apply h.joint t (fun z hz => le_acl _ (ht _ hz)) hc
    (Nat.add_sub_of_le hr.le).symm le_rfl le_rfl
  · have := Nat.mul_le_mul_left (rk (adj F x) t) hc
    have := Nat.mul_le_mul_right c hi
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_left (rk (adj F y) t) hc
    have := Nat.mul_le_mul_right c hj
    rw [Nat.succ_mul] at this
    omega

omit [Fintype I] in
lemma IsoPlane.sup (hs : B.IsSymm) (i : IsoPlane B X) (j : IsoPlane B Y)
    (h : Perp B X Y) : IsoPlane B (X ⊔ Y) := by
  change X ⊔ Y ≤ ann B (X ⊔ Y)
  rw [ann_sup]
  exact sup_le (le_inf i h) (le_inf (h.swap hs) j)

omit [Fintype I] in
lemma DefOver.line (h : Over F w) : DefOver F (Submodule.span K {w}) := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hy => hy.1) ?_
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self w,h⟩)

lemma Core.plus (h : Core F Y H) (hw : w ∈ Y) (hw' : w ∉ H) :
    H ⊔ Submodule.span K {w} = Y := by
  have e := Submodule.finrank_lt_finrank_of_lt (show H < H ⊔ Submodule.span K {w} from
    lt_of_le_not_ge le_sup_left (fun l => hw' (l (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self w)))))
  exact Submodule.eq_of_le_of_finrank_le (sup_le h.2.1 ((Submodule.span_singleton_le_iff_mem
    _ _).mpr hw)) (by have := h.2.2; omega)

/-- Use a fixed coordinate slice to remove a common null core. -/
lemma Core.slice (h : Core F Y H) (hl : H ≤ X) (hx : DefOver (adj F x) X) :
    ∃ A : Plane I K, DefOver (adj F x) A ∧ H ⊔ A = X ∧ Disjoint H A ∧
      finrank K H + finrank K A = finrank K X := by
  obtain ⟨D,hd,he⟩ := h.1.compl
  have hu : H ⊔ D ⊓ X = X := by rw [← sup_inf_assoc_of_le _ hl,he.sup_eq_top,top_inf_eq]
  have hi : Disjoint H (D ⊓ X) := he.disjoint.mono_right inf_le_left
  refine ⟨D ⊓ X,(hd.mono (le_adj F x)).inf hx,hu,hi,?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq H (D ⊓ X)
  rw [hu,hi.eq_bot,finrank_bot,add_zero] at eq
  exact eq.symm

lemma Core.rep (h : Core F Y H) (hy : DefOver (adj F y) Y) :
    ∃ w ∈ Y, w ∉ H ∧ Over (adj F y) w := by
  by_contra! he
  have hl : Y ≤ H := by
    unfold DefOver at hy
    exact hy.ge.trans (Submodule.span_le.mpr fun w hw => by_contra fun hk => he w hw.1 hk hw.2)
  have := Submodule.finrank_mono hl
  have := h.2.2
  omega

variable [CharZero K]

private lemma arrow_conflict (hF : Uncountable F) (hc : acl F = F)
    (hb : BOver F B) (hs : B.IsSymm)
    (hm : DefOver F M) (hi : IsoPlane B M) (hmd : finrank K M = d+1)
    {U : Plane I K} (hU : DefOver F U) (hMU : M ≤ U) (hwU : w ∈ U) (haU : A ≤ U)
    (hd : finrank K U = d+b+2) (ha : finrank K A + a = b+1)
    (hdef : DefOver (adj F x) A) (hia : IsoPlane B A)
    (hw : Over (adj F y) w) (hq : B w w = 0) (hperp : w ∈ ann B A)
    (hdj : Disjoint A M) (hw' : w ∉ A ⊔ M) (hno : w ∉ ann B.flip (hull F A))
    (ban : Pressure F x y a b) : False := by
  classical
  have : Uncountable K := F.subtype.injective.uncountable
  obtain ⟨c⟩ := exists_chart A (Fintype.card_fin _)
  obtain ⟨cm⟩ := exists_chart M (Fintype.card_fin _)
  let x' := entries c.vec
  let y' := vals w
  obtain ⟨G,hcG,hGF,hg,hbG,hM,heq⟩ := small_form_base hc hb (x' ∪ y') (entries cm.vec)
    (cm.def_entries.mp hm)
  have hmG := cm.def_entries.mpr hM
  have hno' : w ∉ ann B.flip (hull G A) := fun ho =>
    hno (ann_anti _ (hull_le ((hull_def G A).mono hGF) (le_hull G A)) ho)
  let L := AlgebraicClosure K
  obtain ⟨N,hAN,τ,hn,hMN,hwn,hτ,hne⟩ := tilt L hcG hg hbG hmG hdj hw' hno'
  obtain ⟨R,hr,hMR⟩ := hmG.compl
  obtain ⟨l,hl,hlN,hln⟩ := hn.dual hwn
  let u := (l w)⁻¹ • w
  have hu : Over (adj G y') u := fun i => (adj G y').mul_mem
    ((adj G y').inv_mem (hl.mono (le_adj G y') _ (adj_mem w))) (adj_mem w i)
  have huq : B u u = 0 := by simp [u,hq]
  have hlu : l u = 1 := by simp [u,hln]
  have huM : u - A.projection N hAN u ∉ M := by
    intro he
    apply hw'
    exact ((A ⊔ M : Plane I K).smul_mem_iff (inv_ne_zero hln)).mp
      (Submodule.mem_sup.mpr ⟨_,Submodule.projection_apply_mem hAN u,_,he,add_sub_cancel ..⟩)
  obtain ⟨e,he,heM,he'⟩ := hmG.dual huM
  have hdN := Submodule.finrank_add_eq_of_isCompl hAN
  have hdNU := N.finrank_sup_add_finrank_inf_eq U
  have ht : N ⊔ U = ⊤ := top_unique (hAN.symm.sup_eq_top.ge.trans (sup_le_sup_left haU _))
  rw [ht,finrank_top] at hdNU
  have hdN' : finrank K (N ⊓ U : Plane I K) = finrank K M + a := by omega
  obtain ⟨z,r,s,hp,ht,h1,h2⟩ := Arrow.packet hF hGF hs hbG hmG hi hr hMR.symm
    hn hMN (c.defined G) hAN hU hMU (U.smul_mem _ hwU) haU hdN' ha hu huq ((ann B A).smul_mem _ hperp) hia hl hlN hlu he heM he'
  have hτu : τ ∘ u = τ ((l w)⁻¹) • (τ ∘ w) := by funext i; simp [u]
  have h3 := hp.gain hcG hg hbG (hr.proj hmG hMR.symm) he
    ((c.defined G).proj (hn.mono (le_adj G x')) hAN) hu hτ (by
      rw [hτu,map_smul,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_ne_zero ((map_ne_zero τ).mpr (inv_ne_zero hln))
        (mul_ne_zero ((map_ne_zero τ).mpr (inv_ne_zero hln)) hne))
  have hX : adj F x' ≤ adj F x := adj_le (le_adj F _) (c.def_entries.mp hdef)
  have hY : adj F y' ≤ adj F y := adj_le (le_adj F _) (by
    intro z hz; obtain ⟨i,rfl⟩ := (mem_vals w z).mp hz; exact hw i)
  have hXY : adj G (x' ∪ y') ≤ adj F (x ∪ y) := by
    apply adj_le (hGF.trans (le_adj F _))
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact adj_mono le_rfl (Finset.subset_union_left ..) (hX (mem_adj hv))
    · exact adj_mono le_rfl (Finset.subset_union_right ..) (hY (mem_adj hv))
  apply ban.gain (fun w hw => hXY (ht w hw)) ((rk_anti hX _).trans_lt h1)
    ((rk_anti hY _).trans_lt h2)
  rw [rk_base_change hGF heq.symm (fun v hv => le_acl _ (ht v hv))]
  exact (Nat.add_le_add (rk_anti ((adj_mono hGF (Finset.Subset.refl x')).trans hX) _)
    (rk_anti ((adj_mono hGF (Finset.Subset.refl y')).trans hY) _)).trans_lt h3

lemma Trial.null_conflict (h : Trial F B X Y x y d a b) (hM : DefOver F M)
    (hiM : IsoPlane B M) (hdM : finrank K M = d+1) (hne : ¬Y ≤ X)
    (n : Narrow F B X Y a b) (iX : IsoPlane B X) : False := by
  obtain ⟨H,cH,hHX⟩ := n.common
  obtain ⟨A,hA,hAX,hHA,hdA⟩ := cH.slice hHX h.xdef
  obtain ⟨w,hw,hwH,how⟩ := cH.rep h.ydef
  have hAX' : A ≤ X := le_sup_right.trans hAX.le
  have hwX : w ∉ X := fun he => hne ((cH.plus hw hwH).ge.trans
    (sup_le hHX ((Submodule.span_singleton_le_iff_mem _ _).mpr he)))
  have hHy := cH.2.2.trans (h.right.null n.null)
  have hX := h.left.null iX
  have had := h.ad
  have hbd := h.bd
  obtain ⟨P,hP,hiP,hdP,he⟩ := transverse_max h.dim h.nd h.sym h.form hM hiM hdM cH.1
    (iX.sup h.sym n.null h.edge) (hHX.trans le_sup_left) (by omega)
  have hhP : H ≤ P := he.ge.trans inf_le_left
  have hdU := ann_finrank h.nd H
  have hD := h.dim
  apply arrow_conflict h.big h.closed h.form h.sym hP hiP hdP (cH.1.ann h.form)
    (fun _ hz _ hv => hiP _ hz _ (hhP hv)) (fun _ hv => n.null _ hw _ (cH.2.1 hv)) (h.edge.sub hAX' cH.2.1)
    (by omega) (by omega) hA
    (iX.sub hAX') how (n.null _ hw _ hw) ((h.edge.swap h.sym).sub le_rfl hAX' _ hw) _ _ _ h.ban
  · apply Submodule.disjoint_def.mpr
    intro z hz hz'
    have hm : z ∈ H := he.le ⟨hz',Submodule.mem_sup_left (hAX' hz)⟩
    exact Submodule.disjoint_def.mp hHA _ hm hz
  · intro hh
    obtain ⟨v,hv,z,hz,e⟩ := Submodule.mem_sup.mp hh
    have hz' : z ∈ X ⊔ Y := by
      rw [eq_sub_of_add_eq' e]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hw) (Submodule.mem_sup_left (hAX' hv))
    exact hwX (e ▸ X.add_mem (hAX' hv) (hHX (he.le ⟨hz,hz'⟩)))
  · intro bad
    have hp : Perp B (hull F A) H := hull_le (cH.1.ann h.form) (h.edge.sub hAX' cH.2.1)
    have hp' : Perp B (hull F A) Y := by
      intro z hz
      change Y ≤ LinearMap.ker (B z)
      rw [← cH.plus hw hwH]
      exact sup_le (hp z hz) ((Submodule.span_singleton_le_iff_mem _ _).mpr (bad _ hz))
    have hpx : Perp B (hull F X) Y := by
      have hl : hull F X ≤ H ⊔ hull F A := hull_le (cH.1.sup (hull_def F A))
        (hAX.ge.trans (sup_le_sup_left (le_hull F A) H))
      exact hl.trans (show H ⊔ hull F A ≤ ann B Y from sup_le (h.edge.sub hHX le_rfl) hp')
    have hl : Perp B (hull F Y) (hull F X) := hull_le ((hull_def F X).ann h.form) (hpx.swap h.sym)
    exact h.no (hl.swap h.sym)

end Erdos1083
