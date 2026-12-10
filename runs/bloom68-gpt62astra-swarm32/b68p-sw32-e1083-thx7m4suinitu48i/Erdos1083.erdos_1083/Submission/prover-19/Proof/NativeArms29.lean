import Submission.Proof.NativeOffer29
import Submission.Proof.Work.SecondaryExit29
import Submission.Proof.Work.NativeFive7

/-! .                                                     

                                                                                          
                                                                                        
                                                                                      
-/

noncomputable section
namespace Erdos1083.NativeArms29
open Finset PolarClaims5 PolarForest32 SplitRoot32 SplitEndpoint32 SceneCover29
open PositiveScreenFold11 NativeScreen29 PrimarySite7
open scoped Classical

variable {d e f L δ θ D F out N r fmt : ℕ} {ε A G P : ℝ} {i : SplitInput RealCanon d e f L}
    {X Y : Finset (Space i.A.V)} {I J : Type*}
    {S : Set (SplitEndpoint32.Pt (width d (e+δ)))} {V : Set (SplitEndpoint32.Pt (width d (f+θ)))}
    {T : Charts i X Y δ θ} {E : Finset (Space i.A.V × Space i.A.V)}
    {R : Cover (RingHom.id ℝ) S I} {B : Cover (RingHom.id ℝ) V J}
    {C : Scene T E R B D F} {ij : I × J}
local notation "Fam" => splitFamily RealCanon d e f L
local notation "pc" => price (d-e) (d-f) i.R

private theorem format_le {n D F : ℕ} {V : Set (SplitEndpoint32.Pt n)}
    (h : RQE.HasFormat (RingHom.id ℝ) V D) (ht : D ≤ F) : RQE.HasFormat (RingHom.id ℝ) V F := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,hT.card_le.trans ht, fun p hp => (hT.degree_le p hp).trans ht,hT.controls⟩

theorem widen_mask {r out q : ℕ} {E : Finset ((Fam).Pair i)} (h : NativeRaw11.Mask d e f L r out i E) (hfmt : out ≤ q) :
    NativeRaw11.Mask d e f L r q i E := by
  obtain ⟨b⟩ := h
  exact ⟨{b with red_fmt := format_le b.red_fmt hfmt, blue_fmt := format_le b.blue_fmt hfmt}⟩

theorem rank_sum (c : NativeScreen29.Cell C ij) (hr : RealRank.dim S + RealRank.dim V ≤ r) : c.red.h + c.blue.h ≤ r := by
  rw [← c.red.dim_U, ← c.blue.dim_U]
  exact (Nat.add_le_add (Finset.sup_mono (f := Finset.card) (RealRank.active_mono (R.sub _ c.slots.1)))
    (Finset.sup_mono (f := Finset.card) (RealRank.active_mono (B.sub _ c.slots.2)))).trans hr

/-- .                                                                                      
                                                                                          
                                                                                         -/
theorem high (c : NativeScreen29.Cell C ij) (H : SourceMask Fam) (he : 0<e) (hA : 0≤A)
    (pr : PrimaryRule (max D F) d e f L ε A) (five : f=0 → RankFiveRule1.Rule F d e ε G)
    (sec : f=0 → SecondaryExit29.Rule d e L F out ε P) (hw : out ≤ fmt)
    (clean : SecondaryExit29.Clean c.blue.U) (hr : RealRank.dim S + RealRank.dim V ≤ r) :
    Nonempty (Exit (Prior (NativeRaw11.Mask d e f L) H r) ε i fmt 0 (max A G) c.mask.highCol.card) ∧
    Nonempty (Exit (Prior (NativeRaw11.Mask d e f L) H r) ε i fmt 1 (max (max A G) P) c.mask.highRow.card) := by
  have ⟨hx,hy⟩ := NativeFive7.pay c he hA pr five
  refine ⟨⟨Exit.bill hx⟩,?_⟩
  rcases hy with h | ⟨rfl,rfl,rfl,hy,hx,hit⟩
  · exact ⟨(Exit.bill h).mono (by omega) (le_max_left ..) le_rfl⟩
  · let s := (d-e)+d
    have hcap : 2*s-1 ≤ r := by
      have ht := rank_sum c hr
      simp only [orderSum,Nat.sub_zero] at hx hy
      have := C.he
      dsimp [s]; omega
    have sub : c.mask.highRow ⊆ c.mask.E := filter_subset ..
    have hdim : RealRank.dim c.blue.U = s-1 := by
      rw [c.blue.dim_U]
      simpa only [orderSum,Nat.sub_zero] using hy
    have hb := sec rfl r i X Y T c.blue.U c.mask.highRow hcap (sub.trans c.eligible) (sub.trans c.ends)
      c.blue_subRoot c.formats.2 clean hdim (fun z hz => (c.highRow hz).2.2.2.2.1) (fun z hz => by
        have h := (hit z hz).dim_le
        simp only [orderSum,Nat.sub_zero] at h
        exact h)
    obtain ⟨Z,hsub,pay,low⟩ := hb
    have pay' : (c.mask.highRow.card : ℝ) ≤ P * price (d-e) (d-0) i.R ε + Z.card := by simpa only [Nat.sub_zero] using pay
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · have h0 : (c.mask.highRow.card : ℝ) ≤ P * price (d-e) (d-0) i.R ε := by simpa only [card_empty,Nat.cast_zero,add_zero] using pay'
      exact ⟨(Exit.bill h0).mono (by omega) (le_max_right ..) le_rfl⟩
    · obtain ⟨t,ht,hn⟩ := low hZ
      let l : Exit (Prior (NativeRaw11.Mask d e 0 L) H r) ε i fmt 1 P c.mask.highRow.card := {
        count := 1, bound := le_rfl, chunk := fun _ => Z, sub := fun _ => hsub.trans (sub.trans c.eligible)
        route := fun _ => prior_rank ht (widen_mask hn hw), cover := by simpa using pay' }
      exact ⟨l.mono le_rfl (le_max_right ..) le_rfl⟩

end Erdos1083.NativeArms29
end
