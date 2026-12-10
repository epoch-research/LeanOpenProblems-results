import Submission.Proof.Coherent128Restriction
import Submission.Proof.Coherent128Schedule

/-! # An initial chart and restricted-target deletion on that very chart -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126 LinePack125
open scoped Classical Topology
noncomputable section

/-- The initial line support need not have positive density in prime units. -/
def Seed (K C : ℝ) (z : Square) (f : ℚ) : Prop := boxed z.N f ∧
  ∃ (P : ℕ) (E : Finset ℕ), (z.N:ℝ)^v₀≤P ∧ 2*(P:ℝ)≤(z.N:ℝ)^w₀ ∧
    P*exp (-C*scaleLoss z.L) ≤ E.card ∧ ∀ p ∈ E, P≤p ∧ p<2*P ∧ SharpRow z.x z.n z.a K p ∧ Hit z f p

/-- One choice on all large full squares. In particular it does not depend
on any later target exponent, outer band, or defect tolerance. -/
theorem seed_chart : ∃ (F : Square → ℚ) (K C : ℝ), 0<K ∧ 0<C ∧ ∀ᶠ z in large, Seed K C z (F z) := by
  obtain ⟨ηp,bank⟩ := band_supply (show 0<v₀ by norm_num [v₀]) (show v₀<w₀ by norm_num [v₀,w₀])
  obtain ⟨K,kp,M,mp,run⟩ := dense_at_prefix (show (1:ℝ)/3<v₀ by norm_num [v₀]) (show v₀<w₀ by norm_num [v₀,w₀])
    (show w₀<1/2 by norm_num [w₀]) ηp (show (0:ℝ)<3/5 by norm_num)
  obtain ⟨C,cp,focus⟩ := run M le_rfl
  have start : ∀ᶠ z in large, ∃ f, Seed K C z f := by
    filter_upwards [side_grows.eventually bank,focus,log_grows.eventually (target_bank mp)] with z owner choose targ
    obtain ⟨P,O,lo,hi,_,sharp,f,_,E,_,b,sub,count,hit,_⟩ := choose _ _ Subset.rfl owner Subset.rfl targ.1
    refine ⟨f,b,P,E,lo,hi,count,?_⟩
    intro p hp; obtain ⟨l,u,row⟩ := sharp p (sub hp); exact ⟨l,u,row,hit p hp⟩
  let F (z : Square) := if h : ∃ f, Seed K C z f then h.choose else 0
  refine ⟨F,K,C,kp,cp,?_⟩; filter_upwards [start] with z hz
  simpa only [F,dif_pos hz] using hz.choose_spec

/-- Consequence A on complete dyads. The rerun uses exactly the mismatches
as targets and exactly the old matched support as its owner cohort. -/
theorem seed_deletion {K C ε : ℝ} (kp : 0≤K) (cp : 0≤C) (ep : 0<ε) : ∃ M₀ > (0:ℝ), ∀ M ≥ M₀,
    ∀ᶠ z in large, ∀ f : ℚ, Seed K C z f → recip (bad z f (fullBank z.L M (2*M))) < ε := by
  obtain ⟨M₀,mp,test⟩ := restricted_at_prefix kp ep
  refine ⟨M₀,mp,?_⟩; intro M hm
  have vp : 0<v₀ := by norm_num [v₀]
  obtain ⟨D,dp,focus⟩ := test M hm (v:=v₀) (w:=w₀) (by norm_num [v₀]) (by norm_num [w₀]) cp
  filter_upwards [focus,sparse_many dp.le vp,area_grows.eventually_ge_atTop 2] with z choose many big
  intro f seed; obtain ⟨bf,P,O,lo,hi,ct,owners⟩ := seed
  by_contra! missed
  let Q := bad z f (fullBank z.L M (2*M))
  obtain ⟨g,_,E,U,bg,sub,count,onE,_,uq,high,onU,_⟩ := choose P O Q lo hi ct
    (fun p hp => ⟨(owners p hp).1,(owners p hp).2.1,(owners p hp).2.2.1⟩) sdiff_subset missed
  have eqn := identify big bf bg z.digit ((many P lo).trans_le count) (fun p hp => by
    obtain ⟨_,_,sh,h⟩ := owners p (sub hp); exact ⟨sh.1,h,onE p hp⟩)
  obtain ⟨q,hq⟩ := card_pos.mp (Nat.cast_pos.mp ((sqrt_nonneg _).trans_lt high))
  exact (mem_bad.mp (uq hq)).2 (eqn ▸ (onU q hq).2.2)

/-- Adds the two boundary dyads back, on the original numerical bank. -/
theorem raw_deletion {K C ε : ℝ} (kp : 0≤K) (cp : 0≤C) (ep : 0<ε) : ∃ M₀ > (0:ℝ), ∀ M ≥ M₀,
    ∀ᶠ z in large, ∀ f : ℚ, Seed K C z f → recip (bad z f (band z.L M (2*M))) < ε := by
  obtain ⟨M₀,mp,del⟩ := seed_deletion kp cp (half_pos ep)
  refine ⟨M₀,mp,?_⟩; intro M hm
  have mp' := mp.trans_le hm
  filter_upwards [del M hm,log_grows.eventually (end_dyads mp' (show 0<2*M by positivity) (half_pos ep))] with z run ends
  intro f seed
  let S := bad z f (band z.L M (2*M)); let T := bad z f (fullBank z.L M (2*M))
  have ts : T ⊆ S := by intro p hp; exact mem_bad.mpr ⟨(mem_filter.mp (mem_bad.mp hp).1).1,(mem_bad.mp hp).2⟩
  have sub : S \ T ⊆ band z.L M (2*M) \ fullBank z.L M (2*M) := by
    intro p hp; obtain ⟨h,no⟩ := mem_sdiff.mp hp; exact mem_sdiff.mpr ⟨(mem_bad.mp h).1,fun hh => no (mem_bad.mpr ⟨hh,(mem_bad.mp h).2⟩)⟩
  exact (by linarith only [reciprocal_split ts,(recip_mono sub).trans ends,run f seed] : recip S<ε)

end
end Erdos970.Research.Coherent128
