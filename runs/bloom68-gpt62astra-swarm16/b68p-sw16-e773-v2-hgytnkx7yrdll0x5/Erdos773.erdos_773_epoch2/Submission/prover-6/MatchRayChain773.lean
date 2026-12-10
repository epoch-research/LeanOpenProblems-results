import Submission.MatchBudgetLaw773
import Submission.MatchedRayAdapter773
import Submission.RayPacketCore773

/-! # Two observed peak sets and the one-target tube

The geometric input in `RayRule` only involves finite sets in the
integer-by-circle group. The two input graphs need not have small joint
doubling. The output is on the actual finite word, not on the group graph.
-/
namespace Erdos773.MatchBudgetLaw
open Finset Filter MiddleInput RowRays
open scoped Pointwise
noncomputable section

/-- Full finite hypotheses for the rich-ray inverse. The separate upper bounds
on horizontal support and nonemptiness are actual conclusions of selection. -/
def RaysAt (M H N C B : ℕ) : Prop :=
  ∀ (Yp Ym : Host) (S : Finset Triple),
    Yp.Nonempty → Ym.Nonempty → SmallHost Yp C → SmallHost Ym C →
    (∀ p ∈ Yp, |p.1| ≤ 4*(N:ℤ)) → (∀ p ∈ Ym, |p.1| ≤ 4*(N:ℤ)) →
    (∀ x ∈ S, InBox M H x) → N ≤ C*S.card →
    RayPacket.AlignedHits Yp Ym S (1/(N:ℝ)) → RayPacket.Thin Yp N B

def RayRule (M H N : ℕ → ℕ) : Prop :=
  ∀ C : ℕ → ℕ, CheapNat N C → ∃ B : ℕ → ℕ, CheapNat N B ∧
    ∀ᶠ k in atTop, RaysAt (M k) (H k) (N k) (C k) (B k)

/-- `max 2 K` supports f365's pure-power estimates (even at a graph budget 1). -/
abbrev enlarged (K : ℕ) : ℕ := max 2 K
abbrev rayBudget (K : ℕ) : ℕ := (enlarged K)^15592

theorem cheap_enlarged {N K : ℕ → ℕ} (hn : Tendsto N atTop atTop) (hK : CheapNat N K) :
    CheapNat N (fun k => enlarged (K k)) := by
  simpa only [CheapNat,enlarged,Nat.cast_max,Nat.cast_ofNat] using
    (Slow.const hn (c:=2) (by norm_num)).max hK

theorem cheap_rayBudget {N K : ℕ → ℕ} (hn : Tendsto N atTop atTop) (hK : CheapNat N K) :
    CheapNat N (fun k => rayBudget (K k)) := by
  simpa only [CheapNat,rayBudget,Nat.cast_pow] using (cheap_enlarged hn hK).pow 15592

set_option exponentiation.threshold 16000 in
/-- The input triple set has its original (pre-BSG) density, two cap estimates,
and one joint real phase. No hypothesis about any selected graph is imposed on
it. The radius `1/N` does not acquire an extra dyadic-label factor. -/
theorem tube_of_matched {M H N K B : ℕ} {f : Fin N → ℝ} (hn : 0<N) (hk : 0<K) (hb : 0<B)
    (hf : ∀ i, |f i| ≤ 1) (hw : MatchedAt M H N K f) (ray : RaysAt M H N (rayBudget K) B) :
    InverseTubeLaw.Tube f (max (B:ℝ) (2*(enlarged K))) := by
  obtain ⟨R,g,t,hg,bx,hd,cm,cp,hit⟩ := hw
  let J := enlarged K
  have hj : 2 ≤ J := le_max_left _ _
  have hJK : K ≤ J := le_max_right _ _
  have hjp : 0 < J := by omega
  have ht : (1/(J:ℝ)) ≤ 1/(K:ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hJK)
  obtain ⟨S,Ym,Yp,sel⟩ := MatchedHalf.select hn hjp (hd.trans (Nat.mul_le_mul_right _ hJK)) ht hg.1
    (disk_extWord hf).1 hg.2 (disk_extWord hf).2 (fun x hx => (bx x hx).2)
    (fun k => (cm k).trans hJK) (fun k => (cp k).trans hJK) hit
  have hpow := MatchedHalf.power_bounds hj
  have hD : MatchedHosts.loss J ≤ rayBudget K := hpow.1.trans
    (Nat.pow_le_pow_right hjp (show 612 ≤ 15592 by decide))
  have al : RayPacket.AlignedHits (HalfPeak.push true Yp) (HalfPeak.push false Ym) S (1/(N:ℝ)) := by
    intro x hx
    exact ⟨((t x/2:ℝ):UnitAddCircle),(sel.hits x hx).2,(sel.hits x hx).1⟩
  have hthin := ray _ _ S sel.plus.nonempty sel.minus.nonempty (sel.plus.smallHost_le hpow.2)
    (sel.minus.smallHost_le hpow.2) sel.plus.box sel.minus.box (fun x hx => (bx x (sel.sub hx)).1)
    (sel.density.trans (Nat.mul_le_mul_right _ hD)) al
  apply tube_of_halfThin (s:=true) hn hjp hb sel.plus.peak
  obtain ⟨v,b,hv⟩ := hthin
  exact ⟨v,b,by simpa only [MatchedHalf.tube_eq] using hv⟩

theorem tube_seq_of_matched {M H N K : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hK : CheapNat N K) (ray : RayRule M H N) (f : (k : ℕ) → Fin (N k) → ℝ)
    (hf : ∀ k i, |f k i| ≤ 1) (hm : ∀ᶠ k in atTop, MatchedAt (M k) (H k) (N k) (K k) (f k)) :
    ∃ E : ℕ → ℝ, Slow N E ∧ ∀ᶠ k in atTop, InverseTubeLaw.Tube (f k) (E k) := by
  obtain ⟨B,hB,hr⟩ := ray _ (cheap_rayBudget hn hK)
  have hE := hB.max ((Slow.const hn (c:=2) (by norm_num)).mul (cheap_enlarged hn hK))
  refine ⟨_,hE,?_⟩
  filter_upwards [hn.eventually_gt_atTop 0,hK.pos,hB.pos,hm,hr] with k hnk hkk hbk hmk hrk
  exact tube_of_matched hnk (by exact_mod_cast hkk) (by exact_mod_cast hbk) (hf k) hmk hrk

theorem tube_seq_of_raw {M H N : ℕ → ℕ} {C₀ r : ℕ → ℝ} (hn : Tendsto N atTop atTop)
    (hC : Slow N C₀) (hr : Slow N r) (hDiv : CheapNat N (fun k => FrameLag.maxTau (2*N k)))
    (ray : RayRule M H N) (f : (k : ℕ) → Fin (N k) → ℝ) (hf : ∀ k i, |f k i| ≤ 1)
    (raw : ∀ᶠ k in atTop, RawAt (M k) (H k) (N k) (C₀ k) (r k) (f k)) :
    ∃ E : ℕ → ℝ, Slow N E ∧ ∀ᶠ k in atTop, InverseTubeLaw.Tube (f k) (E k) := by
  obtain ⟨K,hK,hit⟩ := matched_seq_of_raw hn hC hr hDiv f raw
  exact tube_seq_of_matched hn hK ray f hf hit

end
end Erdos773.MatchBudgetLaw
