import Submission.MarkPalm17
import Submission.PalmShell104

/-! # Reading physical successor permutations from the mark-Palm rank law -/
namespace Erdos104.CodeReader
open Stationary Stationary.Palm Stationary.Palm.Rank PalmTrace RawRank MeasureTheory Filter
open ExactCompact.Plane

/-- The physical *total* successor is measurable, even on inactive ranks: there is no
need for a measurable choice of a hyperreal diagram or of equivalence classes. -/
def raw (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid) (x : Code) : Raw where
  active := Marked x
  step t := (t.1 + Δ (shift t.1 x,t.2),(T (shift t.1 x,t.2)).2)

def phi (Δ : MarkState → Grid) (j : Fin 2) (u : MarkState) : ℝ := coord (Δ u) j

theorem rebase (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid) (q : Grid) (x : Code) :
    Rebase (raw T Δ (shift q x)) (raw T Δ x) q := by
  refine ⟨by change Marked (shift q x) 0 ↔ Marked x q; simp,fun t => ?_⟩
  simp only [raw,RawRank.move,← shift_add,add_comm q t.1]; congr 1; abel

theorem observable (T : MarkState ≃ᵐ MarkState) {Δ : MarkState → Grid} (hm : Measurable Δ) :
    RawObservable (raw T Δ) := by
  constructor
  · intro q; change MeasurableSet {x : Code | x q .mark = true}
    have ha : Measurable (fun x : Code => x q .mark) := (measurable_pi_apply Key.mark).comp (measurable_pi_apply q)
    exact ha (measurableSet_singleton true)
  · intro t
    have hs : Measurable (fun x : Code => (shift t.1 x,t.2)) := ((continuous_shift (J := Key) t.1).measurable.prodMk (measurable_const (a := t.2)))
    exact ((measurable_const.add (hm.comp hs)).prodMk (measurable_snd.comp (T.measurable.comp hs)))

/-- In any ordered field two separated primary labels cannot have three distinct
common unit centers. Proof by restricting the circle quadratic to the bisector. -/
private theorem pair_alt_x {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b x y z : K × K) (hab : a.1 ≠ b.1)
    (h : ∀ w ∈ ({x,y,z} : Set (K × K)), distSq a w = 1 ∧ distSq b w = 1) :
    x = y ∨ x = z ∨ y = z := by
  let m : K := (b.2-a.2)/(a.1-b.1)
  let c : K := (a.1^2+a.2^2-b.1^2-b.2^2)/(2*(a.1-b.1))
  have hh {w : K × K} (hw : w ∈ ({x,y,z} : Set _)) : w.1 = m*w.2+c := by
    obtain ⟨h₁,h₂⟩ := h w hw
    dsimp only [m,c]; field_simp [sub_ne_zero.mpr hab]; unfold distSq at *
    linear_combination -(h₁-h₂)
  have hu {w t : K × K} (hw : w ∈ ({x,y,z} : Set _)) (ht : t ∈ ({x,y,z} : Set _)) (hne : w ≠ t) :
      (m^2+1)*(w.2+t.2) = 2*(a.2+m*(a.1-c)) := by
    have hn : w.2 ≠ t.2 := fun he => hne (Prod.ext (by rw [hh hw,hh ht,he]) he)
    have h₁ := (h w hw).1; have h₂ := (h t ht).1
    simp only [distSq,hh hw,hh ht] at h₁ h₂
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (w.2-t.2)*((m^2+1)*(w.2+t.2)-2*(a.2+m*(a.1-c))) = 0 from by
      linear_combination h₁-h₂)).resolve_left (sub_ne_zero.mpr hn)
  by_contra! hn
  have hu₁ := hu (w := x) (t := y) (by simp) (by simp) hn.1
  have hu₂ := hu (w := x) (t := z) (by simp) (by simp) hn.2.1
  have hl : m^2+1 ≠ 0 := by positivity
  have hyz := add_left_cancel (mul_left_cancel₀ hl (hu₁.trans hu₂.symm))
  exact hn.2.2 (Prod.ext (by rw [hh (w:=y) (by simp),hh (w:=z) (by simp),hyz]) hyz)

theorem pair_alt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b x y z : K × K} (hab : a ≠ b)
    (h : ∀ w ∈ ({x,y,z} : Set (K × K)), distSq a w = 1 ∧ distSq b w = 1) :
    x = y ∨ x = z ∨ y = z := by
  by_cases h₁ : a.1 = b.1
  · have h₂ : a.2 ≠ b.2 := fun he => hab (Prod.ext h₁ he)
    have hh := pair_alt_x a.swap b.swap x.swap y.swap z.swap h₂ (by
      intro w hw
      have H := h w.swap (by
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at *
        rcases hw with rfl|rfl|rfl <;> simp)
      simpa [distSq,add_comm] using H)
    simpa using hh
  · exact pair_alt_x _ _ _ _ _ h₁ h

variable {μ : ProbabilityMeasure Code} {d k : ℕ} {h : RankLaw μ d k}
variable {ν : ProbabilityMeasure MarkState} {T : MarkState ≃ᵐ MarkState} {Δ : MarkState → Grid}
variable (S : MarkSystem h ν T Δ)

/-- Just the actual forward-arrow equations on the sample. -/
def NextOK (T : MarkState ≃ᵐ MarkState) (Δ : MarkState → Grid) (x : Code) : Prop :=
  ∀ t, Active x t → Next x t ((raw T Δ x).step t)

include S in
theorem ae_next : ∀ᵐ x ∂(μ : Measure Code), NextOK T Δ x := S.next_prev_all_roots.mono fun _ hh t ht => (hh t ht).1

section Sample
variable {x : Code} (hv : ValidCode x) (hn : NextOK T Δ x)
include hv hn

theorem on_step (t : Slot) (ht : Active x t) : Active x ((raw T Δ x).step t) :=
  (hv.matching.endpoints _ _ (hn t ht)).2.1

theorem nextPath_iter (n : ℕ) (t : Slot) (ht : Active x t) : NextPath x n t ((raw T Δ x).step^[n] t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ⟨_,hn t ht,ih _ (on_step hv hn _ ht)⟩

theorem matched :
    ∃ e : Equiv.Perm (Live (raw T Δ x)), MatchesRaw (raw T Δ x) e := by
  let f (t : Live (raw T Δ x)) : Live (raw T Δ x) := ⟨_,on_step hv hn t.val t.property⟩
  have hu {a b c : Slot} (hc : Active x c) (h₁ : Next x a c) (h₂ : Next x b c) : a=b := by
    obtain ⟨u,_,u₁⟩ := hv.matching.predecessor c hc; exact (u₁ _ h₁).trans (u₁ _ h₂).symm
  have ho {a b c : Slot} (ha : Active x a) (h₁ : Next x a b) (h₂ : Next x a c) : b=c := by
    obtain ⟨u,_,u₁⟩ := hv.matching.successor a ha; exact (u₁ _ h₁).trans (u₁ _ h₂).symm
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩,fun _ => rfl⟩
  · intro a b he
    have hb := hn b.val b.property
    apply Subtype.ext (hu (on_step hv hn a.val a.property) (hn _ a.property) ?_)
    change Next x b.val (f a).val
    rw [he]; exact hb
  · intro t
    obtain ⟨a,ha,_⟩ := hv.matching.predecessor t.val t.property
    have ht := (hv.matching.endpoints _ _ ha).1
    exact ⟨⟨a,ht⟩,Subtype.ext (ho ht (hn _ ht) ha)⟩

theorem certified {q : Grid → Hyperreal × Hyperreal} {p : Slot → Hyperreal × Hyperreal}
    (H : RankDiagram.Realizes x q p) : Certified (raw T Δ x) p 2 := by
  refine ⟨on_step hv hn,fun t ht => ((H.slot_eq_iff ht (on_step hv hn t ht)).2 (hv.same_of_next _ _ (hn t ht))).symm,
    fun _ hu => H.role_injective hu, ?_,?_⟩
  · intro t ht n hp he
    exact hv.aperiodic t n ⟨n,Finset.mem_Icc.mpr ⟨hp,le_rfl⟩, by simpa only [he] using nextPath_iter hv hn n t ht⟩
  · intro s i j hij a b hab
    by_contra! hg
    obtain ⟨u,v,w,hu,hv',hw,huv,huw,hvw⟩ := Finset.two_lt_card_iff.mp hg
    have ha t (ht : t∈s) := (hab t ht).1
    have hne : a≠b := fun he => hij (H.role_injective (ha u hu) (((hab u hu).2.1.trans he).trans (hab u hu).2.2.symm))
    have H' (t) (ht:t∈s) : distSq a (q t)=1 ∧ distSq b (q t)=1 := by
      rw [← (hab t ht).2.1,← (hab t ht).2.2]
      exact ⟨H.unit (s := (t,i)) (ha _ ht),H.unit (s := (t,j)) (ha _ ht)⟩
    have hh : q u=q v ∨ q u=q w ∨ q v=q w := pair_alt hne (by
      intro t ht; rcases ht with rfl|rfl|ht
      · exact H' u hu
      · exact H' v hv'
      · obtain rfl : t=q w := ht; exact H' w hw)
    exact hh.elim (fun z => huv (H.site_inj (ha _ hu) (ha _ hv') z)) (fun z => z.elim
      (fun z => huw (H.site_inj (ha _ hu) (ha _ hw) z)) (fun z => hvw (H.site_inj (ha _ hv') (ha _ hw) z)))

end Sample

include S

/-- A.e. a physical permutation and an actual *single* pair of true coordinate maps
that simultaneously describe all locally finite windows and all role/field tests. -/
theorem ae_cert : ∀ᵐ x ∂(μ : Measure Code),
    (∃ e, MatchesRaw (raw T Δ x) e) ∧ ∃ q p, RankDiagram.Realizes (K := Hyperreal) x q p ∧ Certified (raw T Δ x) p 2 := by
  filter_upwards [h.valid,ae_next S] with x hv hn
  obtain ⟨q,p,H⟩ := hv.diagram
  exact ⟨matched hv hn,q,p,H,certified hv hn H⟩

theorem ae_trace : ∀ᵐ x ∂(μ : Measure Code), ∀ e : Equiv.Perm (Live (raw T Δ x)), MatchesRaw (raw T Δ x) e →
    Trace e T.toEquiv (rootAt shift x) (phi Δ) := by
  filter_upwards [ae_next S,S.arrows_all_roots] with x hn hh e he
  constructor
  · intro t
    exact (hh t.val (e t).val (by rw [he t]; exact hn t.val t.property)).2.1
  · intro t j
    rw [he t]; change coord (t.val.1 + Δ (shift t.val.1 x,t.val.2)) j - coord t.val.1 j = _
    rw [coord_add,add_sub_cancel_left]; rfl

theorem integrable (j : Fin 2) : Integrable (phi Δ j) (law (μ : Measure Code) marks) := by
  apply S.integrable_iff_raw.mp
  fin_cases j
  · exact S.integrable_fst
  · exact S.integrable_snd

end Erdos104.CodeReader
