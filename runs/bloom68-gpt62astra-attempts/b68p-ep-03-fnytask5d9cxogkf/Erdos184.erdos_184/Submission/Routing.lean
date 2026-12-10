import Submission.RoutingColour
import Submission.RoutingProjection
import Submission.RoutingLift

/-! Whole-row routing. Apply the one-sided incidence bound separately on each
colour. Lifting doubles at most the cost, and only the target term, not the
row term, is repeated for every colour. -/
namespace EG.Bands
open Finset
universe u

namespace Routing
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Pay a full colour, including both real edges of each routed incidence. -/
theorem pay_colour {R H : Finset V} {T : Finset (V × V)} {h : V × V → V}
    (sides : Sides R H T h) (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v ∈ R, (T.filter (fun e => e.1 = v)).card ≤ k)
    (hu : ∀ e ∈ T, ∀ a ∈ T, e.1 = a.1 → h e = h a → e = a)
    (hmid : Set.InjOn (Prod.snd : V × V → V) T) : Pay (T.biUnion (physical h)) (96 * (R.card + k^5 * H.card)) := by
  let E := T.image (project h)
  have hp : Pay E (48 * (R.card + k^5 * H.card)) := incBound_five R H E k hk sides.disj
    (project_between sides) (fun v hv => (project_degree sides v hv).trans (hdeg v hv))
  obtain ⟨m,hm⟩ := middle_function (project_injective sides hu)
  have hb : ∀ d ∈ E, d.toFinset ⊆ R ∪ H := by
    intro d hd x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with h₁ | h₂
    · exact mem_union_left _ (h₁ ▸ sides.row e he)
    · exact mem_union_right _ (h₂ ▸ sides.head e he)
  have off : ∀ d ∈ E, m d ∉ R ∪ H := by
    intro d hd; obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    rw [hm e he]; exact sides.middle e he
  have inj : Set.InjOn m E := by
    intro d hd d' hd' eqn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd'
    rw [hm e he,hm a ha] at eqn
    exact congrArg (project h) (hmid he ha eqn)
  have hleg (e : V × V) (he : e ∈ T) : legs m (project h e) = physical h e := by
    rw [project,legs_mk]
    change {s(e.1,m (project h e)), s(h e,m (project h e))} = _
    rw [hm e he]; rfl
  have ledger : E.biUnion (legs m) = T.biUnion (physical h) :=
    image_biUnion.trans (biUnion_congr rfl hleg)
  rw [← ledger]
  exact (subdivide_pay (R ∪ H) m hb off inj hp Subset.rfl).mono (by omega)

end Routing
open Routing

/-- A uniform explicit bound, with no dependence on the number of middle vertices. -/
theorem routeBound_ninetySix : RouteBound.{u} 96 := by
  intro V _ _ S H T h k hk hloc hout hin hrowHead hmidHead
  let R := S \ H
  have sides : Sides R H T h := by
    refine ⟨sdiff_disjoint,fun e he => mem_sdiff.mpr ⟨(hloc e he).1,(hloc e he).2.1⟩,
      fun e he => (hloc e he).2.2.2.2,?_⟩
    intro e he hz
    rcases mem_union.mp hz with hz | hz
    · exact (hloc e he).2.2.1 ((mem_sdiff.mp hz).1)
    · exact (hloc e he).2.2.2.1 hz
  obtain ⟨c,hc⟩ := colour_rows R T k hout hin
  let I := Fin (k*(k-1)+1)
  let rows (i : I) := R.filter (fun v => c v = i)
  let L (i : I) := T.filter (fun e => c e.1 = i)
  have hLT (i : I) : L i ⊆ T := filter_subset ..
  have hRR (i : I) : rows i ⊆ R := filter_subset ..
  have pay (i : I) : Pay ((L i).biUnion (physical h)) (96 * ((rows i).card + k^5 * H.card)) := by
    have si : Sides (rows i) H (L i) h :=
      ⟨sides.disj.mono_left (hRR i),
       fun e he => mem_filter.mpr ⟨sides.row e (hLT i he),(mem_filter.mp he).2⟩,
       fun e he => sides.head e (hLT i he),
       fun e he hz => sides.middle e (hLT i he) (union_subset_union (hRR i) Subset.rfl hz)⟩
    apply pay_colour si k hk
    · intro v _; exact (card_le_card (filter_subset_filter _ (hLT i))).trans (hout v)
    · exact fun e he a ha => hrowHead e (hLT i he) a (hLT i ha)
    · intro e he a ha hm
      exact hc e (hLT i he) (sides.row e (hLT i he)) a (hLT i ha) (sides.row a (hLT i ha)) hm
        ((mem_filter.mp he).2.trans (mem_filter.mp ha).2.symm)
  have sep : ((univ : Finset I) : Set I).PairwiseDisjoint (fun i => (L i).biUnion (physical h)) := by
    intro i _ j _ hij
    change Disjoint ((L i).biUnion (physical h)) ((L j).biUnion (physical h))
    rw [disjoint_biUnion_left]; intro e he; rw [disjoint_biUnion_right]; intro a ha
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    have eqn := physical_unique sides hmidHead (hLT i he) (hLT j ha) hd hd'
    subst a
    exact hij ((mem_filter.mp he).2.symm.trans (mem_filter.mp ha).2)
  have hp := Pay.biUnion sep (fun i _ => pay i)
  have cover : univ.biUnion L = T := biUnion_filter_eq_of_maps_to
    (f := fun e : V × V => c e.1) (fun _ _ => mem_univ _)
  rw [← biUnion_biUnion,cover,physical_ledger] at hp
  apply hp.mono
  have count : (∑ i, (rows i).card) = R.card :=
    (card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_univ _)).symm
  have palette : k*(k-1)+1 ≤ k^2 := by
    have eqn : k*(k-1)+k = k^2 := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ k),pow_two]
    omega
  have targets : (k*(k-1)+1) * (k^5 * H.card) ≤ k^8 * H.card := calc
    _ ≤ k^2 * (k^5 * H.card) := Nat.mul_le_mul_right _ palette
    _ = k^7 * H.card := by ring
    _ ≤ k^8 * H.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 8))
  rw [← mul_sum,sum_add_distrib,count]
  simp only [sum_const,card_univ,I,Fintype.card_fin,nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (card_le_card (sdiff_subset : R ⊆ S)) targets)

/-- The existence form of the whole-row routing bound. -/
theorem exists_routeBound : ∃ C, RouteBound.{u} C := ⟨96,routeBound_ninetySix⟩

end EG.Bands
