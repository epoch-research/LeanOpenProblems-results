import Submission.R970.SlabSeedBase12

/-! # Exact witnesses for products with a physical seed prepended -/
namespace Slab12.Seeding
open Finset Real MarkedBox12 Forced12 Flow6 LowerFlow12
open scoped Classical
noncomputable section

/-- Physical continuation is unrestricted: validity and concatenation are both
proved by recursion on the actual word in the lower-flow API. -/
lemma valid_continue {x : Reg actualC} {w v : List Forced12.Pair} (hw : actualFlow.Valid x w)
    (hv : Physical (actualFlow.last x w).Y (actualFlow.last x w).t v) :
    Physical x.Y x.t (w++v) :=
  (valid_iff_physical actualC_nn actualC_error x _).mp
    ((actualFlow.valid_append x w v).mpr ⟨hw,(valid_iff_physical ..).mpr hv⟩)

lemma valid_height {x : Reg actualC} {w : List Forced12.Pair} (hw : actualFlow.Valid x w) :
    (actualFlow.last x w).Y = x.Y + PhysicalRosser.ell (Pairs.primes w) := by
  induction w generalizing x with
  | nil => simp [Flow.last, Pairs.primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e
    obtain ⟨he,hw⟩ := hw
    change (p,q) ∈ choices x.Y x.t at he
    change (actualFlow.last (next x (p,q)) w).Y = _
    change actualFlow.Valid (next x (p,q)) w at hw
    rw [ih hw, next_Y he]
    simp [Pairs.primes, PhysicalRosser.b, ell, add_assoc]

lemma seed_prod (e : Forced12.Pair) (w : List Forced12.Pair) :
    Pairs.product ([e]++w) = e.1*e.2*Pairs.product w := by
  obtain ⟨p,q⟩ := e
  simp [Pairs.product, Pairs.primes, mul_assoc]

namespace Entry
variable {B : Config} {k : ℝ} {e : Forced12.Pair} (g : Entry B k e)

lemma initial_primes : ∀ p ∈ Pairs.primes [e], p.Prime ∧ ell p ≤ g.state.t := by
  obtain ⟨hp,hq⟩ := mem_choices.mp g.step
  obtain ⟨pp,_,_⟩ := mem_band.mp hp
  obtain ⟨qp,hpq,_⟩ := mem_band.mp hq
  rw [g.lastLog]
  intro p hm
  change p ∈ [e.1,e.2] at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨pp,hpq.le⟩
  · obtain rfl := List.mem_singleton.mp hm
    exact ⟨qp,le_rfl⟩

lemma prepend {w : List Forced12.Pair} (hw : actualFlow.Valid g.state w)
    (v : List Forced12.Pair) (hv : Physical (actualFlow.last g.state w).Y (actualFlow.last g.state w).t v) :
    Physical B.Y₀ ((4/5)*k) ([e]++(w++v)) := by
  refine ⟨g.step,?_⟩
  change Physical (B.Y₀+ell e.1+ell e.2) (ell e.2) (w++v)
  rw [←g.height, ←g.lastLog]
  exact valid_continue hw hv

lemma arithmetic {w : List Forced12.Pair} (hw : actualFlow.Valid g.state w) :
    0 < e.1*e.2*Pairs.product w ∧
    (e.1*e.2*Pairs.product w).primeFactorsList = Pairs.primes ([e]++w) := by
  have hphys : Physical B.Y₀ ((4/5)*k) ([e]++w) := by simpa using g.prepend hw [] trivial
  obtain ⟨hpr,hsort⟩ := physical_order hphys
  have heq : (Pairs.primes ([e]++w)).prod = e.1*e.2*Pairs.product w := seed_prod e w
  have hperm := Nat.primeFactorsList_unique heq fun p hp => (hpr p hp).1
  exact ⟨heq ▸ List.prod_pos (fun p hp => (hpr p hp).1.pos),
    hperm.symm.eq_of_pairwise' (Nat.primeFactorsList_sorted _).pairwise (hsort.imp fun h => h.le)⟩

/-- The two *smallest* factors decode the ordered seed. The whole tail decodes
as well, including for an empty continuation. -/
lemma decode {w : List Forced12.Pair} (hw : actualFlow.Valid g.state w) :
    (e.1*e.2*Pairs.product w).primeFactorsList = e.1 :: e.2 :: (Pairs.product w).primeFactorsList := by
  rw [(g.arithmetic hw).2, (primeLabels actualC_nn actualC_error).recover g.state hw]
  rfl

/-- Certification uses the final state of this particular marked witness;
the mark is in the post-seed word, while the physical route includes the seed. -/
lemma certify {Q : ℝ} (g : Entry B (log Q) e) (hQ : 0 < Q) {w : List Forced12.Pair}
    (hw : actualFlow.Valid g.state w) (hmac : actualFlow.inMacro B.L (actualFlow.last g.state w))
    (hmark : actualFlow.Occurs (steps B.s) (mark B.s B.η) B.lo B.hi g.state w) :
    Macro B (Q^(4/5:ℝ)) (e.1*e.2*Pairs.product w) (actualFlow.last g.state w).Y (actualFlow.last g.state w).t := by
  obtain ⟨hpos,hlist⟩ := g.arithmetic hw
  refine ⟨hpos, ?_, hmac.1, hmac.2, (actualFlow.last g.state w).regular, ?_⟩
  · intro p hp
    rw [hlist, flatten_append] at hp
    obtain ⟨ht,hw'⟩ := MarkedBox12.last_bound actualC_nn actualC_error hw
    rcases List.mem_append.mp hp with hp|hp
    · exact ((g.initial_primes p hp).2).trans ht
    · exact (hw' p hp).2
  · refine ⟨g.state,[e],w,(4/5)*log Q,seed_prod e w,hmark,g.initial_primes,?_,?_,g.prepend hw⟩
    · rw [valid_height hw, g.height, flatten_append, ell_append]
      obtain ⟨p,q⟩ := e
      simp [Pairs.primes, PhysicalRosser.b, ell, add_assoc]
    · rw [rpow_def_of_pos hQ, mul_comm]

end Entry
end
end Slab12.Seeding
