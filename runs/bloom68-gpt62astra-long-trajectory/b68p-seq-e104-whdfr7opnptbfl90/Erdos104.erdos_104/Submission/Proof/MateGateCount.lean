import Submission.Proof.MateGatePower

/-! Select a different maximizing real mate at every physical pin. A site can
be charged in at most three pivot roles; the packet estimate is applied to a
single ordering of the original marks, not to their threefold multiset. -/
namespace MateGate
noncomputable section
open Finset MesoPack SeedAmplify
open PacketBlock.Seven (scalePower coefficient)
open scoped Classical

def siblingAt (T : Table) (p z : ℂ) := Sibling (ends T.w p z).1 (ends T.w p z).2 z
def mateList (T : Table) (p u : ℂ) := (star T p).filter fun z => ‖u-siblingAt T p z‖=1

private theorem attains (T : Table) (p : ℂ) : ∃ u ≠ p, ∀ v ≠ p,
    (mateList T p v).card ≤ (mateList T p u).card := by
  let V := (range ((star T p).card+1)).filter fun n => ∃ u ≠ p, (mateList T p u).card=n
  have mem (u : ℂ) (h : u ≠ p) : (mateList T p u).card ∈ V :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_filter_le ..)),u,h,rfl⟩
  obtain ⟨n,hn,hi⟩ := V.exists_max_image id ⟨_,mem (p+1) (by simp)⟩
  obtain ⟨u,hu,rfl⟩ := (mem_filter.mp hn).2; exact ⟨u,hu,fun v hv => hi _ (mem v hv)⟩

def maximizer (T : Table) (p : ℂ) := (attains T p).choose
def maxMates (T : Table) (p : ℂ) := (mateList T p (maximizer T p)).card

theorem maximizer_ne (T : Table) (p : ℂ) : maximizer T p ≠ p := (attains T p).choose_spec.1
theorem le_maxMates (T : Table) (p u : ℂ) (h : u ≠ p) : (mateList T p u).card ≤ maxMates T p :=
  (attains T p).choose_spec.2 u h

/-- Even for an arbitrary prescribed function (not definable, injective or
fixed-point free). `s` counts DISTINCT sites in the regular part. -/
theorem arbitrary_mates {k C N : ℕ} (hk : 0<k) (T : Table) (hn : 0<T.pins.card)
    (packet : PacketCap T N) (rate : N^k ≤ C*T.pins.card^(2*k-1)) (u : ℂ → ℂ) : ∃ s : ℕ,
    (∑ p ∈ T.pins, (mateList T p (u p)).card) ≤ 3*s+2*T.pins.card ∧
    s^(scalePower k) ≤ (coefficient 24 k C)^(scalePower k)*T.pins.card^(2*scalePower k-14) := by
  let A (p : ℂ) := (mateList T p (u p)).filter (fun z => u p ∉ opp T.w p z)
  let S := T.pins.biUnion A
  have clean {p z : ℂ} (h : z ∈ A p) := (mem_filter.mp h)
  have starred {p z : ℂ} (h : z ∈ A p) : z ∈ star T p := (mem_filter.mp (clean h).1).1
  have incl (p : ℂ) (hp : p ∈ T.pins) : A p ⊆ S := subset_biUnion_of_mem A hp
  have hs : S ⊆ T.sites := by intro z hz; obtain ⟨p,_,hp⟩ := mem_biUnion.mp hz; exact (mem_filter.mp (starred hp)).1
  have pick (z : ℂ) (hz : z ∈ S) := mem_biUnion.mp hz
  let c (z : ℂ) := if h : z ∈ S then (pick z h).choose else T.w z 0
  have hit (z : ℂ) (hz : z ∈ S) : z ∈ A (c z) := by simpa only [c,dif_pos hz] using (pick z hz).choose_spec.2
  let M := ofPivot c (fun z _ => by
    by_cases h : z ∈ S
    · exact (mem_filter.mp (starred (hit z h))).2
    · simp only [c,dif_neg h]; exact mem_image_of_mem _ (mem_univ 0)) (T := T)
  refine ⟨S.card,?_,clean_power M hk hn packet rate u S hs ?_⟩
  · have exc (p : ℂ) : (mateList T p (u p)).card ≤ (A p).card+2 := by
      let D := mateList T p (u p)
      have cap := blocked (T := T) (p := p) D {u p} (filter_subset ..)
      have sub : D.filter (fun z => ¬u p ∉ opp T.w p z) ⊆ D.filter (fun z => ¬ Disjoint (opp T.w p z) {u p}) := by simp
      have bound := (card_le_card sub).trans cap
      simp only [card_singleton,mul_one] at bound
      have sum := card_filter_add_card_filter_not (s := D) (fun z => u p ∉ opp T.w p z)
      change (D.filter _).card + _ = _ at sum; change D.card ≤ (D.filter _).card+2; omega
    have sum : (∑ p ∈ T.pins,(A p).card) ≤ S.card*3 := calc
      _ = ∑ p ∈ T.pins,(S.bipartiteAbove (fun p z => z ∈ A p) p).card := by
        apply sum_congr rfl; intro p hp; congr 1; ext z; exact ⟨fun hz => mem_filter.mpr ⟨incl p hp hz,hz⟩,fun hz => (mem_filter.mp hz).2⟩
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ _ := S.sum_le_card_nsmul _ _ (fun z hz => (card_le_card (t := T.key z) (fun p hp => (mem_filter.mp (starred (mem_filter.mp hp).2)).2)).trans (T.key_card (hs hz)).le)
    have h := sum_le_sum (s := T.pins) (fun p _ => exc p)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h; omega
  · intro z hz; have h := hit z hz; have d := M.distinct z (hs hz); have n := M.units z (hs hz)
    exact ⟨⟨d.1.symm,d.2.1.symm,fun eq => (clean h).2 (eq ▸ (mem_ends (starred h)).1),
      fun eq => (clean h).2 (eq ▸ (mem_ends (starred h)).2)⟩,z,n.1,n.2.1,n.2.2,(mem_filter.mp (clean h).1).2⟩

/-- Uniform little-oh, at the scale of each physical table itself, without a
density assumption. All the constants precede the table quantifier. -/
theorem maximal_mates_small {k C : ℕ} (hk : 0<k) (power : PacketPower k C) (ε : ℝ) (he : 0<ε) :
    ∃ t : ℕ, ∀ T : Table, t ≤ T.pins.card → (∑ p ∈ T.pins, (maxMates T p : ℝ)) ≤ ε*T.pins.card^2 := by
  have hH : 0 < scalePower k := by unfold scalePower; omega
  obtain ⟨t,cut⟩ := small_of_power (A := coefficient 24 k C) hH (ε/6) (by positivity)
  obtain ⟨q,hq⟩ := exists_nat_gt (4/ε)
  refine ⟨max (max q t) 1,?_⟩; intro T hT
  have hn : 0 < T.pins.card := by omega
  obtain ⟨N,cap,rate⟩ := power T
  obtain ⟨s,bill,hs⟩ := arbitrary_mates hk T hn cap rate (maximizer T)
  have h₁ := cut T.pins.card s (by omega) (hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))))
  have h₂ : 4/ε ≤ (T.pins.card:ℝ) := hq.le.trans (Nat.cast_le.mpr (by omega))
  have h₃ : 4 ≤ (T.pins.card:ℝ)*ε := (div_le_iff₀ he).mp h₂
  have h₄ : (∑ p ∈ T.pins, (maxMates T p:ℝ)) ≤ 3*s+2*T.pins.card := by exact_mod_cast bill
  nlinarith only [h₁,h₄,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg T.pins.card)]
end
end MateGate
