import Submission.Proof.MesoPackTable
import Submission.Proof.MesoPackVisits
import Submission.Proof.MesoPackFactors

/-! # Quantitative site partition in the given table's own frame

The wall charge is split by *distinct* circle centers, and open visits are
counted by distinct strict sign words at each pin. Ordinary incidence is only
used as an upper bound on assigned incidence, never in place of a mark.
-/
namespace MesoPack.Table
noncomputable section
open Finset HamPartition MvPolynomial
open scoped Classical
variable (T : Table) {m : ℕ}

def wallSites (W : PlanePoly) := T.sites.filter fun z => eval (coord z) W = 0

def contained (W : PlanePoly) := T.pins.filter fun p => numerator p W = 0

def crossing (W : PlanePoly) := T.pins.filter fun p => numerator p W ≠ 0

theorem contained_bound (W : PlanePoly) (hn : W ≠ 0) : 2*(T.contained W).card ≤ W.totalDegree :=
  (contained_twice_card _ W hn (fun _ hp => (mem_filter.mp hp).2)).trans (degreeOf_le_totalDegree ..)

/-- A mark with no assigned noncontained incident circle is charged to the
pair-codegree budget **on contained pins only**. Other marks are covered by
the finite hit lists of their noncontained assigned pins. -/
theorem wall_split (W : PlanePoly) : (T.wallSites W).card ≤
    (T.crossing W).card*(2*W.totalDegree+1) + (T.contained W).card^2 := by
  let S := T.wallSites W
  let C := T.contained W
  let N := T.crossing W
  let A := S.filter fun z => T.key z ⊆ C
  let hit (p : ℂ) := S.filter fun z => p ∈ T.key z
  have hs : S ⊆ T.sites := filter_subset ..
  have ha : A ⊆ T.sites := (filter_subset ..).trans hs
  have hC : used T.key A ⊆ C := by
    intro p hp; obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp; exact (mem_filter.mp hz).2 hp
  have chargeA := (T.sparse.mono ha).square.trans (Nat.pow_le_pow_left (card_le_card hC) 2)
  have cover : S ⊆ N.biUnion hit ∪ A := by
    intro z hz; by_cases h : T.key z ⊆ C
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
    · obtain ⟨p,hp,hout⟩ := Set.not_subset.mp h
      have hpT := T.key_mem (hs hz) hp
      have hN : p ∈ N := mem_filter.mpr ⟨hpT,fun e => hout (mem_filter.mpr ⟨hpT,e⟩)⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,hN,mem_filter.mpr ⟨hz,hp⟩⟩)
  have cheap (p : ℂ) (hp : p ∈ N) : (hit p).card ≤ 2*W.totalDegree+1 := by
    apply circle_hits (mem_filter.mp hp).2
    intro z hz; obtain ⟨hz,hp⟩ := mem_filter.mp hz
    exact ⟨T.dist_of_key (hs hz) hp,(mem_filter.mp hz).2⟩
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_biUnion_le_card_mul _ _ _ cheap) chargeA))

theorem wall_price (W : PlanePoly) (hn : W ≠ 0) : (T.wallSites W).card ≤ T.pins.card*(2*W.totalDegree+1) := by
  have hc := T.contained_bound W hn
  have split : (T.contained W).card+(T.crossing W).card=T.pins.card := card_filter_add_card_filter_not _
  apply (T.wall_split W).trans
  have h : (T.contained W).card ≤ 2*W.totalDegree+1 := by omega
  rw [← split,add_mul,sq]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _ |>.trans_eq (Nat.add_comm ..)

def bin (f : Fin m → PlanePoly) (b : Bin m) := leafPool T.sites coord f b

theorem bin_subset (f : Fin m → PlanePoly) (b : Bin m) : T.bin f b ⊆ T.sites := filter_subset ..

theorem bin_disjoint (f : Fin m → PlanePoly) {b c : Bin m} (hn : b ≠ c) : Disjoint (T.bin f b) (T.bin f c) :=
  disjoint_left.mpr (fun _ hb hc => Set.disjoint_left.mp (leaf_disjoint f hn) (mem_filter.mp hb).2 (mem_filter.mp hc).2)

theorem outside_bins (f : Fin m → PlanePoly) : T.sites \ univ.biUnion (T.bin f) = T.wallSites (wall f) := by
  ext z; simp only [mem_sdiff,mem_biUnion,mem_univ,true_and,bin,leafPool,wallSites,mem_filter]
  by_cases hz : z ∈ T.sites
  · simp [hz,mem_leaf_iff]
  · simp [hz]

/-- Total conflict-list size, with a reused numerical pin counted once per bin. -/
theorem sum_visits (f : Fin m → PlanePoly) : (∑ b, (used T.key (T.bin f b)).card) ≤
    T.pins.card*(2*(wall f).totalDegree+2) := by
  let v := fun b => used T.key (T.bin f b)
  have sub : univ.biUnion v ⊆ T.pins := by
    intro p hp; obtain ⟨b,_,hb⟩ := mem_biUnion.mp hp; exact T.used_subset (T.bin_subset ..) hb
  have price (p : ℂ) : (univ.filter (fun b => p ∈ v b)).card ≤ 2*(wall f).totalDegree+2 := by
    apply circle_visits p f; intro b hb
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp (mem_filter.mp hb).2
    exact ⟨z,T.dist_of_key (T.bin_subset f b hz) hp,(mem_filter.mp hz).2⟩
  change (∑ b, (v b).card) ≤ _
  rw [sum_card_eq_sum_biUnion_card v univ]
  simp only [mem_univ,true_and]
  exact (sum_le_card_nsmul _ _ _ (fun p _ => price p)).trans (Nat.mul_le_mul_right _ (card_le_card sub))

/-- At scale `k`, all prices are integral inequalities. -/
structure Profile (n k : ℕ) (f : Fin m → PlanePoly) : Prop where
  nonzero : wall f ≠ 0
  factor_cost : (∑ j, (f j).totalDegree)*k ≤ 32*n
  cap : ∀ b, (T.bin f b).card ≤ k^2
  visits : (∑ b, (used T.key (T.bin f b)).card)*k ≤ 66*n^2
  wall_cost : (T.wallSites (wall f)).card*k ≤ 65*n^2

/-- Run the planar polynomial ham-sandwich partition on the *sites* (not the
pins). `r = n/k + 1` avoids a floor loss in the capacity. -/
theorem profile {n k : ℕ} (hn : T.pins.card ≤ n) (hk : 0 < k) (hkn : k ≤ n) :
    ∃ f : Fin (steps 2 (n/k+1)) → PlanePoly, T.Profile n k f := by
  let r := n/k+1
  have hr : 0 < r := Nat.succ_pos _
  have hnr : n ≤ k*r := (Nat.lt_mul_div_succ n hk).le
  have hrk : r*k ≤ 2*n := by dsimp [r]; rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self n k; omega
  obtain ⟨S⟩ := stages (fun z : T.sites => coord z) (fun _ => (1:ℝ)) (fun _ => zero_le_one) hr
  have P : IsPartition T.sites coord (fun _ => 1) S.factor (4*2^2*r) (r^2) :=
    S.toPool (fun _ _ => zero_le_one) (Nat.pow_pos hr) (steps_spec 2 r hr).1
  let D := (wall S.factor).totalDegree
  have dk (u : ℕ) (hu : u ≤ 4*2^2*r) : u*k ≤ 32*n := by
    calc u*k ≤ (4*2^2*r)*k := Nat.mul_le_mul_right _ hu
         _ = 16*(r*k) := by ring
         _ ≤ 16*(2*n) := Nat.mul_le_mul_left _ hrk
         _ = _ := by ring
  have hD : D*k ≤ 32*n := dk _ P.degree
  refine ⟨S.factor,P.nonzero,dk _ S.deg,?_,?_,?_⟩
  · intro b
    have hh := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos hr) : (0:ℝ) < (r^2:ℕ))).mp (P.cap b)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    have bound : (T.bin S.factor b).card * r^2 ≤ T.sites.card := by exact_mod_cast hh
    apply Nat.le_of_mul_le_mul_right (c := r^2) _ (Nat.pow_pos hr)
    rw [← mul_pow]; exact bound.trans (T.sites_le.trans (Nat.pow_le_pow_left (hn.trans hnr) 2))
  · calc _ ≤ (n*(2*D+2))*k := Nat.mul_le_mul_right _ ((T.sum_visits _).trans (Nat.mul_le_mul_right _ hn))
         _ = n*(2*(D*k)+2*k) := by ring
         _ ≤ n*(66*n) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  · calc _ ≤ (n*(2*D+1))*k := Nat.mul_le_mul_right _ ((T.wall_price _ P.nonzero).trans (Nat.mul_le_mul_right _ hn))
         _ = n*(2*(D*k)+k) := by ring
         _ ≤ n*(65*n) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring

end
end MesoPack.Table
