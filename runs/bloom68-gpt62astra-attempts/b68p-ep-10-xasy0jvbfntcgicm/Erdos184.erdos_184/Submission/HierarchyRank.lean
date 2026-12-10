import Submission.HierarchySplit

/-! # A single pair of consecutive ranks

We designate the children *strictly larger than half* of their old block.
There is at most one such child per old block; not designating anyone in a
tie is harmless. A surviving mark not designated spends at least one unit of
its dyadic size budget. This proves the common-rank assertion without any
multistage routing.
-/

open Finset SimpleGraph
open scoped Classical

namespace EGSolve.Hierarchy

/-- Number of transitions. The extra one permits a non-strict potential-drop bound. -/
def rankCount (q : ℕ) : ℕ := 4 * Nat.log 2 (2*q) + 1

/-- The edge-fault threshold at rank `i`. -/
def rankDegree (q i : ℕ) : ℕ := q ^ (20*(i+1))

theorem rankDegree_mono {q : ℕ} (hq : 1 ≤ q) : Monotone (rankDegree q) := by
  intro i j hij
  exact pow_right_mono₀ hq (by omega : 20*(i+1) ≤ 20*(j+1))

theorem rankDegree_succ (q i : ℕ) : rankDegree q (i+1) = q^20 * rankDegree q i := by
  unfold rankDegree
  rw [← pow_add]
  congr 1
  omega

variable {V : Type*} [Fintype V]

/-- Certificate for the selected family. `cross` counts *all* neighbors in
other kept blocks together, not a separate bound for each pair of blocks. -/
structure Blocks (G : SimpleGraph V) (U : Finset V) (q d K old big : ℕ)
    (P : Finset (Finset V)) : Prop where
  pairwise : (P : Set (Finset V)).PairwiseDisjoint id
  count : P.card ≤ 2*q
  order : ∀ B ∈ P, Fintype.card V ≤ (2*q)*B.card
  degree : ∀ B ∈ P, ∀ v ∈ B, d ≤ 2*degreeTo G B v
  marks : U.card ≤ 2*(U ∩ cover P).card
  cross : ∀ B ∈ P, ∀ v ∈ B, degreeTo G (cover P \ B) v ≤ (2*q)*old
  robust : ∀ B ∈ P, Robust G B K big

private noncomputable def designated (P R : Finset (Finset V)) : Finset (Finset V) :=
  R.filter (fun b => ∃ B ∈ P, b ⊆ B ∧ B.card < 2*b.card)

omit [Fintype V] in
private lemma designated_sub (P R : Finset (Finset V)) : designated P R ⊆ R := filter_subset ..

private theorem designated_cross {G : SimpleGraph V} {d K M old big s t : ℕ}
    {P R : Finset (Finset V)} (hp : Forest G d K M old s P) (hr : Forest G d K M big t R)
    {b : Finset V} (hb : b ∈ designated P R) {v : V} (hv : v ∈ b) :
    degreeTo G (cover (designated P R) \ b) v ≤ s*old := by
  classical
  obtain ⟨hbR,B,hB,hbB,hbig⟩ := mem_filter.mp hb
  apply le_trans (degreeTo_mono (B := cover P \ B) ?_ v) (hp.cross B hB v (hbB hv))
  intro x hx
  obtain ⟨hxS,hxb⟩ := mem_sdiff.mp hx
  obtain ⟨a,ha,hxa⟩ := mem_cover.mp hxS
  obtain ⟨haR,A,hA,haA,haBig⟩ := mem_filter.mp ha
  refine mem_sdiff.mpr ⟨mem_cover.mpr ⟨A,hA,haA hxa⟩,fun hxB => ?_⟩
  have hAB := eq_of_common_vertex hp.pairwise hA hB (haA hxa) hxB
  subst A
  have hne : a ≠ b := fun e => hxb (e ▸ hxa)
  have hsum := card_le_card (union_subset haA hbB)
  rw [card_union_of_disjoint (show Disjoint a b from hr.pairwise haR hbR hne)] at hsum
  omega

private noncomputable def owner (P : Finset (Finset V)) (v : V) : Finset V :=
  if h : ∃ B ∈ P, v ∈ B then h.choose else ∅

omit [Fintype V] in
private lemma owner_eq {P : Finset (Finset V)} (hp : (P : Set (Finset V)).PairwiseDisjoint id)
    {b : Finset V} (hb : b ∈ P) {v : V} (hv : v ∈ b) : owner P v = b := by
  classical
  have he : ∃ B ∈ P, v ∈ B := ⟨b,hb,hv⟩
  rw [owner, dif_pos he]
  exact eq_of_common_vertex hp he.choose_spec.1 hb he.choose_spec.2 hv

/-- The logarithm starts at the *minimum allowed block size*, not at one vertex. -/
private def level (q n a : ℕ) : ℕ := Nat.log 2 (2*q*a / n)

private lemma level_mono (q n : ℕ) : Monotone (level q n) := fun _ _ h =>
  Nat.log_mono_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ h))

private lemma level_bound {q n a : ℕ} (hn : 0 < n) (ha : a ≤ n) : level q n a ≤ Nat.log 2 (2*q) := by
  have h := level_mono q n ha
  simpa [level,Nat.mul_div_cancel _ hn] using h

private lemma level_drop {q n a b : ℕ} (hn : 0 < n) (ha : n ≤ 2*q*a) (hh : 2*a ≤ b) :
    level q n a + 1 ≤ level q n b := by
  have hpos := Nat.div_pos ha hn
  unfold level
  rw [← Nat.log_mul_base (by decide : 1 < 2) hpos.ne']
  apply Nat.log_mono_right
  apply (Nat.le_div_iff_mul_le hn).mpr
  calc (2*q*a/n * 2) * n = (2*q*a/n * n)*2 := by ring
       _ ≤ (2*q*a)*2 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
       _ = 2*q*(2*a) := by ring
       _ ≤ 2*q*b := Nat.mul_le_mul_left _ hh

private noncomputable def score (q : ℕ) (P : Finset (Finset V)) (v : V) : ℕ :=
  level q (Fintype.card V) (owner P v).card

private noncomputable def energy (q : ℕ) (P : Finset (Finset V)) (U : Finset V) : ℕ :=
  ∑ v ∈ U, score q P v

private theorem energy_bound {q : ℕ} (hn : 0 < Fintype.card V) (P : Finset (Finset V)) (U : Finset V) :
    energy q P U ≤ Nat.log 2 (2*q) * U.card := by
  have h (v : V) (_ : v ∈ U) : score q P v ≤ Nat.log 2 (2*q) := level_bound hn (card_le_univ _)
  calc _ ≤ _ := sum_le_sum h
       _ = _ := by simp [mul_comm]

/-- If a transition fails to cover half the marks, the total dyadic score
falls by at least a quarter of the number of marks. -/
private theorem failed_transition {G : SimpleGraph V} {q d K M old big s t : ℕ}
    {P R : Finset (Finset V)} {U : Finset V} (hp : Forest G d K M old s P)
    (hr : Forest G d K M big t R) (href : Refines R P) (ht : t ≤ 2*q)
    (hn : 0 < Fintype.card V) (hd : Fintype.card V ≤ q*d) (hslack : 2*(2*q*(K+M)) ≤ d)
    (hloss : 4*(2*q*K) ≤ U.card) (hfail : ¬U.card ≤ 2*(U ∩ cover (designated P R)).card) :
    4*energy q R U + U.card ≤ 4*energy q P U := by
  classical
  let S := designated P R
  let live := U ∩ cover R
  let good := U ∩ cover S
  let missed := live \ good
  have hgood : good ⊆ live := by
    intro v hv
    obtain ⟨hu,hv⟩ := mem_inter.mp hv
    obtain ⟨b,hb,hv⟩ := mem_cover.mp hv
    exact mem_inter.mpr ⟨hu,mem_cover.mpr ⟨b,designated_sub P R hb,hv⟩⟩
  have hlive : live ⊆ U := inter_subset_left
  have hmiss : missed ⊆ U := sdiff_subset.trans hlive
  have hpaid : U.card ≤ 4*missed.card := by
    have hle : U \ live ⊆ univ \ cover R := by
      intro v hv
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hv (mem_inter.mpr ⟨hu,h⟩)⟩
    have h1 := (card_le_card hle).trans (hr.lost.trans (Nat.mul_le_mul_right K ht))
    have h2 := card_sdiff_add_card_eq_card hlive
    have h3 : missed.card + good.card = live.card := card_sdiff_add_card_eq_card hgood
    change ¬U.card ≤ 2*good.card at hfail
    omega
  have hpoint (v : V) (_ : v ∈ U) :
      score q R v + (if v ∈ missed then 1 else 0) ≤ score q P v := by
    by_cases hvc : v ∈ cover R
    · obtain ⟨b,hb,hv⟩ := mem_cover.mp hvc
      obtain ⟨B,hB,hsub⟩ := href b hb
      simp only [score,owner_eq hr.pairwise hb hv,owner_eq hp.pairwise hB (hsub hv)]
      by_cases hvm : v ∈ missed
      · rw [if_pos hvm]
        have hU := hmiss hvm
        have hng := (mem_sdiff.mp hvm).2
        have half : 2*b.card ≤ B.card := by
          by_contra! hlt
          have hbs : b ∈ S := mem_filter.mpr ⟨hb,B,hB,hsub,hlt⟩
          exact hng (mem_inter.mpr ⟨hU,mem_cover.mpr ⟨b,hbs,hv⟩⟩)
        exact level_drop hn (hr.local_bounds ht hd hslack hb).1 half
      · rw [if_neg hvm,add_zero]
        exact level_mono _ _ (card_le_card hsub)
    · have hvm : v ∉ missed := fun hv => hvc (mem_inter.mp (mem_sdiff.mp hv).1).2
      have hno := mt mem_cover.mpr hvc
      simp [score,owner,hno,level,hvm]
  have he := sum_le_sum hpoint
  have hflt : U.filter (· ∈ missed) = missed := by
    ext v
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hmiss h,h⟩⟩
  rw [sum_add_distrib,sum_boole,hflt] at he
  change energy q R U + missed.card ≤ energy q P U at he
  omega

/-- Finite version of the hierarchy argument. The two slack assumptions are
respectively the cumulative degree-loss and discarded-mark budgets. -/
theorem select_rank {G : SimpleGraph V} (U : Finset V) {q d K : ℕ}
    (hq : 1 ≤ q) (hn : 0 < Fintype.card V) (hU : 0 < U.card)
    (hd : Fintype.card V ≤ q*d) (hdeg : ∀ v, d ≤ G.degree v)
    (hslack : 2*(2*q*(K + rankDegree q (rankCount q))) ≤ d)
    (hloss : 4*(2*q*K) ≤ U.card) :
    ∃ i < rankCount q, ∃ P, Blocks G U q d K (rankDegree q i) (rankDegree q (i+1)) P := by
  classical
  let L := rankCount q
  let M := rankDegree q L
  let H := Nat.log 2 (2*q)
  by_contra hno
  have stage (i : ℕ) (hi : i ≤ L) : ∃ s P,
      Forest G d K M (rankDegree q i) s P ∧ s ≤ 2*q ∧
        4*energy q P U + i*U.card ≤ (4*H)*U.card := by
    induction i with
    | zero =>
      obtain ⟨t,R,_,hr,ht,_⟩ := refine_rank hn hd hslack (rankDegree_mono hq hi)
        (Forest.start hn hdeg) (Nat.zero_le _)
      refine ⟨t,R,hr,ht,?_⟩
      have he := energy_bound (q := q) hn R U
      simpa only [Nat.zero_mul,add_zero,mul_assoc] using Nat.mul_le_mul_left 4 he
    | succ i ih =>
      have hi' : i < L := hi
      obtain ⟨s,P,hp,hs,he⟩ := ih hi'.le
      have hup := hp.raise (rankDegree_mono hq (Nat.le_succ i))
      obtain ⟨t,R,href,hr,ht,hrob⟩ := refine_rank hn hd hslack (rankDegree_mono hq hi) hup hs
      let S := designated P R
      by_cases hg : U.card ≤ 2*(U ∩ cover S).card
      · exfalso
        apply hno
        refine ⟨i,hi',S,?_⟩
        have hS : S ⊆ R := designated_sub ..
        exact {
          pairwise := fun _ ha _ hb hne => hr.pairwise (hS ha) (hS hb) hne
          count := (card_le_card hS).trans (hr.count_bound ht hn hd hslack)
          order := fun _ hb => (hr.local_bounds ht hd hslack (hS hb)).1
          degree := fun _ hb => (hr.local_bounds ht hd hslack (hS hb)).2
          marks := hg
          cross := fun _ hb _ hv => (designated_cross hp hr hb hv).trans (Nat.mul_le_mul_right _ hs)
          robust := fun B hb => hrob B (hS hb) }
      · have hdrop := failed_transition hp hr href ht hn hd hslack hloss hg
        refine ⟨t,R,hr,ht,?_⟩
        rw [Nat.succ_mul i]
        omega
  obtain ⟨_,_,_,_,h⟩ := stage L le_rfl
  change 4*_ + (4*H+1)*U.card ≤ (4*H)*U.card at h
  rw [Nat.add_mul,one_mul] at h
  omega

end EGSolve.Hierarchy
