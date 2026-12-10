import FormalConjecturesUtil

/-!
# A finite maximal inequality for lattice squares, and stationary transference

All squares have integer radius and use the sup norm.  We first prove a greedy
covering lemma on finite sets, then bound bad centers in any finite window.
Finally we average translated bad-center counts under a stationary action.
-/

namespace Erdos101.SquareMax

open Finset MeasureTheory
open scoped ENNReal BigOperators

abbrev Pt := ℤ × ℤ

def sq (z : Pt) (r : ℕ) : Finset Pt :=
  Icc (z.1-(r:ℤ)) (z.1+r) ×ˢ Icc (z.2-(r:ℤ)) (z.2+r)

@[simp] theorem mem_sq {x z : Pt} {r : ℕ} : x ∈ sq z r ↔
    (z.1-(r:ℤ) ≤ x.1 ∧ x.1 ≤ z.1+r) ∧ (z.2-(r:ℤ) ≤ x.2 ∧ x.2 ≤ z.2+r) := by
  simp [sq]

@[simp] theorem card_sq (z : Pt) (r : ℕ) : (sq z r).card = (2*r+1)^2 := by
  simp only [sq,card_product,Int.card_Icc]
  rw [pow_two]; congr 1 <;> omega

private theorem shrink_meet {c d : Pt} {p q : ℕ} (hp : p ≤ q)
    (h : ¬Disjoint (sq c p) (sq d q)) : c ∈ sq d (2*q) := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  simp only [mem_sq] at hx hy ⊢
  push_cast; omega

private theorem sq_inside {c d e : Pt} {r R L : ℕ} (h : c ∈ sq d R) (hr : r ≤ L)
    (he : e ∈ sq c r) : e ∈ sq d (R+L) := by
  simp only [mem_sq] at h he ⊢
  push_cast; omega

private theorem greedy (r : Pt → ℕ) (s : Finset Pt) : ∃ D ⊆ s,
    (↑D : Set Pt).PairwiseDisjoint (fun z => sq z (r z)) ∧
    s.card ≤ 4 * ∑ z ∈ D, (sq z (r z)).card := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s; exact ⟨∅,by simp,by simp,by simp⟩
    obtain ⟨c,hc,Hc⟩ := exists_max_image s r h
    let B := fun z => sq z (r z)
    let T := s.filter fun z => Disjoint (B z) (B c)
    have cc : c ∉ T := by
      intro he
      have hself : c ∈ B c := by simp [B]
      exact (Finset.disjoint_left.mp (mem_filter.mp he).2) hself hself
    have hT : T ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset .., fun he => cc (he ▸ hc)⟩
    obtain ⟨D,hD,hd,H⟩ := ih T hT
    refine ⟨insert c D, insert_subset hc (hD.trans hT.subset), ?_, ?_⟩
    · rw [coe_insert,Set.pairwiseDisjoint_insert]
      exact ⟨hd,fun j hj _ => ((mem_filter.mp (hD hj)).2).symm⟩
    have hcD : c ∉ D := fun hd => cc (hD hd)
    rw [sum_insert hcD,mul_add]
    have hcard := card_filter_add_card_filter_not (s := s) (fun z => Disjoint (B z) (B c))
    have hsmall : (s.filter fun z => ¬ Disjoint (B z) (B c)).card ≤ (sq c (2*r c)).card := by
      apply card_le_card
      intro z hz
      exact shrink_meet (Hc z (mem_filter.mp hz).1) (mem_filter.mp hz).2
    change T.card + _ = s.card at hcard
    simp only [card_sq] at *
    have hx : (2*(2*r c)+1)^2 ≤ 4*(2*r c+1)^2 := by ring_nf; omega
    omega

theorem finite_max (g : Pt → ℝ≥0∞) (centers domain : Finset Pt) (r : Pt → ℕ) (t : ℝ≥0∞)
    (inside : ∀ c ∈ centers, sq c (r c) ⊆ domain)
    (large : ∀ c ∈ centers, t*(sq c (r c)).card ≤ ∑ x ∈ sq c (r c), g x) :
    t*centers.card ≤ 4*∑ x ∈ domain, g x := by
  classical
  obtain ⟨D,hD,hd,H⟩ := greedy r centers
  have Bsub : (D.biUnion fun c => sq c (r c)) ⊆ domain := fun _ he =>
    let ⟨c,hc,hx⟩ := mem_biUnion.mp he; inside c (hD hc) hx
  calc
    _ ≤ t*(4*∑ c ∈ D, ((sq c (r c)).card : ℝ≥0∞)) := mul_le_mul_of_nonneg_left (by exact_mod_cast H) (by simp)
    _ = 4*(∑ c ∈ D, t*(sq c (r c)).card) := by simp [mul_left_comm, mul_sum]
    _ ≤ 4*(∑ c ∈ D, ∑ x ∈ sq c (r c), g x) := by gcongr with c hc; exact large c (hD hc)
    _ ≤ _ := by rw [← sum_biUnion hd]; gcongr

theorem sum_sq {E : Type*} [AddCommMonoid E] (f : Pt → E) (c : Pt) (r : ℕ) :
    ∑ x ∈ sq c r, f x = ∑ y ∈ sq 0 r, f (y+c) := by
  apply sum_bij (fun x _ => x-c)
  · intro x hx
    simp only [mem_sq] at hx ⊢
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub]
    omega
  · intro x _ y _ he; simpa using he
  · intro y hy
    refine ⟨y+c,?_,add_sub_cancel_right ..⟩
    simp only [mem_sq, Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,Prod.fst_add,Prod.snd_add] at hy ⊢
    omega
  · intro x hx; simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def orb (T : Pt → Ω → Ω) (g : Ω → ℝ≥0∞) (r : ℕ) (x : Ω) : ℝ≥0∞ :=
  ∑ z ∈ sq 0 r, g (T z x)

private def Bset (T : Pt → Ω → Ω) (g : Ω → ℝ≥0∞) (t : ℝ≥0∞) (N : ℕ) : Set Ω :=
  {x | ∃ r ≤ N, t*(sq 0 r).card < orb T g r x}

private theorem measurable_Bset (T : Pt → Ω → Ω) (hT : ∀ z, Measurable (T z))
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0∞) (N : ℕ) :
    MeasurableSet (Bset T g t N) := by
  have eq : Bset T g t N = ⋃ r ∈ Set.Iic N, {x | t*(sq 0 r).card < orb T g r x} := by
    ext x; simp [Bset]
  rw [eq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun r _ => measurableSet_lt measurable_const
    ((sq 0 r).measurable_sum fun z _ => hg.comp (hT z))

private theorem bounded_stationary_max (T : Pt → Ω → Ω)
    (hadd : ∀ z c x, T z (T c x) = T (z+c) x) (hT : ∀ z, MeasurePreserving (T z) μ μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0∞) (N : ℕ) :
    t*μ (Bset T g t N) ≤ 16* ∫⁻ x, g x ∂μ := by
  classical
  let s := sq (0:Pt) N
  let u := sq (0:Pt) (N+N)
  let B := Bset T g t N
  have hB : MeasurableSet B := measurable_Bset T (fun z => (hT z).measurable) hg t N
  let F := fun x : Ω => B.indicator (fun _ => (1:ℝ≥0∞)) x
  have hF : Measurable F := measurable_const.indicator hB
  have hFsum : Measurable (fun x => ∑ c ∈ s, F (T c x)) := s.measurable_sum (fun c _ => hF.comp (hT c).measurable)
  have hGsum : Measurable (fun x => ∑ z ∈ u, g (T z x)) := u.measurable_sum (fun c _ => hg.comp (hT c).measurable)
  have H (x : Ω) : t*(∑ c ∈ s, F (T c x)) ≤ 4*∑ z ∈ u, g (T z x) := by
    let centers := s.filter (fun c => T c x ∈ B)
    have h (c : Pt) (hc : c ∈ centers) : ∃ r ≤ N, t*(sq 0 r).card < orb T g r (T c x) := (mem_filter.mp hc).2
    choose! r hle hbad using h
    have HI (c : Pt) (hc : c ∈ centers) : sq c (r c) ⊆ u :=
      fun y hy => sq_inside (mem_filter.mp hc).1 (hle c hc) hy
    have HL (c : Pt) (hc : c ∈ centers) : t*(sq c (r c)).card ≤ ∑ z ∈ sq c (r c), g (T z x) := by
      simpa only [orb,card_sq,hadd,sum_sq (c := c)] using (hbad c hc).le
    convert finite_max (fun z => g (T z x)) centers u r t HI HL using 2
    simp [F,Set.indicator_apply,centers]
  have hbval : (∫⁻ x, F x ∂μ) = μ B := by simp [F,lintegral_indicator_const hB]
  have hS : t*(s.card*(μ B)) ≤ 4*(u.card*(∫⁻ x, g x ∂μ)) := by
    have h := lintegral_mono (μ := μ) H
    rw [lintegral_const_mul _ hFsum,lintegral_const_mul _ hGsum,
      lintegral_finsetSum s (f := fun a x => F (T a x)) (fun a _ => hF.comp (hT a).measurable),
      lintegral_finsetSum u (f := fun a x => g (T a x)) (fun a _ => hg.comp (hT a).measurable)] at h
    simpa only [(hT _).lintegral_comp hF,(hT _).lintegral_comp hg,hbval,sum_const,nsmul_eq_mul] using h
  have hU : (u.card : ℝ≥0∞) ≤ 4*s.card := by
    have hnat : u.card ≤ 4*s.card := by simp only [u,s,card_sq]; ring_nf; omega
    exact_mod_cast hnat
  have hs0 : (s.card : ℝ≥0∞) ≠ 0 := by simp [s]
  apply (ENNReal.mul_le_mul_iff_right hs0 (ENNReal.natCast_ne_top _)).mp
  calc
    _ = t*(s.card*μ B) := by ac_rfl
    _ ≤ _ := hS
    _ ≤ 4*((4*s.card)*(∫⁻ x, g x ∂μ)) := by gcongr
    _ = _ := by ring

theorem stationary_max (T : Pt → Ω → Ω) (hadd : ∀ z c x, T z (T c x) = T (z+c) x)
    (hT : ∀ z, MeasurePreserving (T z) μ μ) {g : Ω → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0∞) :
    t*μ {x | ∃ r : ℕ, t*(sq 0 r).card < orb T g r x} ≤ 16*∫⁻ x, g x ∂μ := by
  have eq : {x | ∃ r : ℕ, t*(sq 0 r).card < orb T g r x} = ⋃ N, Bset T g t N := by
    ext x; simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Bset]
    exact ⟨fun ⟨r,h⟩ => ⟨r,r,le_rfl,h⟩,fun ⟨_,r,_,h⟩ => ⟨r,h⟩⟩
  have mono : Monotone (Bset T g t) := fun _ _ h _ ⟨r,hr,H⟩ => ⟨r,hr.trans h,H⟩
  rw [eq,mono.measure_iUnion,ENNReal.mul_iSup]
  exact iSup_le (bounded_stationary_max T hadd hT hg t)

open Filter
open scoped Topology

end Erdos101.SquareMax
