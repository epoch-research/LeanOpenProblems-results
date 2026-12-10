import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Three samples for an oriented relation on physical vertices
All three line positions may repeat. Removing first coordinates of bad triples
thus also handles every point of degree one or two, without a padding argument.
-/
namespace Erdos713.Hereditary
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

abbrev Tri (V : Type*) := V × V × V
def tripleSet (s : Finset V) := s ×ˢ (s ×ˢ s)
def All3 (p : V → Prop) (t : Tri V) := p t.1 ∧ p t.2.1 ∧ p t.2.2

def hubs3 (s : Finset V) (R : V → V → Prop) (a b c : V) := s.filter fun x => R x a ∧ R x b ∧ R x c

def rowMass (s : Finset V) (R : V → V → Prop) := ∑ x ∈ s, (s.filter (R x)).card

theorem card_tripleSet (s : Finset V) : (tripleSet s).card = s.card^3 := by simp [tripleSet]; ring

private theorem swap_fibres {X Y : Type*} (s : Finset X) (t : Finset Y) (r : X → Y → Prop) :
    ∑ x ∈ s, (t.filter (r x)).card = ∑ y ∈ t, (s.filter (fun x => r x y)).card := by
  simp_rw [card_filter]; rw [sum_comm]

private theorem sum_cube_le (s : Finset V) (f : V → ℕ) :
    (∑ x ∈ s, f x)^3 ≤ s.card^2 * ∑ x ∈ s, (f x)^3 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := fun x => (f x : ℝ)) (p := 3) s
    (by norm_num) (fun _ _ => Nat.cast_nonneg _)
  have pow3 (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := Real.rpow_natCast x 3
  simp only [pow3,show (3:ℝ)-1=2 by norm_num,Real.rpow_two] at h
  exact_mod_cast h

/-- Integer form of three-sample dependent random choice. No coloring,
ambient `Fintype`, simple-graph structure, or maximum degree is assumed. -/
theorem drc_triples (s : Finset V) (R : V → V → Prop) (k m : ℕ)
    (hr : (k^3 + m)*s.card^5 < (rowMass s R)^3) :
    ∃ S ⊆ s, m ≤ S.card ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      k ≤ (hubs3 s R a b c).card := by
  let T := tripleSet s
  let A := fun h : Tri V => s.filter fun z => All3 (fun u => R u z) h
  let H := fun l : Tri V => hubs3 s R l.1 l.2.1 l.2.2
  let bad := T.filter fun l => (H l).card < k
  let D := fun h : Tri V => bad.filter fun l => All3 (· ∈ A h) l
  let deg := fun z => (s.filter fun u => R u z).card
  have allcount : ∑ h ∈ T, (A h).card = ∑ z ∈ s, (deg z)^3 := by
    unfold A; rw [swap_fibres]; apply sum_congr rfl; intro z _
    rw [← card_tripleSet]; apply congrArg card; ext h
    simp [T,tripleSet,All3]; tauto
  have badcount : ∑ h ∈ T, (D h).card ≤ s.card^3*k^3 := by
    unfold D; rw [swap_fibres]
    calc
      _ ≤ ∑ _l ∈ bad, k^3 := by
        apply sum_le_sum; intro l hl
        obtain ⟨hlT,hlk⟩ := mem_filter.mp hl
        have eq : (T.filter fun h => All3 (· ∈ A h) l) = tripleSet (H l) := by
          have Amem (u : Tri V) (z : V) : z ∈ A u ↔ z ∈ s ∧ R u.1 z ∧ R u.2.1 z ∧ R u.2.2 z := mem_filter
          ext h; simp only [T,tripleSet,All3,Amem,H,hubs3,mem_product,mem_filter] at hlT ⊢; tauto
        rw [eq,card_tripleSet]; exact Nat.pow_le_pow_left hlk.le _
      _ ≤ _ := by simp only [sum_const,smul_eq_mul]; apply Nat.mul_le_mul_right; rw [← card_tripleSet]; exact card_filter_le _ _
  have cubeBound : (rowMass s R)^3 ≤ s.card^2 * ∑ h ∈ T, (A h).card := by
    unfold rowMass; rw [swap_fibres,allcount]; exact sum_cube_le s deg
  obtain ⟨h,_,hgood⟩ : ∃ h ∈ T, (D h).card + m ≤ (A h).card := by
    by_contra! hn
    have htotal : ∑ h ∈ T, (A h).card ≤ ∑ h ∈ T, ((D h).card + m) := sum_le_sum fun h hh => (hn h hh).le
    rw [sum_add_distrib,sum_const,smul_eq_mul,show T.card = s.card^3 from card_tripleSet s] at htotal
    apply hr.not_ge; calc
      _ ≤ _ := cubeBound
      _ ≤ s.card^2 * (s.card^3*k^3 + s.card^3*m) := Nat.mul_le_mul_left _ (htotal.trans (Nat.add_le_add_right badcount _))
      _ = _ := by ring
  let victims := (D h).image Prod.fst
  let S := A h \ victims
  have hv : victims.card ≤ (D h).card := card_image_le
  have ht : m ≤ S.card := by have := card_le_card_sdiff_add_card (s := A h) (t := victims); dsimp [S]; omega
  have hAs : A h ⊆ s := filter_subset _ _
  have hs : S ⊆ A h := sdiff_subset
  refine ⟨S,hs.trans hAs,ht,?_⟩; intro a ha b hb c hc
  by_contra! hsmall
  have lbad : (a,b,c) ∈ bad := mem_filter.mpr ⟨mem_product.mpr ⟨hAs (hs ha), mem_product.mpr ⟨hAs (hs hb),hAs (hs hc)⟩⟩,hsmall⟩
  have here : (a,b,c) ∈ D h := mem_filter.mpr ⟨lbad,hs ha,hs hb,hs hc⟩
  exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨(a,b,c),here,rfl⟩)

/-- Place all singleton lines, then all hubs, in **one** injection. `pat`
gives three flags per hub, allowing repetitions and extra flags. -/
theorem drc_assign {P L : Type*} [Fintype P] [Fintype L] (s : Finset V)
    (R : V → V → Prop) (pat : P → Tri L)
    (hr : ((Fintype.card P + Fintype.card L)^3 + Fintype.card L)*s.card^5 < (rowMass s R)^3) :
    ∃ C : P ⊕ L ↪ V, (∀ v, C v ∈ s) ∧ ∀ p, All3 (fun l => R (C (.inl p)) (C (.inr l))) (pat p) := by
  obtain ⟨S,hSs,hL,good⟩ := drc_triples s R _ _ hr
  obtain ⟨line,hin⟩ := Function.Embedding.exists_of_card_le_finset hL
  have hline (l : L) : line l ∈ S := hin ⟨l,rfl⟩
  let occupied := univ.map line
  let B := fun p => hubs3 s R (line (pat p).1) (line (pat p).2.1) (line (pat p).2.2)
  let opts := fun p => B p \ occupied
  have hc (p : P) : Fintype.card P ≤ (opts p).card := by
    have h := good _ (hline (pat p).1) _ (hline (pat p).2.1) _ (hline (pat p).2.2)
    change Fintype.card P + Fintype.card L ≤ (B p).card at h
    have h' := card_le_card_sdiff_add_card (s := B p) (t := occupied)
    change _ ≤ (opts p).card + occupied.card at h'
    have ho : occupied.card = Fintype.card L := by simp [occupied]
    omega
  obtain ⟨hub,hi,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective (t := opts)).mp (by
    intro T; rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp
    · exact (card_le_univ T).trans ((hc p).trans (card_le_card (subset_biUnion_of_mem opts hp))))
  have rules (p : P) := mem_filter.mp (mem_sdiff.mp (hm p)).1
  have sep (p : P) (l : L) : hub p ≠ line l := fun he => (mem_sdiff.mp (hm p)).2 (mem_map.mpr ⟨l,mem_univ _,he.symm⟩)
  let C : P ⊕ L ↪ V := ⟨Sum.elim hub line, by
    rintro (p|l) (q|m) he
    · exact congrArg Sum.inl (hi he)
    · exact (sep p m he).elim
    · exact (sep q l he.symm).elim
    · exact congrArg Sum.inr (line.injective he)⟩
  refine ⟨C,?_,fun p => (rules p).2⟩
  rintro (p|l)
  · exact (rules p).1
  · exact hSs (hline l)

end
end Erdos713.Hereditary
