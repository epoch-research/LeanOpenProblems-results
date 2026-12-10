import Submission.Proof.MateGateCount
import Submission.Proof.SeedAmplifyCharts

/-! Any first two disjoint opposite pairs may be frozen. The exceptional list
for the third pair is adaptive to those two, and is counted in actual sites. -/
namespace MateGate
noncomputable section
open Finset Audit104.PairRoots SeedAmplify MesoPack
open scoped Classical
variable {T : Table} {p h i j : ℂ}

private theorem toChoices {a b z : ℂ} (ab : a ≠ b) (ha : dist z a = 1) (hb : dist z b = 1) : z ∈ choices a b :=
  mem_choices_of_unit ab (by rwa [← dist_eq_norm,dist_comm]) (by rwa [← dist_eq_norm,dist_comm])

def candidates (a b : ℂ × ℂ) := ((choices a.1 a.2) ×ˢ (choices b.1 b.2)).biUnion
  (fun t => if t.1=t.2 then ∅ else choices t.1 t.2)

theorem candidates_card (a b : ℂ × ℂ) : (candidates a b).card ≤ 8 := by
  unfold candidates
  apply (card_biUnion_le_card_mul _ _ 2 (fun t _ => by split <;> first | simp | exact card_choices_le ..)).trans
  rw [card_product]; exact Nat.mul_le_mul_right 2 (Nat.mul_le_mul (card_choices_le ..) (card_choices_le ..))

theorem candidate_of_two {a b : ℂ × ℂ} {s t q : ℂ} (hs : s ∈ choices a.1 a.2) (ht : t ∈ choices b.1 b.2)
    (ne : s ≠ t) (u : dist s q=1) (v : dist t q=1) : q ∈ candidates a b :=
  mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,by simpa only [if_neg ne] using toChoices ne (dist_comm s q ▸ u) (dist_comm t q ▸ v)⟩

private theorem ends_unit (hh : h ∈ star T p) : dist h (ends T.w p h).1=1 ∧ dist h (ends T.w p h).2=1 :=
  ⟨T.dist_of_key (mem_filter.mp hh).1 (mem_erase.mp (mem_ends hh).1).2,
   T.dist_of_key (mem_filter.mp hh).1 (mem_erase.mp (mem_ends hh).2).2⟩

private theorem actual_choice (hh : h ∈ star T p) : h ∈ choices (ends T.w p h).1 (ends T.w p h).2 :=
  toChoices (ends_spec hh).1 (ends_unit hh).1 (ends_unit hh).2

theorem actual_candidate (hh : h ∈ star T p) (hi : i ∈ star T p) (a : Apart T.w p h i) :
    p ∈ candidates (ends T.w p h) (ends T.w p i) := by
  apply candidate_of_two (actual_choice hh) (actual_choice hi) _ (T.dist_of_key (mem_filter.mp hh).1 (mem_filter.mp hh).2)
    (T.dist_of_key (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  rintro rfl; exact disjoint_left.mp a (mem_ends hh).1 (mem_ends hh).1

/-- The actual and reflected sheet exhaust the alternatives, including when
they coincide at a diameter. -/
theorem two_sheets {a b s t : ℂ} (hs : s ∈ choices a b) (ht : t ∈ choices a b) : t=s ∨ t=Sibling a b s := by
  have eq := center_add_swap a b
  rcases mem_choices.mp hs with rfl | rfl <;> rcases mem_choices.mp ht with rfl | rfl <;>
    first | exact Or.inl rfl | right; unfold Sibling; linear_combination eq

def compatible (T : Table) (p q : ℂ) := (star T p).filter fun z => dist z q=1 ∨ ‖q-siblingAt T p z‖=1

/-- A false pivot can use the ACTUAL (not the sibling) center at ≤2 sites. -/
theorem shared_actual (T : Table) {p q : ℂ} (ne : q ≠ p) : ((star T p).filter fun z => dist z q=1).card ≤ 2 := by
  apply (card_le_card (t := choices p q) ?_).trans (card_choices_le ..)
  intro z hz; obtain ⟨hh,hq⟩ := mem_filter.mp hz; exact toChoices ne.symm (T.dist_of_key (mem_filter.mp hh).1 (mem_filter.mp hh).2) hq

theorem compatible_card (T : Table) {p q : ℂ} (ne : q ≠ p) : (compatible T p q).card ≤ maxMates T p+2 := by
  rw [compatible,filter_or]; exact (card_union_le ..).trans ((Nat.add_le_add (shared_actual T ne) (le_maxMates T p q ne)).trans_eq (Nat.add_comm ..))

theorem completion_lists {q : ℂ} (hj : j ∈ star T p) (H : Completes (inputs T.w p h i j) q) :
    q ∈ candidates (ends T.w p h) (ends T.w p i) ∧ j ∈ compatible T p q := by
  obtain ⟨c,inj,hc⟩ := H
  have a := hc 0; have b := hc 1; have d := hc 2
  refine ⟨candidate_of_two (s := c 0) (t := c 1) (toChoices a.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
    (toChoices b.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) (inj.ne (by decide)) a.2.2.2.1 b.2.2.2.1,mem_filter.mpr ⟨hj,?_⟩⟩
  have hd : c 2 ∈ choices (ends T.w p j).1 (ends T.w p j).2 := toChoices d.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2
  rcases two_sheets (actual_choice hj) hd with eq | eq
  · exact Or.inl (eq ▸ d.2.2.2.1)
  · right; change ‖q-Sibling _ _ _‖=1; rw [← eq,← dist_eq_norm,dist_comm]; exact d.2.2.2.1

/-- Quantitative selection: at most seven false mate lists, and at most eight
marks touching previously used partners. A positive remaining list suffices. -/
theorem unresolved_le (hh : h ∈ star T p) (hi : i ∈ star T p) (a : Apart T.w p h i) :
    ((star T p).filter (fun j => ¬Identifies T.w p h i j)).card ≤ 7*(maxMates T p+2)+8 := by
  let D := (candidates (ends T.w p h) (ends T.w p i)).erase p
  have hd : D.card ≤ 7 := by dsimp only [D]; rw [card_erase_of_mem (actual_candidate hh hi a)]; have := candidates_card (ends T.w p h) (ends T.w p i); omega
  let Z := opp T.w p h ∪ opp T.w p i
  have size {x : ℂ} (hx : x ∈ star T p) : (opp T.w p x).card ≤ 2 := (ends_spec hx).2 ▸ Finset.card_le_two
  let B := (star T p).filter fun j => ¬Disjoint (opp T.w p j) Z
  have hb : B.card ≤ 8 := (blocked _ Z Subset.rfl).trans (Nat.mul_le_mul_left 2 ((card_union_le ..).trans (Nat.add_le_add (size hh) (size hi))))
  let A := D.biUnion (compatible T p)
  have ha : A.card ≤ 7*(maxMates T p+2) := (card_biUnion_le_card_mul _ _ _ (fun q hq => compatible_card T (mem_erase.mp hq).1)).trans (Nat.mul_le_mul_right _ hd)
  apply (card_le_card (t := A ∪ B) ?_).trans ((card_union_le ..).trans (Nat.add_le_add ha hb))
  intro j hj; obtain ⟨hj,hno⟩ := mem_filter.mp hj; by_contra notin
  have nz : Disjoint (opp T.w p j) Z := by by_contra hn; exact notin (mem_union_right _ (mem_filter.mpr ⟨hj,hn⟩))
  have b := (disjoint_union_right.mp nz).1.symm; have c := (disjoint_union_right.mp nz).2.symm
  apply hno; refine ⟨b,c,fun q => ⟨fun H => ?_,fun eq => by subst q; exact actual_completion hh hi hj a b c⟩⟩
  by_contra ne; obtain ⟨hD,hA⟩ := completion_lists hj H
  exact notin (mem_union_left _ (mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨ne,hD⟩,hA⟩))

theorem exists_third (hh : h ∈ star T p) (hi : i ∈ star T p) (a : Apart T.w p h i)
    (many : 7*(maxMates T p+2)+8 < (star T p).card) : ∃ j ∈ star T p, Identifies T.w p h i j := by
  have hu := unresolved_le hh hi a
  by_contra! no
  rw [filter_eq_self.mpr no] at hu; omega

/-- The static counting input of SeedAmplify now follows from packet power
alone (indeed, density isn't needed for pricing the exceptions). -/
theorem few_unresolved {k C : ℕ} (hk : 0<k) (power : PacketPower k C) : FewUnresolved := by
  intro d hd ε hε
  obtain ⟨n,cut⟩ := maximal_mates_small hk power (ε*d/100) (by positivity)
  obtain ⟨q,hq⟩ := exists_nat_gt (800/d)
  refine ⟨max n q,?_⟩; intro T hn _
  let v := vol T
  have large : 800 ≤ d*v := by
    have h : 800/d ≤ v := hq.le.trans (Nat.cast_le.mpr (by omega))
    simpa [mul_comm] using (div_le_iff₀ hd).mp h
  have pos : 0 < d*v/100 := by linarith
  let E := T.pins.filter fun p => d*v/100 < (maxMates T p:ℝ)
  have he : E ⊆ T.pins := filter_subset ..
  refine ⟨E,he,?_,?_⟩
  · have lo : (E.card:ℝ)*(d*v/100) ≤ ∑ p ∈ T.pins,(maxMates T p:ℝ) := calc
      _ = ∑ _ ∈ E,d*v/100 := by simp
      _ ≤ ∑ p ∈ E,(maxMates T p:ℝ) := sum_le_sum fun _ hp => (mem_filter.mp hp).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)
    have hi := lo.trans (cut T (by omega)); apply le_of_mul_le_mul_right (a := d*v/100) _ pos
    change _ ≤ ε*v*(d*v/100); change _ ≤ ε*d/100*v^2 at hi; linarith only [hi]
  · intro p hp h hh i hi a; have bound : (maxMates T p:ℝ) ≤ d*v/100 := by
      by_contra! no; exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,no⟩)
    have hu := Nat.cast_le (α := ℝ).mpr (unresolved_le hh hi a); push_cast at hu; change _ ≤ d*v/8; linarith only [bound,large,hu]
end
end MateGate
