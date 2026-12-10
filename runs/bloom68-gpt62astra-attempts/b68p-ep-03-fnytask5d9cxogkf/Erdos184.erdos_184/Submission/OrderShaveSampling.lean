import Submission.OrderShaveHitting
import Submission.OrderShaveLayers

/-! Sample the neighbours and all the large layer-predecessor sets simultaneously.  The
exponents are deliberately loose: the goal is a polynomial saving, not its optimal power. -/
namespace EG.OrderTools
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem pow_mono_exp {x i j : ℕ} (hx : 0 < x) (hij : i ≤ j) : x^i ≤ x^j := Nat.pow_le_pow_right hx hij

theorem add_pow_bound {x i a b : ℕ} (hx : 2 ≤ x) (ha : a ≤ x^i) (hb : b ≤ x^i) :
    a+b ≤ x^(i+1) := by
  rw [pow_succ']; exact (Nat.add_le_add ha hb).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ hx)

theorem prod_pow_bound {x i j a b : ℕ} (ha : a ≤ x^i) (hb : b ≤ x^j) :
    a*b ≤ x^(i+j) := by rw [pow_add]; exact Nat.mul_le_mul ha hb

/-- The finite family of predecessor sets.  One extra query per root includes its entire
neighbour set, so that both first and last links of a connector touch the reservoir. -/
def queries (E : Ed V) (S : Finset V) (t L : ℕ) :=
  S.biUnion (fun a => insert (nbr E a ∩ S)
    ((range (L+1)).biUnion (fun i => S.image (fun z => nbr E z ∩ layers E S t a i))))

private theorem query_sub {E : Ed V} {S : Finset V} {t L : ℕ} {B : Finset V}
    (h : B ∈ queries E S t L) : B ⊆ S := by
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
  rcases mem_insert.mp h with rfl | h
  · exact inter_subset_right
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact inter_subset_right.trans (layers_sub ..)

private theorem query_card (E : Ed V) (S : Finset V) (t L : ℕ) :
    (queries E S t L).card ≤ S.card * ((L+1)*S.card + 1) := by
  apply (card_biUnion_le).trans
  apply (sum_le_sum (g := fun _ => (L+1)*S.card+1) ?_).trans_eq (by simp)
  intro a _
  apply (card_insert_le ..).trans; apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  exact (sum_le_sum (g := fun _ => S.card) (fun i _ => card_image_le)).trans_eq (by simp)

def Hits (E : Ed V) (S U : Finset V) (t L q : ℕ) : Prop :=
  (∀ a ∈ S, q ≤ ((nbr E a ∩ S) ∩ U).card) ∧
  ∀ a ∈ S, ∀ i ≤ L, ∀ z ∈ S, t ≤ (nbr E z ∩ layers E S t a i).card →
    q ≤ ((nbr E z ∩ layers E S t a i) ∩ U).card

/-- The deterministic reservoir. We work with `n ≤ x^100` throughout. -/
theorem sample_layers {E : Ed V} {S : Finset V} {x : ℕ} (hx : 1000 ≤ x)
    (hn : S.card ≤ x^100) (hn' : 2 ≤ S.card) (he : Expands E S (x^97)) :
    ∃ U ⊆ S, U.card ≤ x^99 ∧ Hits E S U (x^92) (x^8+1) (x^61) := by
  classical
  have hx0 : 0 < x := by omega
  have hx2 : 2 ≤ x := by omega
  let L := x^8+1
  let Q := queries E S (x^92) L
  let F := Q.filter (fun B => x^92 ≤ B.card)
  have h1 (i : ℕ) : 1 ≤ x^i := Nat.one_le_pow _ _ hx0
  have hL : L+1 ≤ x^9 := by
    change x^8+1+1 ≤ x^9
    have ht : 2 ≤ x^8 := hx2.trans (by simpa using (pow_mono_exp (i := 1) (j := 8) hx0 (by decide)))
    exact (by simpa only [Nat.add_assoc] using (add_pow_bound hx2 (a := x^8) (b := 2) (le_refl _) ht))
  have hcF : F.card ≤ x^210 := by
    refine (card_filter_le ..).trans ((query_card ..).trans (prod_pow_bound (j := 110) hn ?_))
    exact add_pow_bound hx2 (i := 109) (prod_pow_bound hL hn) (h1 _)
  have hm : F.card < 2^(210*x) := by
    refine hcF.trans_lt ?_
    rw [Nat.mul_comm 210 x,pow_mul]; exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  have hmk : (210*x)*x^9 ≤ x^11 := by
    apply prod_pow_bound (i := 2) (j := 9) _ (le_refl _)
    rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have hbudget := prod_pow_bound (le_refl (x^61)) hmk
  have hlarge : x^91 + x^61*((210*x)*x^9) ≤ x^92 :=
    add_pow_bound hx2 (le_refl _) (hbudget.trans (pow_mono_exp hx0 (by decide)))
  obtain ⟨U,hU,hUc,hHit⟩ := multi_hit (b := x^91) (k := x^9) (q := x^61)
    (pow_pos hx0 _) (pow_pos hx0 _) (by simpa only [← pow_add] using hn) hm
    (fun B hB => ⟨query_sub (Finset.mem_filter.mp hB).1,hlarge.trans (Finset.mem_filter.mp hB).2⟩)
  refine ⟨U,hU,hUc.trans (hbudget.trans (pow_mono_exp hx0 (by decide))),?_,?_⟩
  · intro a ha
    apply hHit; apply mem_filter.mpr
    exact ⟨mem_biUnion.mpr ⟨a,ha,mem_insert_self ..⟩,
      (pow_mono_exp (i := 92) (j := 97) hx0 (by decide)).trans (min_nbr he hn' ha)⟩
  · intro a ha i hi z hz hlarge
    apply hHit; apply mem_filter.mpr
    exact ⟨mem_biUnion.mpr ⟨a,ha,mem_insert_of_mem (mem_biUnion.mpr
      ⟨i,mem_range.mpr (by omega),mem_image_of_mem _ hz⟩)⟩,hlarge⟩

end EG.OrderTools
