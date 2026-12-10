import Submission.Proof713.AliasUIPeel

/-! A deterministic seven-anchor count. In a hub of degree `d`, ignore anchors
of degree above `q*d`. A row with more than `d/q` eligible rich anchors still
has at least `d/(2q)` choices after six distinct anchors have been used.
Double counting repeatedly chooses a column preserving at least `1/(2q)` of
the current rows. No probability, random cut, or bound on maximum degree is needed. -/
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasUI
open Alias Erdos713.Seq
variable {V : Type*}

private lemma sum_fibers (A T : Finset V) (r : V → Finset V) (hr : ∀ x ∈ T, r x ⊆ A) :
    (∑ x ∈ T, (r x).card) = ∑ y ∈ A, (T.filter fun x => y ∈ r x).card := by
  classical
  calc
    _ = ∑ x ∈ T, ∑ y ∈ A, if y ∈ r x then 1 else 0 := by
      apply sum_congr rfl; intro x hx
      simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr (hr x hx)]
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

private lemma extract_seven (A X : Finset V) (r : V → Finset V) (q : ℕ)
    (hq : 0 < q) (hd : 14*q ≤ A.card) (hn : X.Nonempty)
    (hr : ∀ x ∈ X, r x ⊆ A) (hwide : ∀ x ∈ X, A.card < q * (r x).card) :
    ∃ s t : Finset V, s.card = 7 ∧ t ⊆ X ∧ t.Nonempty ∧
      X.card ≤ (2*q)^7 * t.card ∧ ∀ x ∈ t, s ⊆ r x := by
  classical
  suffices aux : ∀ k ≤ 7, ∃ s t : Finset V, s.card = k ∧ t ⊆ X ∧ t.Nonempty ∧
      X.card ≤ (2*q)^k * t.card ∧ ∀ x ∈ t, s ⊆ r x from aux 7 le_rfl
  intro k; induction k with
  | zero => intro _; exact ⟨∅,X,by simp [hn]⟩
  | succ k ih =>
    intro hk
    obtain ⟨s,t,hs,ht,htn,hcnt,hst⟩ := ih (by omega)
    let r' (x : V) := r x \ s
    let col (y : V) := t.filter (fun x => y ∈ r' x)
    have hr' x (hx : x ∈ t) : r' x ⊆ A := sdiff_subset.trans (hr x (ht hx))
    have hroom (x) (hx : x ∈ t) : A.card ≤ 2*q*(r' x).card := by
      have hc : (r x ∩ s).card ≤ 7 := (card_le_card inter_subset_right).trans (by omega)
      have eq := card_sdiff_add_card_inter (r x) s
      have he : (r x).card ≤ (r' x).card + 7 := by dsimp [r']; omega
      have h := (hwide x (ht hx)).trans_le (Nat.mul_le_mul_left q he)
      rw [mul_add, mul_comm q 7] at h; rw [mul_assoc]; omega
    have hdpos : 0 < A.card := by omega
    obtain ⟨y,hy,hmax⟩ := exists_max_image A (fun y => (col y).card) (card_pos.mp hdpos)
    have adv : t.card ≤ 2*q*(col y).card := by
      apply Nat.le_of_mul_le_mul_right (c := A.card) _ hdpos
      calc
        _ = ∑ _ ∈ t, A.card := by simp
        _ ≤ ∑ x ∈ t, 2*q*(r' x).card := sum_le_sum hroom
        _ = 2*q * ∑ u ∈ A, (col u).card := by rw [←mul_sum, sum_fibers A t r' hr']
        _ ≤ 2*q*(A.card*(col y).card) :=
          Nat.mul_le_mul_left _ (sum_le_card_nsmul A _ _ hmax)
        _ = _ := by ac_rfl
    have hcol : (col y).Nonempty := card_pos.mp (by
      have := card_pos.mpr htn; by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at adv; omega)
    obtain ⟨x,hx⟩ := hcol
    have fresh : y ∉ s := (mem_sdiff.mp (mem_filter.mp hx).2).2
    refine ⟨insert y s,col y,by simp [fresh, hs], (filter_subset _ _).trans ht, ⟨x,hx⟩, ?_, ?_⟩
    · calc X.card ≤ (2*q)^k * t.card := hcnt
           _ ≤ (2*q)^k * (2*q*(col y).card) := Nat.mul_le_mul_left _ adv
           _ = _ := by rw [pow_succ]; ac_rfl
    · intro z hz; rcases mem_filter.mp hz with ⟨hzt,hzy⟩
      exact insert_subset (mem_sdiff.mp hzy).1 (hst z hzt)

/-- A cutoff depending only on the reciprocal accuracy parameter `q`. -/
def cutoff (q : ℕ) : ℕ := 87 + 86*7*q*(q*(2*q)^7)

variable [Fintype V]

private theorem wide_bound (G : SimpleGraph V) (hf : H.Free G) (A : Finset V)
    (r : V → Finset V) (q : ℕ) (hq : 0 < q) (hsub : ∀ x, r x ⊆ A)
    (hr : ∀ x y, y ∈ r x → cutoff q ≤ cd G y x ∧ (nbr G y).card ≤ q*A.card) :
    q * (A.filter fun x => A.card < q*(r x).card).card ≤ A.card + 14*q^2 := by
  classical
  let X := A.filter fun x => A.card < q*(r x).card
  change q*X.card ≤ _
  by_cases hlarge : 14*q ≤ A.card
  · suffices h : q*X.card ≤ A.card by omega
    by_contra! h
    have hxn : X.Nonempty := card_pos.mp (by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h; omega)
    obtain ⟨s,t,hs,_,htn,hcnt,hst⟩ := extract_seven A X r q hq hlarge hxn
      (fun x _ => hsub x) (fun _ hx => (mem_filter.mp hx).2)
    let e : I ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s |>.trans hs)).symm
    let a (i : I) : V := e i
    have ha : Injective a := Subtype.val_injective.comp e.injective
    have has (i) : a i ∈ s := (e i).property
    have hh (x) (hx : x ∈ t) (i) := hr x (a i) (hst x hx (has i))
    have peel := seven_peel G hf a ha t (cutoff q) (fun x hx i => (hh x hx i).1)
    obtain ⟨z,hz⟩ := htn
    have bound : (∑ i, (nbr G (a i)).card) ≤ 7 * (q*A.card) := by
      simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
        sum_le_card_nsmul univ (fun i => (nbr G (a i)).card) _ (fun i _ => (hh z hz i).2)
    have dsmall : A.card ≤ (q*(2*q)^7)*t.card := by
      rw [mul_assoc]; exact h.le.trans (Nat.mul_le_mul_left _ hcnt)
    have lim : t.card * cutoff q ≤ t.card * (86 + 86*7*q*(q*(2*q)^7)) := calc
      _ ≤ 86 * (t.card + ∑ i, (nbr G (a i)).card) := peel
      _ ≤ 86 * (t.card + 7*(q*((q*(2*q)^7)*t.card))) := by
        gcongr; exact bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dsmall))
      _ = _ := by ring
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (show 86 + _ < cutoff q by unfold cutoff; omega)
      (card_pos.mpr ⟨z,hz⟩))) lim
  · have hcard : X.card ≤ A.card := card_filter_le ..
    have h := Nat.mul_le_mul_left q (hcard.trans (le_of_not_ge hlarge))
    calc _ ≤ q*(14*q) := h
         _ ≤ A.card + 14*q^2 := by nlinarith only [Nat.zero_le A.card]

/-- Weighted count at a single hub. The three costs are the sparse rows, small
hubs/collisions, and anchors with degree greater than `q` times the hub degree. -/
lemma hub_bound (G : SimpleGraph V) (hf : H.Free G) (A : Finset V) (q : ℕ) (hq : 0 < q) :
    q * (∑ x ∈ A, (A.filter (fun y => x ≠ y ∧ cutoff q < cd G x y)).card) ≤
      2*A.card^2 + (14*q^2)*A.card + ∑ y ∈ A, (nbr G y).card := by
  classical
  let d := A.card
  let R (x : V) := A.filter fun y => x ≠ y ∧ cutoff q < cd G x y
  let r (x : V) := (R x).filter fun y => (nbr G y).card ≤ q*d
  let B := A.filter fun y => q*d < (nbr G y).card
  let X := A.filter fun x => d < q*(r x).card
  have rs (x) : r x ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have wide : q*X.card ≤ d + 14*q^2 := by
    apply wide_bound G hf A r q hq rs
    intro x y hy; obtain ⟨hya,hd⟩ := mem_filter.mp hy
    exact ⟨(cd_comm G x y) ▸ (mem_filter.mp hya).2.2.le, hd⟩
  have rows (x) (hx : x ∈ A) : q*(r x).card ≤ d + (if x ∈ X then q*d else 0) := by
    by_cases h : x ∈ X
    · rw [if_pos h]; exact (Nat.mul_le_mul_left q (card_le_card (rs x))).trans (Nat.le_add_left ..)
    · rw [if_neg h, add_zero]; exact le_of_not_gt fun e => h (mem_filter.mpr ⟨hx,e⟩)
  have clean : q * (∑ x ∈ A, (r x).card) ≤ 2*d^2 + (14*q^2)*d := calc
    _ = ∑ x ∈ A, q * (r x).card := mul_sum ..
    _ ≤ ∑ x ∈ A, (d + (if x ∈ X then q*d else 0)) := sum_le_sum rows
    _ = d*d + X.card*(q*d) := by
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr (filter_subset _ _ : X ⊆ A)]
      simp only [sum_const, smul_eq_mul]
      rfl
    _ = d*d + (q*X.card)*d := by ac_rfl
    _ ≤ d*d + (d + 14*q^2)*d := by gcongr
    _ = _ := by ring
  have dirt : B.card*(q*d) ≤ ∑ y ∈ A, (nbr G y).card := calc
    _ = ∑ _ ∈ B, q*d := by simp
    _ ≤ ∑ y ∈ B, (nbr G y).card := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have cov (x) : (R x).card ≤ (r x).card + B.card := by
    apply le_trans (card_le_card (t := r x ∪ B) ?_) (card_union_le ..)
    intro y hy; by_cases h : (nbr G y).card ≤ q*d
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hy).1, lt_of_not_ge h⟩)
  calc q * (∑ x ∈ A, (R x).card) ≤ q * (∑ x ∈ A, ((r x).card + B.card)) :=
          Nat.mul_le_mul_left _ (sum_le_sum fun x _ => cov x)
       _ = q*(∑ x ∈ A, (r x).card) + B.card*(q*d) := by
          rw [sum_add_distrib, mul_add]; simp only [sum_const, smul_eq_mul, d]; ac_rfl
       _ ≤ _ := Nat.add_le_add clean dirt

end Erdos713.AliasUI
