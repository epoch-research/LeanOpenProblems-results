import Submission.HTPatchLinksTail713

/-! Walks with both diagonals low. A forbidden label costs at most L walks in
each internal position, so the bound also applies to one set of actual vertex labels. -/
open Finset
open scoped Classical
namespace HTTrain713.Links
variable {V : Type*} [Fintype V]

lemma rows_bound (P : V → V → Prop) (A : Finset V) (L : ℕ)
    (hA : ∀ x y, P x y → x ∈ A) (hL : ∀ x, (univ.filter (P x)).card ≤ L) :
    (relset P).card ≤ A.card * L := by
  rw [← flags_univ, flags]
  calc
    _ ≤ ∑ x, if x ∈ A then L else 0 := by
      apply sum_le_sum; intro x _
      by_cases hx : x ∈ A
      · simpa [hx] using hL x
      · have hz : univ.filter (P x) = ∅ := filter_eq_empty_iff.mpr fun _ _ h => hx (hA _ _ h)
        simp [hx,hz]
    _ = _ := by rw [← sum_filter]; simp

lemma rel_swap (P : V → V → Prop) : (relset P).card = (relset (fun y x => P x y)).card := by
  rw [← flags_univ, ← flags_univ, flags_cols]
  rfl

lemma filter_bound {P Q : V → Prop} (h : ∀ z, P z → Q z) :
    (univ.filter P).card ≤ (univ.filter Q).card :=
  card_le_card (univ.monotone_filter_right fun z _ => h z)

lemma blocked (P : V → V → Prop) (S : Finset V) (L : ℕ)
    (hr : ∀ v, (univ.filter (P v)).card ≤ L)
    (hc : ∀ w, (univ.filter fun v => P v w).card ≤ L)
    (h : ∀ v w, P v w → v ∈ S ∨ w ∈ S) : (relset P).card ≤ 2 * S.card * L := by
  let A v w := P v w ∧ v ∈ S
  let B v w := P v w ∧ w ∈ S
  have h₁ : (relset A).card ≤ S.card * L := rows_bound _ S L (fun _ _ hv => hv.2)
    fun v => (filter_bound (Q := P v) (fun _ hv => hv.1)).trans (hr v)
  have h₂ : (relset B).card ≤ S.card * L := by
    rw [rel_swap]
    exact rows_bound _ S L (fun _ _ hw => hw.2)
      fun w => (filter_bound (Q := fun v => P v w) (fun _ hw => hw.1)).trans (hc w)
  have hu := rel_cover P A B fun v w hv => (h v w hv).imp (⟨hv, ·⟩) (⟨hv, ·⟩)
  linarith

def Low (G : SimpleGraph V) (L : ℕ) (E : V → V → Prop) (a b v w : V) :=
  Walk E a b v w ∧ cd G a w < L ∧ cd G v b < L

lemma low_fiber (P : V → Prop) (C : Finset V) (L : ℕ)
    (h : ∀ z, P z → z ∈ C ∧ C.card < L) : (univ.filter P).card ≤ L := by
  by_cases hC : C.card < L
  · exact (card_le_card fun z hz => (h z (mem_filter.mp hz).2).1).trans hC.le
  · have hz : univ.filter P = ∅ := filter_eq_empty_iff.mpr fun z _ hp => hC (h z hp).2
    simp [hz]

lemma low_rows (G : SimpleGraph V) (L : ℕ) (E : V → V → Prop) (he : ∀ x y, E x y → G.Adj x y)
    (a b v : V) : (univ.filter (Low G L E a b v)).card ≤ L :=
  low_fiber (Low G L E a b v) (hood G v ∩ hood G b) L fun _ h =>
    ⟨mem_inter.mpr ⟨in_hood.mpr (he _ _ h.1.2.1).symm, in_hood.mpr (he _ _ h.1.2.2).symm⟩, h.2.2⟩

lemma low_cols (G : SimpleGraph V) (L : ℕ) (E : V → V → Prop) (he : ∀ x y, E x y → G.Adj x y)
    (a b w : V) : (univ.filter fun v => Low G L E a b v w).card ≤ L :=
  low_fiber (fun v => Low G L E a b v w) (hood G a ∩ hood G w) L fun _ h =>
    ⟨mem_inter.mpr ⟨in_hood.mpr (he _ _ h.1.1), in_hood.mpr (he _ _ h.1.2.1)⟩, h.2.1⟩

lemma low_gives_link (G : SimpleGraph V) (L t : ℕ) (R : V → V → Prop)
    (hr : ∀ x y, R x y → G.Adj x y) (X Y : Finset V) (a b : V)
    (hm : 2*t*L < (relset (Low G L (restrict R X Y) a b)).card) : Link R X Y t a b := by
  let E := restrict R X Y
  have he : ∀ x y, E x y → G.Adj x y := fun x y h => hr x y h.2.2
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hm)
  have hp' := (mem_rel.mp hp).1
  refine ⟨hp'.1.1,hp'.2.2.2.1,?_⟩
  intro S hS
  by_contra hnone
  have hc : ∀ v w, Low G L E a b v w → v ∈ S ∨ w ∈ S := by
    intro v w h
    by_cases hv : v ∈ S
    · exact Or.inl hv
    by_cases hw : w ∈ S
    · exact Or.inr hw
    obtain ⟨⟨⟨_,hy,hav⟩, ⟨hx,_,hwv⟩, ⟨_,_,hwb⟩⟩, _⟩ := h
    exact (hnone ⟨v,hy,hv,w,hx,hw,hav,hwv,hwb⟩).elim
  exact (not_lt_of_ge ((blocked _ S L (low_rows G L E he a b) (low_cols G L E he a b) hc).trans
    (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 hS)))) hm

lemma low_total (G : SimpleGraph V) (L D t : ℕ) (hD : ∀ x, (hood G x).card ≤ D)
    (R : V → V → Prop) (hr : ∀ x y, R x y → G.Adj x y) (X Y : Finset V) :
    mass (Low G L (restrict R X Y)) ≤ (relset (Link R X Y t)).card * (D*L) +
      (Fintype.card V)^2 * (2*t*L) := by
  let E := restrict R X Y
  have he : ∀ x y, E x y → G.Adj x y := fun x y h => hr x y h.2.2
  rw [byEnds]
  calc
    _ ≤ ∑ a, ∑ b, ((if Link R X Y t a b then D*L else 0) + 2*t*L) := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      by_cases h : Link R X Y t a b
      · rw [if_pos h]
        apply Nat.le_add_right_of_le
        exact (rows_bound (Low G L E a b) (hood G a) L (fun _ _ hw => in_hood.mpr (he _ _ hw.1.1))
          (low_rows G L E he a b)).trans (Nat.mul_le_mul_right L (hD a))
      · rw [if_neg h, zero_add]
        exact le_of_not_gt fun hl => h (low_gives_link G L t R hr X Y a b hl)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [← sum_rel (Link R X Y t) (fun _ _ => D*L)]
      simp
      ring

/-- Finite upper bound: many walks must yield robust links unless paid for by
high diagonals or the O(tL) walks available at each blocked endpoint pair. -/
theorem upper_walk (G : SimpleGraph V) (L D t : ℕ) (hD : ∀ x, (hood G x).card ≤ D)
    (R : V → V → Prop) (hr : ∀ x y, R x y → G.Adj x y) (X Y : Finset V) :
    mass (Walk (restrict R X Y)) ≤ (relset (Link R X Y t)).card * (D*L) +
      (Fintype.card V)^2 * (2*t*L) + 2 * ((tail G L + Fintype.card V * D) * D) := by
  let E := restrict R X Y
  have he : ∀ x y, E x y → G.Adj x y := fun x y h => hr x y h.2.2
  have cover := mass_cover (Walk E) (Low G L E)
    (fun a b v w => Walk E a b v w ∧ L ≤ cd G a w)
    (fun a b v w => Walk E a b v w ∧ L ≤ cd G v b) (by
      intro a b v w h
      by_cases hl : L ≤ cd G a w
      · exact Or.inr (Or.inl ⟨h,hl⟩)
      by_cases hr' : L ≤ cd G v b
      · exact Or.inr (Or.inr ⟨h,hr'⟩)
      exact Or.inl ⟨h,lt_of_not_ge hl,lt_of_not_ge hr'⟩)
  have h₁ := high_left G L D hD E he
  have h₂ := high_right G L D hD E he
  have h₃ := low_total G L D t hD R hr X Y
  change mass (Low G L E) ≤ _ at h₃
  change mass (Walk E) ≤ _
  omega

end HTTrain713.Links
