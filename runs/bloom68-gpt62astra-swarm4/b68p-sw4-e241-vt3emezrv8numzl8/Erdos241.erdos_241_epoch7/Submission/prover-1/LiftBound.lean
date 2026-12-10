import Submission.IntervalBound

/-! # Number of marks available by lifting a fixed residue palette

Nonzero differences of two labels of a `B₃` set are unique. Hence choosing an
additional representative for an already occupied residue uses up a new gap,
a nonzero multiple of the modulus. There are at most `⌊(N-1)/M⌋` such gaps.
-/
namespace Erdos241.IntervalCounting
open Finset

private theorem recover_top {A : Finset ℕ} (hB : Unique A) {a b x y : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (hab : b < a) (hxy : y < x) (h : a - b = x - y) : a = x := by
  have he := hB ({a}+{y}+{b}) ({b}+{x}+{b}) (by simp) (by simp)
    (by simpa using And.intro ha (And.intro hy hb))
    (by simpa using And.intro hb (And.intro hx hb)) (by simp; omega)
  have h' := add_right_cancel he
  have ha' : a ∈ ({b}+{x} : Multiset ℕ) := h' ▸ (by simp)
  simp only [Multiset.mem_add, Multiset.mem_singleton] at ha'; omega

/-- Repeating residue classes costs at least one distinct positive modulus-gap
per extra mark. The palette need not itself be a modular `B₃` set. -/
theorem card_le_residues_add_gaps {N : ℕ} (M : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (hB : Unique A) :
    A.card ≤ (A.image (fun a ↦ a % M)).card + (N-1) / M := by
  classical
  let R := A.image (fun a ↦ a % M)
  let C := fun r : ℕ ↦ A.filter (fun a ↦ a % M = r)
  let low := fun r ↦ if h : (C r).Nonempty then (C r).min' h else 0
  have hlow (a : ℕ) (ha : a ∈ A) : low (a % M) ∈ A ∧ low (a % M) % M = a % M ∧ low (a % M) ≤ a := by
    have hc : a ∈ C (a % M) := mem_filter.mpr ⟨ha, rfl⟩
    have hn : (C (a % M)).Nonempty := ⟨_, hc⟩
    simp only [low, dif_pos hn]
    have he := mem_filter.mp (show (C (a%M)).min' hn ∈ A.filter (fun x ↦ x%M = a%M)
      from min'_mem _ _)
    exact ⟨he.1, he.2, min'_le _ _ hc⟩
  let P := fun a : ℕ ↦ a = low (a % M)
  have hmin : (A.filter P).card ≤ R.card := by
    apply card_le_card_of_injOn (fun a ↦ a % M)
    · intro a ha; exact mem_image_of_mem _ (mem_filter.mp ha).1
    · intro a ha b hb h
      exact (mem_filter.mp ha).2.trans ((congrArg low h).trans (mem_filter.mp hb).2.symm)
  let gap := fun a : ℕ ↦ (a - low (a % M)) / M
  have hgap {a : ℕ} (ha : a ∈ A) : gap a * M = a - low (a % M) :=
    Nat.div_mul_cancel ((Nat.modEq_iff_dvd' (hlow a ha).2.2).mp (hlow a ha).2.1)
  have hextra : (A.filter fun a ↦ ¬P a).card ≤ (Icc 1 ((N-1)/M)).card := by
    apply card_le_card_of_injOn gap
    · intro a ha
      obtain ⟨ha, hn⟩ := mem_filter.mp ha
      have he := hgap ha
      obtain ⟨hl, _, hle⟩ := hlow a ha
      have hn' : a ≠ low (a % M) := hn
      have han := mem_Icc.mp (hA ha)
      have hln := mem_Icc.mp (hA hl)
      rw [mem_coe, mem_Icc]
      exact ⟨Nat.one_le_iff_ne_zero.mpr (fun hz ↦ by rw [hz, zero_mul] at he; omega),
        Nat.div_le_div_right (by omega)⟩
    · intro a ha b hb he
      obtain ⟨ha, hn⟩ := mem_filter.mp ha
      obtain ⟨hb, hn'⟩ := mem_filter.mp hb
      obtain ⟨h1, _, hle⟩ := hlow a ha
      obtain ⟨h2, _, hle'⟩ := hlow b hb
      have han : a ≠ low (a % M) := hn
      have hbn : b ≠ low (b % M) := hn'
      exact recover_top hB ha h1 hb h2 (by omega) (by omega)
        ((hgap ha).symm.trans ((congrArg (· * M) he).trans (hgap hb)))
  simpa only [Nat.card_Icc, Nat.add_one_sub_one, card_filter_add_card_filter_not] using
    Nat.add_le_add hmin hextra

/-- An energy version of the lifting bound: all pairs in a residue fiber,
not only the pairs from its smallest mark, consume distinct positive gaps. -/
theorem card_sq_le_residues_mul {N : ℕ} (M : ℕ) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (hB : Unique A) :
    A.card^2 ≤ (A.image (fun a ↦ a % M)).card * (A.card + 2 * ((N-1) / M)) := by
  classical
  let R := A.image (· % M)
  let C := fun r ↦ A.filter (fun a ↦ a%M = r)
  let T := (A ×ˢ A).filter fun p ↦ p.1%M = p.2%M
  let U := T.filter fun p ↦ p.1 < p.2
  let V := T.filter fun p ↦ p.2 < p.1
  have hUB : U.card ≤ (N-1)/M := by
    let gap := fun p : ℕ × ℕ ↦ (p.2 - p.1)/M
    have hrec {p} (hp : p ∈ U) : gap p * M = p.2 - p.1 := by
      simp only [U, T, mem_filter, mem_product] at hp
      exact Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hp.2.le).mp hp.1.2)
    have hh : U.card ≤ (Icc 1 ((N-1)/M)).card := by
      apply card_le_card_of_injOn gap
      · intro p hp
        have h := hrec hp
        simp only [U, T, mem_filter, mem_product, mem_coe] at hp
        have h1 := (mem_Icc.mp (hA hp.1.1.1)).1
        have h2 := (mem_Icc.mp (hA hp.1.1.2)).2
        rw [mem_coe, mem_Icc]
        exact ⟨Nat.one_le_iff_ne_zero.mpr (fun hz ↦ by rw [hz, zero_mul] at h; omega),
          Nat.div_le_div_right (by omega)⟩
      · intro p hp q hq he
        have h := (hrec hp).symm.trans ((congrArg (· * M) he).trans (hrec hq))
        simp only [U, T, mem_filter, mem_product, mem_coe] at hp hq
        have htop := recover_top hB hp.1.1.2 hp.1.1.1 hq.1.1.2 hq.1.1.1 hp.2 hq.2 h
        exact Prod.ext (by omega) htop
    simpa using hh
  have hswap : V.card = U.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    intro p; rcases p with ⟨x,y⟩
    simp only [V, U, T, mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk]
    tauto
  have hTot : T.card ≤ A.card + 2 * ((N-1)/M) := by
    have hu : T = (A.diag ∪ U) ∪ V := by
      ext p
      simp only [U, V, T, mem_filter, mem_product, mem_union, mem_diag]; grind
    have hdu : Disjoint A.diag U := by
      rw [disjoint_left]; intro p hp hpu
      have he := (mem_diag.mp hp).2; have hl := (mem_filter.mp hpu).2; omega
    have hdv : Disjoint (A.diag ∪ U) V := by
      rw [disjoint_left]; intro p hp hpv
      have hl := (mem_filter.mp hpv).2
      rcases mem_union.mp hp with hd | hu
      · have := (mem_diag.mp hd).2; omega
      · have := (mem_filter.mp hu).2; omega
    rw [hu, card_union_of_disjoint hdv, card_union_of_disjoint hdu, hswap]
    simp only [diag, card_map]; omega
  have hTC : ∑ r ∈ R, (C r).card^2 = T.card := by
    have h1 : (T : Set (ℕ × ℕ)).MapsTo (fun p ↦ p.1%M) R := by
      intro p hp; exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hp).1).1
    rw [card_eq_sum_card_fiberwise h1]
    refine sum_congr rfl (fun r _ ↦ ?_)
    have he : T.filter (fun p ↦ p.1 % M = r) = (C r) ×ˢ (C r) := by
      ext p; simp only [T, C, mem_product, mem_filter]; grind
    rw [he, card_product, sq]
  have hs : A.card = ∑ r ∈ R, (C r).card := card_eq_sum_card_image _ _
  calc
    _ = (∑ r ∈ R, (C r).card)^2 := congrArg (· ^ 2) hs
    _ ≤ R.card * ∑ r ∈ R, (C r).card^2 := sq_sum_le_card_mul_sum_sq
    _ = R.card * T.card := by rw [hTC]
    _ ≤ _ := Nat.mul_le_mul_left R.card hTot

/-- At these larger scales, no palette of `q` residues at the field modulus
can produce a supercritical integer `B₃` set, regardless of the lifting rule. -/
theorem no_palette_lift_excess {q t : ℕ} (hq : 28 ≤ q) (ht : 2 ≤ t) (htq : 64*t ≤ q^3)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 (q^3*t)) (hB : Unique A)
    (hres : (A.image (fun a ↦ a % (q^3-1))).card ≤ q) : A.card^3 ≤ q^3*t := by
  let m := A.card
  let M := q^3-1
  have hq3 : 2 ≤ q^3 := by nlinarith only [hq, Nat.le_self_pow (by decide : 3 ≠ 0) q]
  have hM : 0 < M := by dsimp [M]; omega
  have hMt : M+1=q^3 := by dsimp [M]; omega
  have hmt : (q^3*t-1) / M ≤ t := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    rw [← hMt]
    calc (M+1)*t-1 ≤ (M+1)*t := Nat.sub_le _ _
      _ < t.succ*M := by rw [Nat.succ_mul t M, Nat.add_mul, one_mul, mul_comm M t]; omega
  have h1 : m ≤ q + t := (card_le_residues_add_gaps M A hA hB).trans (Nat.add_le_add hres hmt)
  have h2 : m^2 ≤ q * (m + 2*t) := (card_sq_le_residues_mul M A hA hB).trans
    (Nat.mul_le_mul hres (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmt) _))
  change m^3 ≤ q^3*t
  by_cases h8 : t < 8
  · have hco : 4*m ≤ 5*q := by omega
    have h := Nat.pow_le_pow_left hco 3
    have he : 64*m^3 ≤ 125*q^3 := by norm_num only [mul_pow, Nat.reducePow] at h; exact h
    exact (show m^3 ≤ q^3*2 by omega).trans (Nat.mul_le_mul_left _ ht)
  by_cases hm : m ≤ 2*q
  · have h := Nat.pow_le_pow_left hm 3
    nlinarith only [h, Nat.mul_le_mul_left (q^3) (by omega : 8 ≤ t)]
  have h4 : m^2 ≤ 4*q*t := by nlinarith only [h2, Nat.mul_le_mul_left m (show 2*q ≤ m by omega)]
  have h6 := Nat.pow_le_pow_left h4 3
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Nat.zero_le _)
  nlinarith only [h6, Nat.mul_le_mul_left (q^3*t^2) htq]

end Erdos241.IntervalCounting
