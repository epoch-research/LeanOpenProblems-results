import FormalConjecturesUtil

/-! # Concentration on a common carrier
Given bounded pair codegrees and uniformly bounded intersections of distinct carriers,
a dense collection of true triples has a dense subcollection whose first sites and
both opposite-role carriers agree on one and the same catalog entry.
-/

noncomputable section
open Finset
namespace Erdos104.CarrierCatalog
variable {I A B C D : Type*}

private lemma overlap_sum [DecidableEq A] (N : D → Finset A) (s : Finset D) (h : ℕ)
    (ho : ∀ x y, x ≠ y → (N x ∩ N y).card ≤ h) :
    (∑ x ∈ s, (N x).card) ≤ (s.biUnion N).card + s.card^2*h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hin : (N x ∩ s.biUnion N) ⊆ s.biUnion (fun y => N x ∩ N y) := by
      intro z hz
      obtain ⟨hzx,hzs⟩ := mem_inter.mp hz
      obtain ⟨y,hy,hzy⟩ := mem_biUnion.mp hzs
      exact mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hzx,hzy⟩⟩
    have hcard : (N x ∩ s.biUnion N).card ≤ s.card*h := (card_le_card hin).trans <| card_biUnion_le.trans <|
      sum_le_card_nsmul _ _ _ fun y hy => ho _ _ (fun h => hx (h ▸ hy))
    rw [biUnion_insert, sum_insert hx, card_insert_of_notMem hx]
    have hh := card_union_add_card_inter (N x) (s.biUnion N)
    nlinarith

/-- At most `2*r` carriers can each contain more than a `1/r` fraction of the
ambient sites if distinct carriers meet at most `h` times and `n>4r²h`. -/
theorem heavy_count [DecidableEq A] (P : Finset A) (s : Finset D) (N : D → Finset A) {r n h : ℕ}
    (hr : 0 < r) (hbig : 4*r^2*h < n) (hP : P.card ≤ n) (hsub : ∀ x ∈ s, N x ⊆ P)
    (ho : ∀ x y, x ≠ y → (N x ∩ N y).card ≤ h) (hs : ∀ x ∈ s, n ≤ r*(N x).card) :
    s.card ≤ 2*r := by
  classical
  by_contra! hh
  obtain ⟨t,ht,hct⟩ := s.exists_subset_card_eq hh.le
  have hU : (t.biUnion N).card ≤ n := (card_le_card (show t.biUnion N ⊆ P by
    rintro z hz; obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz; exact hsub x (ht hx) hz)).trans hP
  have hlow : t.card*n ≤ r*(∑ x ∈ t, (N x).card) := by
    rw [mul_sum, ← sum_const_nat (m := n) (s := t) (f := fun _ => n) (fun _ _ => rfl)]
    exact sum_le_sum fun x hx => hs x (ht hx)
  have hu := (overlap_sum N t h ho).trans (Nat.add_le_add_right hU _)
  rw [hct] at hlow hu
  have hc : 2*n ≤ n+(2*r)^2*h := Nat.le_of_mul_le_mul_left (c := r) (by
    calc
      _ = 2*r*n := by ring
      _ ≤ _ := hlow
      _ ≤ _ := Nat.mul_le_mul_left _ hu) hr
  nlinarith

/-- Uniform pair caps bound each restricted row by the number of allowed
opposite labels, regardless of any other labels in the full row. -/
private theorem row_cap [DecidableEq A] [DecidableEq B] (E R : Finset I) (a : I → A) (b : I → B)
    (t : B) (T : Finset A) (hRE : R ⊆ E) {κ : ℕ}
    (hab : ∀ x y, (E.filter (fun i => a i=x ∧ b i=y)).card ≤ κ)
    (hT : ∀ e ∈ R, b e=t → a e∈T) : (R.filter (b · = t)).card ≤ κ*T.card := by
  apply card_le_mul_card_image_of_maps_to (f := a) (fun z hz => hT _ (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  intro x _
  apply le_trans _ (hab x t)
  apply card_le_card
  intro z hz
  obtain ⟨hr,ha⟩ := mem_filter.mp hz
  obtain ⟨hR,hb⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hRE hR,ha,hb⟩

/-- Quantitative common-carrier extraction. The input carriers `u,v` are unary
in the second and third roles, respectively. Images of all three role rosters have
at most `n` labels, `r=2*J*κ`, and `n²≤J·#E`. All retained records are original. -/
theorem common [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (E : Finset I) (P : Finset A) (a : I → A) (b : I → B) (c : I → C)
    (u : B → D) (v : C → D) (N : D → Finset A) {n J κ h r : ℕ}
    (hJ : 0 < J) (hκ : 0 < κ) (hr : r = 2*J*κ) (hbig : 4*r^2*h < n)
    (hP : P.card ≤ n) (hB : (E.image b).card ≤ n) (hC : (E.image c).card ≤ n)
    (hd : n^2 ≤ J*E.card) (hsub : ∀ x, N x ⊆ P)
    (ho : ∀ x y, x ≠ y → (N x ∩ N y).card ≤ h)
    (hmem : ∀ e ∈ E, a e ∈ N (u (b e)) ∧ a e ∈ N (v (c e)))
    (hab : ∀ x y, (E.filter (fun i => a i=x ∧ b i=y)).card ≤ κ)
    (hac : ∀ x y, (E.filter (fun i => a i=x ∧ c i=y)).card ≤ κ) :
    ∃ g : D, ∃ W ⊆ E, n^2 ≤ 8*J*r*W.card ∧ ∀ e ∈ W, u (b e)=g ∧ v (c e)=g := by
  classical
  have hn : 0 < n := (Nat.zero_le _).trans_lt hbig
  have hE : E.Nonempty := card_pos.mp (by by_contra! hnE; simp [Nat.eq_zero_of_le_zero hnE, hn.ne'] at hd)
  let bd := fun e => u (b e)
  let cd := fun e => v (c e)
  let U := E.image bd
  let H := U.filter (fun x => n < r*(N x).card)
  let L := E.filter (fun e => bd e ∉ H)
  let R := E.filter (fun e => bd e ∈ H)
  have hH : H.card ≤ 2*r := heavy_count P H N (by rw [hr]; positivity) hbig hP (fun x _ => hsub x) ho
    (fun x hx => (mem_filter.mp hx).2.le)
  have hLc : r*L.card ≤ κ*n^2 := by
    have hm : Set.MapsTo b (↑L) ↑(E.image b) := fun e he => mem_image_of_mem _ (mem_filter.mp he).1
    rw [card_eq_sum_card_fiberwise hm, mul_sum]
    calc
      _ ≤ (E.image b).card*(κ*n) := by
        apply sum_le_card_nsmul
        intro y hy
        by_cases hh : n < r*(N (u y)).card
        · have he : (L.filter (b · = y)) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro e he
            obtain ⟨hL,hb⟩ := mem_filter.mp he
            obtain ⟨he',hd'⟩ := mem_filter.mp hL
            have hbd : bd e = u y := congrArg u hb
            apply hd' (mem_filter.mpr ⟨mem_image_of_mem _ he',hbd ▸ hh⟩)
          simp [he]
        · have hbnd := row_cap E L a b y (N (u y)) (filter_subset ..) hab fun e hL hb =>
            hb ▸ (hmem e (mem_filter.mp hL).1).1
          have hh' : r*(N (u y)).card ≤ n := le_of_not_gt hh
          nlinarith only [Nat.mul_le_mul_left r hbnd, Nat.mul_le_mul_left κ hh']
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (κ*n) hB]
  have hRpos : n^2 ≤ 2*J*R.card := by
    have he := card_filter_add_card_filter_not (s := E) (fun e => bd e ∈ H)
    change R.card + L.card = E.card at he
    have hL : 2*J*L.card ≤ n^2 := Nat.le_of_mul_le_mul_left (c := κ) (by
      rw [hr] at hLc
      calc _ = 2*J*κ*L.card := by ring
           _ ≤ _ := hLc) hκ
    nlinarith only [hd, congrArg (J * ·) he, hL]
  let slice x := E.filter (bd · = x)
  let diag x := (slice x).filter (cd · = x)
  obtain ⟨g,hg,hmax⟩ := U.exists_max_image (fun g => (diag g).card) (hE.image _)
  have hslice (x) (hx : x ∈ H) : (slice x).card ≤ (diag g).card + n*(κ*h) := by
    let M := (slice x).filter (fun e => cd e ≠ x)
    have hME : M ⊆ E := (filter_subset ..).trans (filter_subset ..)
    have hm : Set.MapsTo c ↑M ↑(E.image c) := fun e he => mem_image_of_mem _ (hME he)
    have hM : M.card ≤ n*(κ*h) := by
      rw [card_eq_sum_card_fiberwise hm]
      apply le_trans _ (Nat.mul_le_mul_right _ hC)
      apply sum_le_card_nsmul
      intro z _
      by_cases hy : v z=x
      · have hempty : M.filter (c ·=z) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hM',hc'⟩ := mem_filter.mp hi
          exact (mem_filter.mp hM').2 ((congrArg v hc').trans hy)
        simp [hempty]
      · apply le_trans _ (Nat.mul_le_mul_left κ (ho x (v z) (Ne.symm hy)))
        apply row_cap E M a c z (N x ∩ N (v z)) hME hac
        intro i hM' hz
        obtain ⟨hE',hbd⟩ := mem_filter.mp (mem_filter.mp hM').1
        exact mem_inter.mpr ⟨hbd ▸ (hmem i hE').1, hz ▸ (hmem i hE').2⟩
    have he := card_filter_add_card_filter_not (s := slice x) (fun e => cd e=x)
    change (diag x).card + M.card = (slice x).card at he
    have hx' : x ∈ U := (mem_filter.mp hx).1
    have hh := hmax x hx'
    omega
  have hR : R.card ≤ 2*r*((diag g).card+n*(κ*h)) := by
    rw [show R.card = ∑ x ∈ H, (slice x).card from (sum_card_fiberwise_eq_card_filter E H bd).symm]
    exact (sum_le_card_nsmul _ _ _ hslice).trans (Nat.mul_le_mul_right _ hH)
  refine ⟨g,diag g,(filter_subset ..).trans (filter_subset ..),?_, fun e he => ⟨(mem_filter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩⟩
  have hrem : 8*J*r*(κ*h) ≤ n := by rw [hr] at hbig ⊢; nlinarith only [hbig]
  nlinarith only [hRpos, Nat.mul_le_mul_left (2*J) hR, Nat.mul_le_mul_right n hrem]

end Erdos104.CarrierCatalog
