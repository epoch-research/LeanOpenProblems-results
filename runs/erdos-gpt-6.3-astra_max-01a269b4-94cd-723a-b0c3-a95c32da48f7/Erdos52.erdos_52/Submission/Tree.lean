import Submission.ListCriterion

/-!
# A decoding score from splitting nodes in residue trees

For `y = b*x`, the possible multipliers are organized by their valuations.
Given the valuation vector of `x-x'`, we may predict the valuations of `b` by
looking at the splits between `y` and `y' = b*x'` in residue trees. At each
prime we use the decrease in a fractional power of the node mass to score
the proposed splitting level. This telescopes over the levels, yet retains
at least a constant fraction of the node mass for one of the two endpoints
of a split.
-/
open Finset Real
noncomputable section
namespace Erdos52.Tree

def cell (Y : Finset ℤ) (p : ℕ) (y : ℤ) (n : ℕ) :=
  Y.filter fun z ↦ (p:ℤ)^n ∣ y-z

def size (δ : ℝ) (Y : Finset ℤ) (p : ℕ) (y : ℤ) (n : ℕ) :=
  ((cell Y p y n).card:ℝ)^δ

def disc (δ : ℝ) (Y : Finset ℤ) (p : ℕ) (y : ℤ) (n : ℕ) :=
  (size δ Y p y n - size δ Y p y (n+1)) / size δ Y p y n

def piece (B : Finset ℤ) (p i : ℕ) := B.filter fun b ↦ padicValInt p b = i

def ratio (B : Finset ℤ) (p i : ℕ) := (B.card:ℝ) / (piece B p i).card

def factor (δ : ℝ) (B Y : Finset ℤ) (y : ℤ) (p e i : ℕ) :=
  1 + disc δ Y p y (i+e) * ratio B p i

def score (δ : ℝ) : List ℕ → List ℕ → Finset ℤ → Finset ℤ → ℤ → ℤ → ℝ
  | [], _, _, _, _, _ => 1
  | p :: P, E, B, Y, y, b =>
    let i := padicValInt p b
    factor δ B Y y p (E.headD 0) i *
      score δ P E.tail (piece B p i) (cell Y p y (i + E.headD 0)) y b

def colour : List ℕ → Finset ℤ → ℤ → List ℕ
  | [], _, _ => []
  | p :: P, B, b =>
    let i := padicValInt p b
    ⌊log (ratio B p i)⌋₊ :: colour P (piece B p i) b

variable {δ : ℝ} {p : ℕ} {B B' Y : Finset ℤ} {y z b : ℤ}

lemma mem_cell (hy : y ∈ Y) (p n : ℕ) : y ∈ cell Y p y n := by simp [cell,hy]

lemma cell_mono (Y : Finset ℤ) (p : ℕ) (y : ℤ) {n m : ℕ} (h : n ≤ m) :
    cell Y p y m ⊆ cell Y p y n :=
  fun _ hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).1,
    dvd_trans (pow_dvd_pow _ h) (mem_filter.mp hz).2⟩

lemma size_mono (hd : 0 < δ) (Y : Finset ℤ) (p : ℕ) (y : ℤ) {n m : ℕ} (h : n ≤ m) :
    size δ Y p y m ≤ size δ Y p y n := by
  unfold size
  exact rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card (cell_mono Y p y h)) hd.le

lemma disc_nonneg (hd : 0 < δ) (Y : Finset ℤ) (p : ℕ) (y : ℤ) (n : ℕ) :
    0 ≤ disc δ Y p y n :=
  div_nonneg (sub_nonneg.mpr (size_mono hd _ _ _ (by omega))) (by unfold size; positivity)

lemma disc_sum (hd : 0 < δ) (Y : Finset ℤ) (p : ℕ) (y : ℤ) (e : ℕ) (I : Finset ℕ) :
    ∑ i ∈ I, (size δ Y p y (i+e) - size δ Y p y (i+e+1)) ≤ (Y.card:ℝ)^δ := by
  let J := I.image (· + e)
  let f := size δ Y p y
  have hg : ∑ j ∈ J, (f j - f (j+1)) ≤ (Y.card:ℝ)^δ := by
    have hs : J ⊆ range (J.sup id + 1) := fun j hj ↦
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ ↦ sub_nonneg.mpr (size_mono hd _ _ _ (Nat.le_succ _))))
    rw [sum_range_sub']
    have hz : cell Y p y 0 = Y := by ext; simp [cell]
    exact sub_le_self _ (by unfold size; positivity) |>.trans_eq (by rw [size,hz])
  rw [show J = _ from rfl, sum_image (add_left_injective e).injOn] at hg
  exact hg

lemma ratio_nonneg (B : Finset ℤ) (p i : ℕ) : 0 ≤ ratio B p i := by
  unfold ratio; positivity

lemma factor_ge (hd : 0 < δ) (B Y : Finset ℤ) (y : ℤ) (p e i : ℕ) :
    1 ≤ factor δ B Y y p e i :=
  le_add_of_nonneg_right (mul_nonneg (disc_nonneg hd ..) (ratio_nonneg ..))

lemma score_pos (hd : 0 < δ) (P E : List ℕ) (B Y : Finset ℤ) (y b : ℤ) :
    0 < score δ P E B Y y b := by
  induction P generalizing B Y E with
  | nil => simp [score]
  | cons p P ih =>
    rw [score]; exact mul_pos (lt_of_lt_of_le one_pos (factor_ge hd ..)) (ih ..)

lemma factor_budget (hd : 0 < δ) (hy : y ∈ Y) {p i : ℕ} (e : ℕ) (hi : (piece B p i).Nonempty) :
    factor δ B Y y p e i * ((piece B p i).card * size δ Y p y (i+e)) ≤
      (piece B p i).card * (Y.card:ℝ)^δ +
        B.card * (size δ Y p y (i+e) - size δ Y p y (i+e+1)) := by
  have hp : 0 < size δ Y p y (i+e) := by
    exact rpow_pos_of_pos (by exact_mod_cast card_pos.mpr ⟨_,mem_cell hy p (i+e)⟩) _
  have ht : 0 < ((piece B p i).card:ℝ) := by exact_mod_cast hi.card_pos
  rw [factor,add_mul,one_mul,disc,ratio]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ ht.le) (le_of_eq ?_)
  · exact rpow_le_rpow (by positivity)
      (by exact_mod_cast (card_filter_le Y (fun z ↦ (p:ℤ)^(i+e) ∣ y-z))) hd.le
  · field_simp

/-- The average score for any fixed error vector. -/
theorem score_sum (hd : 0 < δ) (hy : y ∈ Y) (B : Finset ℤ) (P E : List ℕ) :
    ∑ b ∈ B, score δ P E B Y y b ≤ 2^P.length * ((B.card:ℝ) * (Y.card:ℝ)^δ) := by
  induction P generalizing E B Y with
  | nil =>
    simp [score]
    exact le_mul_of_one_le_right (by positivity) (one_le_rpow (by exact_mod_cast (card_pos.mpr ⟨_,hy⟩)) hd.le)
  | cons p P ih =>
    let I := B.image (padicValInt p)
    let e := E.headD 0
    have hu : (∑ i ∈ I, ((piece B p i).card:ℝ)) = B.card := by
      exact_mod_cast (card_eq_sum_card_fiberwise (s := B) (t := I) (f := padicValInt p)
        (fun _ hb ↦ mem_image_of_mem _ hb)).symm
    rw [← sum_fiberwise_of_maps_to (g := padicValInt p) (t := I)
      (fun _ hb ↦ mem_image_of_mem _ hb)]
    calc
      _ ≤ ∑ i ∈ I, (2:ℝ)^P.length * ((piece B p i).card * (Y.card:ℝ)^δ +
          B.card * (size δ Y p y (i+e) - size δ Y p y (i+e+1))) := by
        refine sum_le_sum fun i hi ↦ ?_
        have h₁ : (piece B p i).Nonempty := by
          obtain ⟨a,ha,hv⟩ := mem_image.mp hi
          exact ⟨a,mem_filter.mpr ⟨ha,hv⟩⟩
        rw [sum_congr rfl (g := fun b ↦ factor δ B Y y p e i *
          score δ P E.tail (piece B p i) (cell Y p y (i+e)) y b)
            (fun b hb ↦ by rw [score]; rw [(mem_filter.mp hb).2]), ← mul_sum]
        refine (mul_le_mul_of_nonneg_left (ih (mem_cell hy p (i+e)) _ _)
          ((zero_le_one.trans (factor_ge hd ..)))).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (factor_budget hd hy e h₁) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← sum_mul,← mul_sum,hu,List.length_cons,pow_succ]
        linarith [mul_le_mul_of_nonneg_left (disc_sum hd Y p y e I)
          (show 0 ≤ (2:ℝ)^P.length * B.card by positivity)]

lemma cell_eq {n : ℕ} (h : (p:ℤ)^n ∣ y-z) : cell Y p y n = cell Y p z n := by
  ext x; simp only [cell,mem_filter]
  constructor
  · rintro ⟨hx,he⟩; exact ⟨hx, by simpa using dvd_sub he h⟩
  · rintro ⟨hx,he⟩; exact ⟨hx, by simpa using dvd_add h he⟩

lemma split_mass (hp : p.Prime) (Y : Finset ℤ) (hne : y ≠ z) :
    let n := padicValInt p (y-z)
    (cell Y p y (n+1)).card + (cell Y p z (n+1)).card ≤ (cell Y p y n).card := by
  have : Fact p.Prime := ⟨hp⟩
  let n := padicValInt p (y-z)
  have hd : Disjoint (cell Y p y (n+1)) (cell Y p z (n+1)) := by
    rw [disjoint_left]
    intro a ha hb
    have hv : (p:ℤ)^(n+1) ∣ y-z := by
      simpa using dvd_sub (mem_filter.mp ha).2 (mem_filter.mp hb).2
    have hs := ((padicValInt_dvd_iff _ _).mp hv).resolve_left (sub_ne_zero.mpr hne)
    exact (Nat.not_succ_le_self n) hs
  dsimp only
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  apply union_subset (cell_mono _ _ _ (Nat.le_succ _))
  rw [cell_eq (padicValInt_dvd (p := p) (y-z))]
  exact cell_mono _ _ _ (Nat.le_succ _)

/-- The minimum discount at a branch of mass at most half its parent's mass. -/
def base (δ : ℝ) := 1 - (1/2:ℝ)^δ

lemma base_pos (hd : 0 < δ) : 0 < base δ :=
  sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hd)

lemma discount (hd : 0 < δ) (hy : y ∈ Y) {n : ℕ}
    (hs : 2 * (cell Y p y (n+1)).card ≤ (cell Y p y n).card) :
    base δ ≤ disc δ Y p y n := by
  have hp : 0 < ((cell Y p y n).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨_,mem_cell hy p n⟩
  have hv : ((cell Y p y (n+1)).card:ℝ) ≤ 1/2 * (cell Y p y n).card := by
    linarith [show (2:ℝ)*(cell Y p y (n+1)).card ≤ (cell Y p y n).card by exact_mod_cast hs]
  have he := rpow_le_rpow (by positivity) hv hd.le
  rw [mul_rpow (by norm_num) hp.le] at he
  unfold base disc size
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma split_disc (hd : 0 < δ) (hp : p.Prime) (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z) :
    let n := padicValInt p (y-z)
    base δ ≤ disc δ Y p y n ∨ base δ ≤ disc δ Y p z n := by
  have hs := split_mass hp Y hne
  have he := cell_eq (Y := Y) (padicValInt_dvd (p := p) (y-z))
  dsimp only at hs ⊢
  by_cases hh : 2 * (cell Y p y (padicValInt p (y-z)+1)).card ≤
      (cell Y p y (padicValInt p (y-z))).card
  · exact .inl (discount hd hy hh)
  · refine .inr (discount hd hz ?_)
    rw [← he]; omega

lemma piece_nonempty (hb : b ∈ B) (p : ℕ) : (piece B p (padicValInt p b)).Nonempty :=
  ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩

lemma ratio_ge (hb : b ∈ B) (p : ℕ) : 1 ≤ ratio B p (padicValInt p b) := by
  unfold ratio
  rw [le_div_iff₀ (by exact_mod_cast (piece_nonempty hb p).card_pos),one_mul]
  exact_mod_cast card_filter_le _ _

lemma cmp {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hc : ⌊log x⌋₊ = ⌊log y⌋₊) : exp (-1) * x ≤ y := by
  have hx' := Nat.lt_floor_add_one (log x)
  rw [hc] at hx'
  have he : -1 + log x ≤ log y := by linarith [Nat.floor_le (log_nonneg hy)]
  simpa [exp_add,exp_log (zero_lt_one.trans_le hx),exp_log (zero_lt_one.trans_le hy)]
    using exp_le_exp.mpr he

def rate (δ : ℝ) := base δ * exp (-1)

lemma rate_pos (hd : 0 < δ) : 0 < rate δ := mul_pos (base_pos hd) (exp_pos _)

lemma pair_step (hd : 0 < δ) (hp : p.Prime) (hy : y ∈ Y) (hz : z ∈ Y) (hne : y ≠ z)
    (hb : b ∈ B) (hb' : b ∈ B') {e : ℕ}
    (hv : padicValInt p b + e = padicValInt p (y-z))
    (hc : ⌊log (ratio B p (padicValInt p b))⌋₊ = ⌊log (ratio B' p (padicValInt p b))⌋₊) :
    rate δ * ratio B p (padicValInt p b) ≤
      factor δ B Y y p e (padicValInt p b) * factor δ B' Y z p e (padicValInt p b) := by
  unfold rate
  have hf := factor_ge hd B Y y p e (padicValInt p b)
  have hg := factor_ge hd B' Y z p e (padicValInt p b)
  have hs := split_disc hd hp hy hz hne
  dsimp only at hs
  rw [← hv] at hs
  rcases hs with h|h
  · refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans hf) hg)
    unfold factor
    apply le_add_of_nonneg_of_le zero_le_one
    exact mul_le_mul_of_nonneg_right (le_trans (mul_le_of_le_one_right (base_pos hd).le
      (exp_le_one_iff.mpr (by norm_num))) h) (ratio_nonneg ..)
  · refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans hg) hf)
    unfold factor
    apply le_add_of_nonneg_of_le zero_le_one
    rw [mul_assoc]
    exact mul_le_mul h (cmp (ratio_ge hb p) (ratio_ge hb' p) hc)
      (mul_nonneg (exp_pos _).le (ratio_nonneg ..)) (disc_nonneg hd ..)

lemma inj_piece (P : List ℕ) (h : Set.InjOn (vector (p::P)) ↑B) (i : ℕ) :
    Set.InjOn (vector P) ↑(piece B p i) := by
  intro a ha b hb he
  apply h (mem_filter.mp ha).1 (mem_filter.mp hb).1
  rw [vector_cons,vector_cons,(mem_filter.mp ha).2,(mem_filter.mp hb).2,he]

/-- Matched colours force one of the two predictions to perform well. -/
theorem pair_single (hd : 0 < δ) (P : List ℕ) (hp : ∀ p ∈ P, p.Prime)
    {x x' : ℤ} (hne : x ≠ x') (h0 : b ≠ 0) (hy : b*x ∈ Y) (hz : b*x' ∈ Y)
    (hb : b ∈ B) (hb' : b ∈ B') (hi : ∀ a ∈ B, vector P a = vector P b → a = b)
    (hc : colour P B b = colour P B' b) :
    (rate δ)^P.length * B.card ≤ score δ P (vector P (x-x')) B Y (b*x) b *
      score δ P (vector P (x-x')) B' Y (b*x') b := by
  induction P generalizing B B' Y with
  | nil =>
    have he : B.card ≤ 1 := card_le_one.mpr fun _ ha _ hb ↦ (hi _ ha rfl).trans (hi _ hb rfl).symm
    simpa [score] using (show (B.card:ℝ) ≤ 1 by exact_mod_cast he)
  | cons p P ih =>
    have hh : p.Prime := hp _ List.mem_cons_self
    have : Fact p.Prime := ⟨hh⟩
    have hv : padicValInt p b + padicValInt p (x-x') = padicValInt p (b*x-b*x') := by
      rw [← mul_sub,padicValInt.mul h0 (sub_ne_zero.mpr hne)]
    have hn : b*x ≠ b*x' := fun he ↦ hne (mul_left_cancel₀ h0 he)
    let i := padicValInt p b
    let n := i + padicValInt p (x-x')
    have he : cell Y p (b*x) n = cell Y p (b*x') n := by
      unfold n i
      rw [hv]; exact cell_eq (padicValInt_dvd _)
    have hz' : b*x' ∈ cell Y p (b*x) n := he.symm ▸ mem_cell hz p n
    simp only [colour, List.cons.injEq] at hc
    have hl := pair_step hd hh hy hz hn hb hb' hv hc.1
    have hu := ih (B := piece B p i) (B' := piece B' p i) (fun q h ↦ hp q (List.mem_cons_of_mem _ h)) (mem_cell hy p n) hz'
      (mem_filter.mpr ⟨hb,rfl⟩) (mem_filter.mpr ⟨hb',rfl⟩) (by
        intro a ha he
        apply hi a (mem_filter.mp ha).1
        rw [vector_cons,vector_cons,(mem_filter.mp ha).2,he]) hc.2
    have hpos := (piece_nonempty hb p).card_pos
    rw [score,score,vector_cons,List.length_cons,pow_succ']
    simp only [List.headD_cons,List.tail_cons]
    unfold n i at he
    rw [← he,mul_mul_mul_comm]
    have hnn : 0 ≤ rate δ ^ P.length * ((piece B p i).card:ℝ) :=
      mul_nonneg (pow_nonneg (rate_pos hd).le _) (by positivity)
    have h₃ := mul_le_mul hl hu hnn (mul_nonneg
      (zero_le_one.trans (factor_ge hd ..)) (zero_le_one.trans (factor_ge hd ..)))
    refine le_trans (le_of_eq ?_) h₃
    have hpos' : 0 < ((piece B p i).card:ℝ) := by exact_mod_cast hpos
    unfold ratio; field_simp; rfl

theorem pair_bound (hd : 0 < δ) (P : List ℕ) (hp : ∀ p ∈ P, p.Prime)
    {x x' : ℤ} (hne : x ≠ x') (h0 : b ≠ 0) (hy : b*x ∈ Y) (hz : b*x' ∈ Y)
    (hb : b ∈ B) (hb' : b ∈ B') (hi : Set.InjOn (vector P) ↑B)
    (hc : colour P B b = colour P B' b) :
    (rate δ)^P.length * B.card ≤ score δ P (vector P (x-x')) B Y (b*x) b *
      score δ P (vector P (x-x')) B' Y (b*x') b :=
  pair_single hd P hp hne h0 hy hz hb hb' (fun _ ha h ↦ hi ha hb h) hc

lemma colour_size (P : List ℕ) (hb : b ∈ B) :
    (colour P B b).length = P.length ∧ ((colour P B b).sum:ℝ) ≤ log B.card := by
  induction P generalizing B with
  | nil => simp [colour, log_nonneg (show 1 ≤ (B.card:ℝ) by exact_mod_cast card_pos.mpr ⟨_,hb⟩)]
  | cons p P ih =>
    let i := padicValInt p b
    have h₁ := ih (B := piece B p i) (mem_filter.mpr ⟨hb,rfl⟩)
    have h₂ := Nat.floor_le (log_nonneg (ratio_ge hb p))
    have he : log (ratio B p i) = log B.card - log (piece B p i).card :=
      log_div (by exact_mod_cast (card_pos.mpr ⟨_,hb⟩).ne')
        (by exact_mod_cast (piece_nonempty hb p).card_pos.ne')
    rw [colour,List.length_cons,List.length_cons,List.sum_cons,Nat.cast_add]
    exact ⟨congrArg Nat.succ h₁.1,(add_le_add h₂ h₁.2).trans_eq (by rw [he,sub_add_cancel])⟩

lemma geometric (hd : 0 < δ) (I : Finset ℕ) :
    ∑ i ∈ I, exp (-(i:ℝ) * δ) ≤ (1 - exp (-δ))⁻¹ := by
  have h₀ := (exp_pos (-δ)).le
  have h₁ := exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  simp_rw [neg_mul, ← mul_neg,exp_nat_mul]
  rw [← tsum_geometric_of_lt_one h₀ h₁]
  exact (summable_geometric_of_lt_one h₀ h₁).sum_le_tsum _ (fun _ _ ↦ by positivity)

lemma kraft (hd : 0 < δ) (k : ℕ) (S : Finset (List ℕ)) (hs : ∀ s ∈ S, s.length = k) :
    ∑ s ∈ S, exp (-(s.sum:ℝ)*δ) ≤ (1 - exp (-δ))⁻¹ ^ k := by
  have hpos : 0 < 1 - exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  induction k generalizing S with
  | zero =>
    have hl : S ⊆ {[]} := fun s h ↦ mem_singleton.mpr (List.length_eq_zero_iff.mp (hs s h))
    apply le_trans (sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ ↦ by positivity))
    simp
  | succ k ih =>
    let f (s : List ℕ) := s.headD 0
    rw [← sum_fiberwise_of_maps_to (t := S.image f) (g := f) (fun _ h ↦ mem_image_of_mem _ h)]
    calc
      _ ≤ ∑ i ∈ S.image f, exp (-(i:ℝ)*δ) * (1-exp (-δ))⁻¹ ^ k := by
        refine sum_le_sum fun i _ ↦ ?_
        let U := S.filter fun s ↦ f s = i
        have hv : ∀ s ∈ U, s = i :: s.tail ∧ s.tail.length = k := by
          intro s h
          obtain ⟨ha,hb⟩ := mem_filter.mp h
          have hh := hs s ha
          cases s with
          | nil => simp at hh
          | cons a s => change a = i at hb; simpa [hb] using hh
        have hu : ∀ t ∈ U.image List.tail, t.length = k := by
          intro t h; obtain ⟨s,hs,rfl⟩ := mem_image.mp h; exact (hv s hs).2
        have hn : Set.InjOn List.tail ↑U := fun s hs t ht he ↦
          (hv s hs).1.trans ((congrArg (List.cons i) he).trans (hv t ht).1.symm)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (ih _ hu) (exp_pos _).le)
        rw [sum_image hn,mul_sum]
        refine sum_congr rfl fun s hs ↦ ?_
        have he : s.sum = i + s.tail.sum := by simpa using congrArg List.sum (hv s hs).1
        rw [he,Nat.cast_add,neg_add,add_mul,exp_add]
      _ ≤ _ := by
        rw [← sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (geometric hd _) (by positivity)

lemma colour_card (hd : 0 < δ) {S : Finset (List ℕ)} {k : ℕ} {t : ℝ}
    (h : ∀ s ∈ S, s.length = k ∧ (s.sum:ℝ) ≤ t) :
    (S.card:ℝ) ≤ (1-exp (-δ))⁻¹ ^ k * exp (δ*t) := by
  rw [← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
  have he : ∑ _s ∈ S, exp (-(δ*t)) ≤ (1-exp (-δ))⁻¹ ^ k := by
    refine (sum_le_sum ?_).trans (kraft hd k S (fun s hs ↦ (h s hs).1))
    intro s hs
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (h s hs).2 hd.le]
  simpa only [sum_const,nsmul_eq_mul] using he

end Erdos52.Tree
