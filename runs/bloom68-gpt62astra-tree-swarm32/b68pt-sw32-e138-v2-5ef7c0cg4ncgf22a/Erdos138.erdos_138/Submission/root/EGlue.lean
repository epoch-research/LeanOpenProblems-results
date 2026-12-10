import Submission.EPoly

/-! Counting the positions seen by the two sparse tables. Outside bad prime
fibers each position of the modular table is visited at most twice; the integer
table has this property on every fiber. -/

namespace E138
open Finset
open scoped Classical
variable {Y : Type*} {k : ℕ}

noncomputable def goodPos (w : Fin k → Y) (p : Y → ℕ) (A : ℕ) : Finset (Fin k) :=
  univ.filter fun i => ¬ p (w i) ∣ A

noncomputable def badPos (w : Fin k → Y) (p : Y → ℕ) (A : ℕ) : Finset (Fin k) :=
  univ.filter fun i => p (w i) ∣ A

noncomputable def shortPos (w : Fin k → Y) (p : Y → ℕ) (A T : ℕ) : Finset (Fin k) :=
  (goodPos w p A).filter fun i => (fiber w (w i)).card < T

private noncomputable def longPos (w : Fin k → Y) (p : Y → ℕ) (A T : ℕ) : Finset (Fin k) :=
  (goodPos w p A).filter fun i => T ≤ (fiber w (w i)).card

private theorem count_partition (w : Fin k → Y) (p : Y → ℕ) (A T : ℕ) :
    (badPos w p A).card + (shortPos w p A T).card + (longPos w p A T).card = k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => p (w i) ∣ A)
  have h' := card_filter_add_card_filter_not (s := goodPos w p A)
    (fun i => (fiber w (w i)).card < T)
  simpa only [←Nat.add_assoc, shortPos, longPos, not_lt] using (show
    (badPos w p A).card + (((goodPos w p A).filter fun i => (fiber w (w i)).card < T).card +
      ((goodPos w p A).filter fun i => ¬(fiber w (w i)).card < T).card) = k by
        rw [h']; simpa only [card_univ, Fintype.card_fin,goodPos,badPos] using h)

noncomputable def midQueries (w : Fin k → Y) (z : Fin k → ℕ) (p : Y → ℕ) (M A : ℕ) :
    Finset (Y × Fin (M+1)) :=
  (goodPos w p A).image fun i => (w i, msite M (p (w i)) (z i))

noncomputable def lastQueries (w : Fin k → Y) (z : Fin k → ℕ) (R : ℕ) : Finset (Y × Fin (R+1)) :=
  univ.image fun i => (w i, site R (z i))

theorem card_midQueries_le (w : Fin k → Y) (z : Fin k → ℕ) (p : Y → ℕ) (M A : ℕ) :
    (midQueries w z p M A).card ≤ k :=
  card_image_le.trans ((card_le_univ _).trans_eq (by simp))

theorem card_lastQueries_le (w : Fin k → Y) (z : Fin k → ℕ) (R : ℕ) : (lastQueries w z R).card ≤ k :=
  card_image_le.trans_eq (by simp)

private theorem pullback_two {ι Z : Type*} [DecidableEq Z] (s : Finset ι) (f : ι → Z) (P : Z → Prop) [DecidablePred P]
    (hm : ∀ v, (s.filter fun i => f i = v).card ≤ 2) :
    (s.filter fun i => P (f i)).card ≤ 2*((s.image f).filter P).card := by
  rw [filter_image]
  apply bound_card_from_fibers
  intro v
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hm v)

private theorem mid_error_bound {M A r : ℕ} (w : Fin k → Y) (z : Fin k → ℕ) (p : Y → ℕ)
    (hrep : ∀ y, QuadraticFiber w z A y) (hp : ∀ y, (p y).Prime ∧ k ≤ p y ∧ p y ≤ M)
    (f : Y → Fin (M+1) → Bool)
    (he : ((midQueries w z p M A).filter fun v => f v.1 v.2 = true).card < r) :
    ((goodPos w p A).filter fun i => f (w i) (msite M (p (w i)) (z i)) = true).card < 2*r := by
  let pair (i : Fin k) := (w i, msite M (p (w i)) (z i))
  suffices hm : ∀ v, ((goodPos w p A).filter fun i => pair i = v).card ≤ 2 by
    have h := pullback_two (goodPos w p A) pair (fun v => f v.1 v.2 = true) hm
    simpa only [pair, midQueries] using h.trans_lt (Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 2))
  rintro ⟨y,v⟩
  by_cases h : p y ∣ A
  · have hem : ((goodPos w p A).filter fun i => pair i = (y,v)) = ∅ := by
      ext i
      simp [goodPos]
      intro hi he
      have hw : w i = y := congrArg Prod.fst he
      exact hi (hw.symm ▸ h)
    rw [hem]; simp
  · apply (Finset.card_le_card ?_).trans ((hrep y).rep.mod_mult (hp y).1 (hp y).2.1 (hp y).2.2 h v)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    have e1 : w i = y := congrArg Prod.fst hi'
    have e2 : msite M (p (w i)) (z i) = v := congrArg Prod.snd hi'
    exact mem_filter.mpr ⟨(mem_fiber ..).mpr e1, e1 ▸ e2⟩

private theorem last_error_bound {R A r : ℕ} (w : Fin k → Y) (z : Fin k → ℕ)
    (hrep : ∀ y, QuadraticFiber w z A y) (ha : 0 < A) (hz : ∀ i, z i ≤ R)
    (f : Y → Fin (R+1) → Bool)
    (he : ((lastQueries w z R).filter fun v => f v.1 v.2 = true).card < r) :
    (univ.filter fun i => f (w i) (site R (z i)) = true).card < 2*r := by
  let pair (i : Fin k) := (w i, site R (z i))
  suffices hm : ∀ v, (univ.filter fun i => pair i = v).card ≤ 2 by
    have h := pullback_two univ pair (fun v => f v.1 v.2 = true) hm
    simpa only [pair,lastQueries] using h.trans_lt (Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 2))
  rintro ⟨y,v⟩
  apply (Finset.card_le_card ?_).trans ((hrep y).rep.int_mult ha hz v)
  intro i hi
  have hi' := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨(mem_fiber ..).mpr (congrArg Prod.fst hi'),congrArg Prod.snd hi'⟩

private theorem xor_count {ι : Type*} [Fintype ι] (s s' : Finset ι) (h : s ⊆ s') (g f : ι → Bool)
    (b : Bool) : (s.filter fun i => g i = b).card ≤
    (univ.filter fun i => (g i ^^ f i) = b).card + (s'.filter fun i => f i = true).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  obtain ⟨hs, hb⟩ := mem_filter.mp hi
  cases hf : f i with
  | true => exact mem_union_right _ (mem_filter.mpr ⟨h hs,hf⟩)
  | false => exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rwa [hf, Bool.xor_false]⟩)

private theorem prelim_long_fiber {M A q T : ℕ} (w : Fin k → Y) (z : Fin k → ℕ) (p : Y → ℕ)
    (y : Y) [NeZero (p y)] (hp : (p y).Prime ∧ k ≤ p y ∧ p y ≤ M) (hgood : ¬p y ∣ A)
    (hlong : T ≤ (fiber w y).card) (P : QuadRep w z A y) (g : Y → Bool) (f : Y → Fin (M+1) → Bool)
    (hrob : ∀ S ∈ modSets M (p y) k T, ∀ b : Bool,
      S.card ≤ 16*q*(S.filter fun v => f y v = b).card) (b : Bool) :
    (fiber w y).card ≤ 32*q*((fiber w y).filter fun i =>
      (g (w i) ^^ f (w i) (msite M (p (w i)) (z i))) = b).card := by
  let s := fiber w y
  let u i := msite M (p y) (z i)
  have hi := P.mod_image_mem hp.1 hp.2.1 hp.2.2 hgood hlong
  have h1 := bound_card_from_fibers s u (P.mod_mult hp.1 hp.2.1 hp.2.2 hgood)
  have h2 := hrob _ hi (g y ^^ b)
  rw [filter_image] at h2
  have hs : (s.filter fun i => f y (u i) = (g y ^^ b)) ⊆ (fiber w y).filter (fun i =>
      (g (w i) ^^ f (w i) (msite M (p (w i)) (z i))) = b) := by
    intro i hi
    obtain ⟨him,hie⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨him,?_⟩
    rw [(mem_fiber ..).mp him]
    change (g y ^^ f y (u i)) = b
    rw [hie]; cases g y <;> cases b <;> rfl
  calc
    _ ≤ 2*(s.image u).card := h1
    _ ≤ 2*(16*q*((s.filter fun i => f y (u i) = (g y ^^ b)).image u).card) := Nat.mul_le_mul_left _ h2
    _ ≤ 2*(16*q*_) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_image_le.trans (card_le_card hs)))
    _ = _ := by ring

private theorem prelim_long [Fintype Y] {M A q T : ℕ} (w : Fin k → Y) (z : Fin k → ℕ) (p : Y → ℕ)
    [∀ y, NeZero (p y)] (hp : ∀ y, (p y).Prime ∧ k ≤ p y ∧ p y ≤ M)
    (hrep : ∀ y, QuadraticFiber w z A y) (g : Y → Bool) (f : Y → Fin (M+1) → Bool)
    (hrob : ∀ y S, S ∈ modSets M (p y) k T → ∀ b : Bool,
      S.card ≤ 16*q*(S.filter fun v => f y v = b).card) (b : Bool) :
    (longPos w p A T).card ≤ 32*q*(univ.filter fun i =>
      (g (w i) ^^ f (w i) (msite M (p (w i)) (z i))) = b).card := by
  let YS := univ.filter fun y => ¬p y ∣ A ∧ T ≤ (fiber w y).card
  let pre i := (g (w i) ^^ f (w i) (msite M (p (w i)) (z i)))
  let s := univ.filter fun i => pre i = b
  have h1 : (longPos w p A T).card = ∑ y ∈ YS, (fiber w y).card := by
    trans (univ.filter fun i => w i ∈ YS).card
    · congr 1; ext i
      simp [YS, longPos, goodPos]
    · exact (sum_card_fiberwise_eq_card_filter univ YS w).symm
  have h2 (y : Y) (hy : y ∈ YS) : (fiber w y).card ≤ 32*q*(s.filter fun i => w i = y).card := by
    obtain ⟨hne, hl⟩ := (mem_filter.mp hy).2
    have h := prelim_long_fiber w z p y (hp y) hne hl (hrep y).rep g f (hrob y) b
    suffices hh : ((fiber w y).filter fun i => pre i = b) = s.filter (fun i => w i = y) by
      rwa [←hh]
    ext i
    simp [s, and_comm]
  change _ ≤ 32*q*s.card
  calc
    _ = _ := h1
    _ ≤ ∑ y ∈ YS, 32*q*(s.filter fun i => w i = y).card := sum_le_sum h2
    _ = 32*q*(s.filter fun i => w i ∈ YS).card := by
      rw [←mul_sum]; exact congrArg (32*q*·) (sum_card_fiberwise_eq_card_filter s YS w)
    _ ≤ _ := Nat.mul_le_mul_left _ (card_filter_le ..)

/-- Every progression sees both colors after the two sparse corrections. -/
theorem edge_hits_both [Fintype Y] {M R A H T q r₂ r₃ : ℕ}
    (w : Fin k → Y) (z : Fin k → ℕ) (p : Y → ℕ) [∀ y, NeZero (p y)]
    (hp : ∀ y, (p y).Prime ∧ k ≤ p y ∧ p y ≤ M)
    (ha : 0 < A) (hA : A ≤ R) (hz : ∀ i, z i ≤ R) (hrep : ∀ y, QuadraticFiber w z A y)
    (hH : 2 ≤ H) (hq : 2 ≤ q) (hr₂ : 64*r₂ ≤ k) (hr₃ : 1000*q*r₃ ≤ k)
    (g : Y → Bool) (f : Y → Fin (M+1) → Bool) (l : Y → Fin (R+1) → Bool)
    (hsig : (∀ y, (fiber w y).card < H) →
      10*(badPos w p A).card ≤ k ∧ (8*k ≤ 10*(shortPos w p A T).card → ∀ b : Bool,
      k ≤ 8*((shortPos w p A T).filter fun i => g (w i) = b).card))
    (hrob : ∀ y S, S ∈ modSets M (p y) k T → ∀ b : Bool,
      S.card ≤ 16*q*(S.filter fun v => f y v = b).card)
    (hmix : ∀ y S, S ∈ intSets R k H → ∀ b : Bool,
      ∃ v ∈ S, ((g y ^^ f y (msite M (p y) v.val)) ^^ l y v) = b)
    (hf : ((midQueries w z p M A).filter fun v => f v.1 v.2 = true).card < r₂)
    (hl : ((lastQueries w z R).filter fun v => l v.1 v.2 = true).card < r₃)
    (b : Bool) : ∃ i : Fin k,
      ((g (w i) ^^ f (w i) (msite M (p (w i)) (z i))) ^^ l (w i) (site R (z i))) = b := by
  by_cases hhuge : ∃ y, H ≤ (fiber w y).card
  · obtain ⟨y, hy⟩ := hhuge
    obtain ⟨v, hv, hb⟩ := hmix y _ ((hrep y).rep.int_image_mem ha hA hz hy hH) b
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨i,by simpa only [(mem_fiber ..).mp hi,site_val (hz i)] using hb⟩
  push Not at hhuge
  obtain ⟨hbad, hshort⟩ := hsig hhuge
  let er i := f (w i) (msite M (p (w i)) (z i))
  let pre i := (g (w i) ^^ er i)
  let cnt := (univ.filter fun i => pre i = b).card
  have margin : k ≤ 320*q*cnt := by
    by_cases hlong : k ≤ 10*(longPos w p A T).card
    · exact hlong.trans ((Nat.mul_le_mul_left 10 (prelim_long w z p hp hrep g f hrob b)).trans_eq
        (by change 10*(32*q*cnt) = 320*q*cnt; ring))
    · have hp1 := count_partition w p A T
      have weight := hshort (by omega) b
      have he := mid_error_bound w z p hrep hp f hf
      have loss := xor_count (shortPos w p A T) (goodPos w p A) (filter_subset ..) (g ∘ w) er b
      change ((shortPos w p A T).filter fun i => g (w i) = b).card ≤ cnt +
        ((goodPos w p A).filter fun i => er i = true).card at loss
      change ((goodPos w p A).filter fun i => er i = true).card < 2*r₂ at he
      exact (show k ≤ 16*cnt by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have he := last_error_bound w z hrep ha hz l hl
  by_contra! hmono
  have hsub : (univ.filter fun i => pre i = b) ⊆ univ.filter (fun i => l (w i) (site R (z i)) = true) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! hh
    apply hmono i
    change (pre i ^^ _) = b
    rw [Bool.eq_false_iff.mpr hh, Bool.xor_false]
    exact (mem_filter.mp hi).2
  have hcount : cnt < 2*r₃ := (card_le_card hsub).trans_lt he
  have hlt := Nat.mul_lt_mul_of_pos_left hcount (show 0 < 320*q by positivity)
  have hle : 320*q*(2*r₃) ≤ 1000*q*r₃ := by nlinarith only [Nat.zero_le (q*r₃)]
  omega

end E138
