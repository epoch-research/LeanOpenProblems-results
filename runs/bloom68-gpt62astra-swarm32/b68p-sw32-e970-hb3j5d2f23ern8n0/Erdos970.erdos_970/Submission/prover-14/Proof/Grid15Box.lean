import Mathlib

/-!
# Finite numerical box selection

`Layout` allows a different arity and a different finite tag type over every primary
key. Its volume always counts the *whole* target × Cartesian product, including
cells where a score is masked to zero. No disjointness of the coordinate regions,
positivity of the scores, nor lower bound on every volume is required.
-/

namespace Grid15.Box

open Finset

/-- Weighted pigeonholing with a volume *upper bound*. Empty boxes cannot carry mass. -/
theorem exists_weighted {α : Type*} (I : Finset α) (W a : α → ℝ) {Q C : ℝ}
    (hQ : 0 < Q) (hC : 0 < C) (hn : ∀ i ∈ I, 0 ≤ W i)
    (hz : ∀ i ∈ I, W i = 0 → a i = 0) (hw : ∑ i ∈ I, W i ≤ C)
    (ha : Q ≤ ∑ i ∈ I, a i) :
    ∃ i ∈ I, 0 < W i ∧ Q / C * W i ≤ a i := by
  have hp : (∑ _i ∈ I, (0 : ℝ)) < ∑ i ∈ I, a i := by simpa using hQ.trans_le ha
  obtain ⟨k, hk, hka⟩ := exists_lt_of_sum_lt hp
  have hkw : 0 < W k := lt_of_le_of_ne (hn k hk) (fun e => hka.ne (hz k hk e.symm).symm)
  by_contra! h
  have hs := sum_lt_sum (g := fun i => Q / C * W i) (s := I) (f := a) (fun i hi => by
    rcases (hn i hi).eq_or_lt with he | he
    · rw [hz i hi he.symm, ← he, mul_zero]
    · exact (h i hi he).le) ⟨k, hk, h k hk hkw⟩
  rw [← mul_sum] at hs
  exact (ha.trans_lt hs).not_ge (by
    calc _ ≤ Q / C * C := mul_le_mul_of_nonneg_left hw (div_nonneg hQ.le hC.le)
         _ = Q := div_mul_cancel₀ Q hC.ne')

/-- One bit multiplies the *entire* signed score, not individual cells. -/
def sign (neg : Bool) : ℝ := if neg then -1 else 1

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

/-- Full finite box family. `tags g` may itself be a dependent sum of choices. -/
structure Layout (γ : Type*) (τ : γ → Type*) where
  primary : Finset γ
  tags : (g : γ) → Finset (τ g)
  dim : γ → ℕ
  axes : (g : γ) → Fin (dim g) → Finset ℕ
  target : γ → Finset ℕ

namespace Layout

variable {γ : Type*} {τ : γ → Type*} (D : Layout γ τ)

abbrev Cell := (g : γ) × (τ g × ℕ × (Fin (D.dim g) → ℕ))

def cells : Finset D.Cell :=
  D.primary.sigma (fun g => (D.tags g) ×ˢ ((D.target g) ×ˢ Fintype.piFinset (D.axes g)))

def volume (g : γ) : ℕ := (D.target g).card * ∏ i, (D.axes g i).card

noncomputable def score (f : D.Cell → ℝ) (g : γ) (j : τ g) : ℝ :=
  ∑ s ∈ D.target g, ∑ t ∈ Fintype.piFinset (D.axes g), f ⟨g, j, s, t⟩

@[simp] theorem mem_cells {g : γ} {j : τ g} {s : ℕ} {t : Fin (D.dim g) → ℕ} :
    (⟨g, j, s, t⟩ : D.Cell) ∈ D.cells ↔
      g ∈ D.primary ∧ j ∈ D.tags g ∧ s ∈ D.target g ∧ t ∈ Fintype.piFinset (D.axes g) := by
  simp [cells]

theorem card_cells : D.cells.card = ∑ g ∈ D.primary, (D.tags g).card * D.volume g := by
  simp [cells, volume, card_sigma, card_product, Fintype.card_piFinset]

theorem sum_cells (f : D.Cell → ℝ) : ∑ c ∈ D.cells, f c =
    ∑ g ∈ D.primary, ∑ j ∈ D.tags g, D.score f g j := by
  simp only [cells, sum_sigma, sum_product, score]

/-- An encoding need only be injective on actual decompositions, not all candidates. -/
theorem card_of_injection {π : Type*} (T : Finset π) (enc : π → D.Cell)
    (hmem : ∀ z ∈ T, enc z ∈ D.cells) (hinj : Set.InjOn enc ↑T) :
    T.card ≤ ∑ g ∈ D.primary, (D.tags g).card * D.volume g :=
  (card_le_card_of_injOn enc hmem hinj).trans_eq D.card_cells

/-- Push a signed sum along an injection and zero-extend on the *full* boxes. -/
theorem sum_of_injection {π : Type*} [DecidableEq D.Cell] (T : Finset π) (enc : π → D.Cell)
    (hmem : ∀ z ∈ T, enc z ∈ D.cells) (hinj : Set.InjOn enc ↑T) (f : D.Cell → ℝ) :
    ∑ z ∈ T, f (enc z) = ∑ g ∈ D.primary, ∑ j ∈ D.tags g,
        D.score (fun c => if c ∈ T.image enc then f c else 0) g j := by
  rw [← D.sum_cells, ← sum_filter, ← sum_image hinj]
  have heq : D.cells.filter (· ∈ T.image enc) = T.image enc := by
    ext c
    exact mem_filter.trans (and_iff_right_of_imp (by rintro hc; obtain ⟨z,hz,rfl⟩ := mem_image.mp hc; exact hmem z hz))
  rw [heq]

/-- Volume bound by cancellation of a per-key scale: `W_g ≤ H Z_g` and
`(#tags_g) Z_g ≤ U`. For instance `H = 2^R` if all axes have card at most `2P_i`. -/
theorem total_volume_le (Z : γ → ℝ) {U H : ℝ} (hH : 0 ≤ H)
    (hv : ∀ g ∈ D.primary, (D.volume g : ℝ) ≤ H * Z g)
    (ht : ∀ g ∈ D.primary, ((D.tags g).card : ℝ) * Z g ≤ U) :
    (D.cells.card : ℝ) ≤ D.primary.card * (H * U) := by
  rw [D.card_cells, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro g hg
  rw [Nat.cast_mul]
  calc _ ≤ (D.tags g).card * (H * Z g) := mul_le_mul_of_nonneg_left (hv g hg) (by positivity)
       _ = H * ((D.tags g).card * Z g) := by ring
       _ ≤ H * U := mul_le_mul_of_nonneg_left (ht g hg) hH

/-- The factor `2^R` for coarse axis estimates; the target counts as one axis. -/
theorem volume_le_of_axes {g : γ} {P : Fin (D.dim g) → ℕ} {S R : ℕ}
    (hr : D.dim g + 1 ≤ R) (hs : (D.target g).card ≤ 2 * S)
    (hp : ∀ i, (D.axes g i).card ≤ 2 * P i) :
    D.volume g ≤ 2 ^ R * (S * ∏ i, P i) := by
  calc
    D.volume g ≤ (2*S) * ∏ i, (2 * P i) := Nat.mul_le_mul hs (prod_le_prod' (fun i _ => hp i))
    _ = 2 ^ (D.dim g + 1) * (S * ∏ i, P i) := by
      rw [prod_mul_distrib]; simp [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)

/-- Combined coarse dyad/tag budget. The scale is the product of *all* lower
endpoints, including the target. `E` can pay for extra tags per positive
cofactor. No factor counting orders, nor any disjointness assumption, is needed. -/
theorem total_volume_le_of_axes_tags (S : γ → ℕ) (P : ∀ g, Fin (D.dim g) → ℕ)
    (R : ℕ) {U E : ℝ} (hr : ∀ g ∈ D.primary, D.dim g+1 ≤ R)
    (hs : ∀ g ∈ D.primary, (D.target g).card ≤ 2 * S g)
    (hp : ∀ g ∈ D.primary, ∀ i, (D.axes g i).card ≤ 2 * P g i)
    (hz : ∀ g ∈ D.primary, 0 < S g * ∏ i, P g i)
    (ht : ∀ g ∈ D.primary, ((D.tags g).card : ℝ) ≤
      U / ((S g * ∏ i, P g i : ℕ) : ℝ) * E) :
    (D.cells.card : ℝ) ≤ D.primary.card * ((2 : ℝ)^R * (U * E)) := by
  let Z g := S g * ∏ i, P g i
  apply D.total_volume_le (fun g => (Z g : ℝ)) (by positivity)
  · intro g hg
    exact_mod_cast D.volume_le_of_axes (hr g hg) (hs g hg) (hp g hg)
  · intro g hg
    have hz' : (0 : ℝ) < Z g := by exact_mod_cast hz g hg
    exact (mul_le_mul_of_nonneg_right (ht g hg) hz'.le).trans_eq (by
      change U / (Z g : ℝ) * E * Z g = U * E; field_simp)

/-- Selection on variable-dimensional boxes with dependent tags. The conclusion
excludes an empty target or product even if many such boxes were budgeted. -/
theorem select (f : D.Cell → ℝ) {C Q : ℝ} (hC : 0 < C) (hQ : 0 < Q)
    (hv : (D.cells.card : ℝ) ≤ C)
    (ha : Q ≤ ∑ g ∈ D.primary, ∑ j ∈ D.tags g, D.score f g j) :
    ∃ g ∈ D.primary, ∃ j ∈ D.tags g, 0 < D.volume g ∧ Q / C * D.volume g ≤ D.score f g j := by
  let I := D.primary.sigma D.tags
  have hvol : (∑ a ∈ I, (D.volume a.1 : ℝ)) ≤ C := by
    simpa only [I, sum_sigma, sum_const, nsmul_eq_mul, D.card_cells, Nat.cast_sum, Nat.cast_mul] using hv
  have hzero (g : γ) (j : τ g) (h : (D.volume g : ℝ) = 0) : D.score f g j = 0 := by
    have hz : ((D.target g) ×ˢ Fintype.piFinset (D.axes g)).card = 0 := by
      simpa only [card_product, Fintype.card_piFinset, volume] using (Nat.cast_eq_zero.mp h)
    rw [score, ← sum_product', card_eq_zero.mp hz, sum_empty]
  obtain ⟨⟨g,j⟩, hm, hp, h⟩ := exists_weighted I (fun a => (D.volume a.1 : ℝ))
    (fun a => D.score f a.1 a.2) hQ hC (fun _ _ => by positivity)
    (fun a _ => hzero a.1 a.2) hvol (by simpa only [I, sum_sigma] using ha)
  exact ⟨g, (mem_sigma.mp hm).1, j, (mem_sigma.mp hm).2, Nat.cast_pos.mp hp, h⟩

/-- Absolute global input costs only a single sign bit. -/
theorem select_abs (f : D.Cell → ℝ) {C Q : ℝ} (hC : 0 < C) (hQ : 0 < Q)
    (hv : (D.cells.card : ℝ) ≤ C) (ha : Q ≤ |∑ c ∈ D.cells, f c|) :
    ∃ g ∈ D.primary, ∃ j ∈ D.tags g, ∃ b : Bool, 0 < D.volume g ∧
      Q / C * D.volume g ≤ D.score (fun c => sign b * f c) g j := by
  obtain ⟨b, hb⟩ : ∃ b, |∑ c ∈ D.cells, f c| = sign b * ∑ c ∈ D.cells, f c := by
    rcases abs_choice (∑ c ∈ D.cells, f c) with h | h
    · exact ⟨false, by simpa only [sign, Bool.false_eq_true, ↓reduceIte, one_mul] using h⟩
    · exact ⟨true, by simpa [sign] using h⟩
  rw [hb, mul_sum, D.sum_cells] at ha
  obtain ⟨g, hg, j, hj, h⟩ := D.select _ hC hQ hv ha
  exact ⟨g, hg, j, hj, b, h⟩

end Layout

/-- Enumerate genuinely positive integral cofactors; there is **no** `+1` in
this count when the upper bound is nonintegral or less than one. -/
noncomputable def cofactors (U Z : ℝ) : Finset ℕ := Icc 1 ⌊U / Z⌋₊

theorem mem_cofactors {U Z : ℝ} (hZ : 0 < Z) {j : ℕ} :
    j ∈ cofactors U Z ↔ 0 < j ∧ (j : ℝ) * Z ≤ U := by
  rcases j with _ | j
  · simp [cofactors]
  · simpa [cofactors] using
      ((Nat.le_floor_iff' (R := ℝ) (a := U / Z) (Nat.succ_ne_zero j)).trans (le_div_iff₀ hZ))

theorem cofactors_card_mul {U Z : ℝ} (hU : 0 ≤ U) (hZ : 0 < Z) :
    ((cofactors U Z).card : ℝ) * Z ≤ U := by
  simp only [cofactors, Nat.card_Icc, Nat.add_sub_cancel]
  exact (le_div_iff₀ hZ).mp (Nat.floor_le (div_nonneg hU hZ.le))

/-- Add an arbitrary extra finite tag set to each cofactor. -/
theorem cofactor_extra_budget {τ : ℕ → Type*} (extra : ∀ j, Finset (τ j)) {U Z E : ℝ}
    (hU : 0 ≤ U) (hZ : 0 < Z) (hE : 0 ≤ E)
    (he : ∀ j ∈ cofactors U Z, ((extra j).card : ℝ) ≤ E) :
    (((cofactors U Z).sigma extra).card : ℝ) * Z ≤ U * E := by
  have h : (((cofactors U Z).sigma extra).card : ℝ) ≤ ((cofactors U Z).card : ℝ) * E := by
    rw [card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum he
  calc _ ≤ (((cofactors U Z).card : ℝ) * E) * Z := mul_le_mul_of_nonneg_right h hZ.le
       _ = (((cofactors U Z).card : ℝ) * Z) * E := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (cofactors_card_mul hU hZ) hE

/-- Base `D+1` with digits `a+1`. Zero is a terminator, not a coordinate.
Thus lists of *different lengths* and all permutations are accounted for. -/
def listKey (D : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (D+1) * listKey D l + (a+1)

theorem listKey_injOn (D : ℕ) : Set.InjOn (listKey D) {l | ∀ a ∈ l, a < D} := by
  intro l hl t ht h
  induction l generalizing t with
  | nil => cases t <;> simp_all [listKey]
  | cons a l ih =>
    cases t with
    | nil => simp [listKey] at h
    | cons b t =>
      have ha : a+1 < D+1 := Nat.succ_lt_succ (hl a (by simp))
      have hb : b+1 < D+1 := Nat.succ_lt_succ (ht b (by simp))
      have h₁ := congrArg (· % (D+1)) h
      have h₂ := congrArg (· / (D+1)) h
      simp only [listKey, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h₁
      simp only [listKey, Nat.mul_add_div (Nat.succ_pos D), Nat.div_eq_of_lt ha,
        Nat.div_eq_of_lt hb, Nat.add_zero] at h₂
      exact congrArg₂ List.cons (by omega) (ih (fun x hx => hl x (by simp [hx]))
        (fun x hx => ht x (by simp [hx])) h₂)

theorem listKey_lt_pow {D R : ℕ} {l : List ℕ} (ha : ∀ a ∈ l, a < D) (hl : l.length ≤ R) :
    listKey D l < (D + 1)^R := by
  suffices h : listKey D l < (D+1)^l.length from
    h.trans_le (Nat.pow_le_pow_right (by omega) hl)
  clear hl
  induction l with
  | nil => simp [listKey]
  | cons a l ih =>
    have hi := ih (fun x hx => ha x (by simp [hx]))
    have h := Nat.mul_le_mul_left (D+1) (Nat.succ_le_of_lt hi)
    have h' := ha a (by simp)
    simp only [listKey, List.length_cons, pow_succ']
    rw [Nat.mul_succ] at h
    omega

/-- Count arbitrary primary metadata by an ordered list identifier; injectivity
is only required on the chosen finset. -/
theorem card_keys_le {γ : Type*} (G : Finset γ) (key : γ → List ℕ) {D R : ℕ}
    (hi : Set.InjOn key ↑G) (hd : ∀ g ∈ G, ∀ a ∈ key g, a < D)
    (hr : ∀ g ∈ G, (key g).length ≤ R) : G.card ≤ (D+1)^R := by
  rw [← card_range ((D+1)^R)]
  apply card_le_card_of_injOn (fun g => listKey D (key g))
  · exact fun g hg => mem_range.mpr (listKey_lt_pow (hd g hg) (hr g hg))
  · exact fun x hx y hy h => hi hx hy (listKey_injOn D (hd x hx) (hd y hy) h)

end Grid15.Box
