import Submission.Core

/-! # Sparse simultaneous Boolean tables

We sample independent bits only on the finite union of the words' supports. Two
exponential potentials control the creation of hits of either color and the number
of flips in protected words, respectively.
-/

namespace E138

private def coversWord {κ : Type*} {k : ℕ} (s : Finset κ) (w : Word κ k) : Prop :=
  ∀ (i : Fin k) (v : κ), w i = some v → v ∈ s

private lemma sum_counts_apply {κ : Type*} [DecidableEq κ] {k : ℕ} {s : Finset κ}
    {w : Word κ k} (hw : coversWord s w) (f : κ → ℝ) :
    (∑ v : s, (count w v : ℝ) * f v) = ∑ i, (w i).elim 0 f := by
  rw [Finset.sum_coe_sort s (fun v => (count w v : ℝ) * f v)]
  simp_rw [count, Finset.natCast_card_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  cases h : w i with
  | none => simp
  | some v => simp [ite_mul, hw i v h]

private lemma sum_counts_mass {κ : Type*} [DecidableEq κ] {k : ℕ} {s : Finset κ}
    {w : Word κ k} (hw : coversWord s w) : (∑ v : s, (count w v : ℝ)) = mass w := by
  have h := sum_counts_apply hw (fun _ => 1)
  simp only [mul_one] at h
  rw [h, mass, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases w i <;> simp

private lemma sum_counts_hits {κ : Type*} [DecidableEq κ] {k : ℕ} {s : Finset κ}
    {w : Word κ k} (hw : coversWord s w) (bit : κ → Bool) (c : Bool) (t : ℝ) :
    (∑ v : s, if bit v = c then t * (count w v : ℝ) else 0) = t * (hits w bit c : ℝ) := by
  have h := sum_counts_apply hw (fun v => if bit v = c then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  have hh : (hits w bit c : ℝ) = ∑ i, (w i).elim 0 (fun v => if bit v = c then (1 : ℝ) else 0) := by
    rw [hits, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases w i <;> simp
  rw [hh, ← h, Finset.mul_sum]
  simp [mul_ite]

private def extendBit {κ : Type*} [DecidableEq κ] (s : Finset κ) (g : s → Bool) (v : κ) : Bool :=
  if hv : v ∈ s then g ⟨v, hv⟩ else false

private lemma extendBit_on {κ : Type*} [DecidableEq κ] {s : Finset κ} (g : s → Bool) (v : s) :
    extendBit s g v = g v := by simp [extendBit, v.property]

/- Finite Bernoulli averages. -/

section Bernoulli

private noncomputable def bitWt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private noncomputable def tableWt {ι : Type*} [Fintype ι] (p : ℝ) (g : ι → Bool) : ℝ :=
  ∏ i, bitWt p (g i)

private noncomputable def tableMean {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ g, tableWt p g * f g

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma tableMean_exp (p : ℝ) (f : ι → Bool → ℝ) :
    tableMean p (fun g => Real.exp (∑ i, f i (g i))) =
      ∏ i, ((1 - p) * Real.exp (f i false) + p * Real.exp (f i true)) := by
  classical
  unfold tableMean tableWt
  simp_rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => bitWt p b * Real.exp (f i b))]
  simp [bitWt, add_comm]

private lemma tableMean_one (p : ℝ) : tableMean p (fun _ : ι → Bool => 1) = 1 := by
  simpa using tableMean_exp p (fun (_ : ι) (_ : Bool) => 0)

private lemma tableMean_add (p : ℝ) (f h : (ι → Bool) → ℝ) :
    tableMean p (fun g => f g + h g) = tableMean p f + tableMean p h := by
  simp [tableMean, mul_add, Finset.sum_add_distrib]

private lemma tableMean_scale (p a : ℝ) (f : (ι → Bool) → ℝ) :
    tableMean p (fun g => a * f g) = a * tableMean p f := by
  simp only [tableMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros; ring

private lemma tableMean_sum {α : Type*} (p : ℝ) (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    tableMean p (fun g => ∑ a ∈ s, f a g) = ∑ a ∈ s, tableMean p (f a) := by
  simp only [tableMean, Finset.mul_sum]
  exact Finset.sum_comm

private lemma exists_table_lt {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (f : (ι → Bool) → ℝ)
    (hf : tableMean p f < 1) : ∃ g, f g < 1 := by
  by_contra! h
  have hw (g : ι → Bool) : 0 ≤ tableWt p g := by
    apply Finset.prod_nonneg
    intro i _
    unfold bitWt
    split <;> linarith
  have : tableMean p (fun _ : ι → Bool => 1) ≤ tableMean p f :=
    Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (hw g)
  linarith [tableMean_one (ι := ι) p]

end Bernoulli

/- One-key and word exponential moments. -/

private lemma exp_neg_half {u : ℝ} (hu : 1 ≤ u) : Real.exp (-u) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (by norm_num)]
  simpa using Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hu)

/-- On `[0,1]` the chord above `exp (-x)` has slope at most `-1 / 2`. -/
private lemma exp_neg_chord {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  calc
    Real.exp (-x) = Real.exp ((1 - x) * 0 + x * (-1)) := by ring_nf
    _ ≤ (1 - x) * Real.exp 0 + x * Real.exp (-1) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) hx (by ring)
    _ ≤ 1 - x / 2 := by
      rw [Real.exp_zero]
      linarith [mul_le_mul_of_nonneg_left (exp_neg_half (u := 1) le_rfl) hx]

private lemma create_factor {p r q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hx : 0 ≤ r * q) (hx' : r * q ≤ 1) (a c : Bool) :
    (1 - p) * Real.exp (if xor a false = c then -r * q else 0) +
      p * Real.exp (if xor a true = c then -r * q else 0) ≤ Real.exp ((-p * r / 2) * q) := by
  have hch : Real.exp (-r * q) ≤ 1 - r * q / 2 := by simpa using exp_neg_chord hx hx'
  have hs : (1 - p) + p * Real.exp (-r * q) ≤ 1 - p * (r * q / 2) := by
    linarith [mul_le_mul_of_nonneg_left hch hp]
  have hl : (1 - p) * Real.exp (-r * q) + p ≤ (1 - p) + p * Real.exp (-r * q) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 1 - Real.exp (-r * q) by linarith)]
  have he : 1 - p * (r * q / 2) ≤ Real.exp ((-p * r / 2) * q) := by
    convert Real.one_sub_le_exp_neg (p * (r * q / 2)) using 2; ring
  cases a <;> cases c <;> simp <;>
    first | simpa using hs.trans he | simpa using hl.trans (hs.trans he)

/-- An absent key contributes one. For a present key the factor is at most two,
which is at most `exp q` since the multiplicity `q` is a positive integer. -/
private lemma protect_factor {u : ℝ} (hu : 1 ≤ u) {q : ℕ} (hq : q ≤ 2) :
    (1 - Real.exp (-u)) + Real.exp (-u) * Real.exp ((u / 2) * q) ≤ Real.exp (q : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · simp
  · have hqr : (q : ℝ) ≤ 2 := by exact_mod_cast hq
    have hqr' : (1 : ℝ) ≤ q := by exact_mod_cast hpos
    have harg : -u + (u / 2) * q ≤ 0 := by
      nlinarith [mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hqr)]
    rw [← Real.exp_add]
    linarith [Real.exp_le_one_iff.mpr harg, Real.exp_pos (-u),
      Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr hqr')]

private lemma word_mgf {κ : Type*} [DecidableEq κ] {k : ℕ} {s : Finset κ} {w : Word κ k}
    (hw : coversWord s w) (p t : ℝ) (bit : κ → Bool → Bool) (c : Bool) :
    tableMean p (fun g : s → Bool => Real.exp (t * (hits w (fun v => bit v (extendBit s g v)) c : ℝ))) =
      ∏ v : s, ((1 - p) * Real.exp (if bit v false = c then t * (count w v : ℝ) else 0) +
        p * Real.exp (if bit v true = c then t * (count w v : ℝ) else 0)) := by
  let f (v : s) (b : Bool) : ℝ := if bit v b = c then t * (count w v : ℝ) else 0
  have h (g : s → Bool) : t * (hits w (fun v => bit v (extendBit s g v)) c : ℝ) = ∑ v, f v (g v) := by
    simpa only [f, extendBit_on] using (sum_counts_hits hw (fun v => bit v (extendBit s g v)) c t).symm
  simp_rw [h]
  exact tableMean_exp p f

private lemma create_mgf {κ : Type*} [DecidableEq κ] {k : ℕ} {s : Finset κ} {w : Word κ k}
    (hw : coversWord s w) {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hr : 0 ≤ r)
    (hc : ∀ v : κ, r * (count w v : ℝ) ≤ 1) («prefix» : κ → Bool) (c : Bool) :
    tableMean p (fun g : s → Bool =>
      Real.exp (-r * (hits w (fun v => xor («prefix» v) (extendBit s g v)) c : ℝ))) ≤
      Real.exp ((-p * r / 2) * (mass w : ℝ)) := by
  rw [word_mgf hw p (-r) (fun v b => xor («prefix» v) b) c]
  calc
    _ ≤ ∏ v : s, Real.exp ((-p * r / 2) * (count w v : ℝ)) := by
      apply Finset.prod_le_prod
      · intro v _
        have : 0 ≤ 1 - p := by linarith
        positivity
      · intro v _
        exact create_factor hp hp' (mul_nonneg hr (Nat.cast_nonneg _)) (hc v) («prefix» v) c
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum, sum_counts_mass hw]

private lemma protect_mgf {κ : Type*} [DecidableEq κ] {k : ℕ} {s : Finset κ} {w : Word κ k}
    (hw : coversWord s w) {u : ℝ} (hu : 1 ≤ u) (hc : ∀ v, count w v ≤ 2) :
    tableMean (Real.exp (-u)) (fun g : s → Bool =>
      Real.exp ((u / 2) * (hits w (extendBit s g) true : ℝ))) ≤ Real.exp (k : ℝ) := by
  rw [word_mgf hw (Real.exp (-u)) (u / 2) (fun _ b => b) true]
  simp only [Bool.false_eq_true, if_false, if_true, Real.exp_zero, mul_one]
  calc
    _ ≤ ∏ v : s, Real.exp (count w v : ℝ) := by
      apply Finset.prod_le_prod
      · intro v _
        have : 0 ≤ 1 - Real.exp (-u) := by linarith [exp_neg_half hu]
        positivity
      · intro v _
        exact protect_factor hu (hc v)
    _ = Real.exp (mass w : ℝ) := by rw [← Real.exp_sum, sum_counts_mass hw]
    _ ≤ Real.exp (k : ℝ) := by
      apply Real.exp_le_exp.mpr
      exact_mod_cast (show mass w ≤ k by simpa [mass] using
        (Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => (w i).isSome)))

/-- A single sparse Boolean table meets all creation and protection constraints. The
key type need not be finite: the bits outside the joint support can be set to false. -/
theorem exists_table {κ : Type*} [DecidableEq κ] {k L : ℕ} (hL : 0 < L)
    (create protect : Finset (Word κ k)) («prefix» : κ → Bool) (u m H : ℝ)
    (hu : 1 ≤ u) (_hm : 0 ≤ m) (_hH : 0 ≤ H)
    (hmass : ∀ w ∈ create, m ≤ (mass w : ℝ))
    (hcreate : ∀ w ∈ create, ∀ v, count w v ≤ L)
    (hprotect : ∀ w ∈ protect, ∀ v, count w v ≤ 2)
    (hcost : (2 : ℝ) * create.card * Real.exp (-(Real.exp (-u)) * m / (4 * L)) +
      protect.card * Real.exp ((k : ℝ) - u * H / 2) < 1) :
    ∃ g : κ → Bool,
      (∀ w ∈ create, ∀ c : Bool,
        Real.exp (-u) * m / 4 ≤ (hits w (fun v => xor («prefix» v) (g v)) c : ℝ)) ∧
      (∀ w ∈ protect, (hits w g true : ℝ) ≤ H) := by
  classical
  let s : Finset κ := (create ∪ protect).biUnion fun w => (Finset.univ.image w).eraseNone
  have covers {w : Word κ k} (hw : w ∈ create ∪ protect) : coversWord s w := by
    intro i v hi
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_eraseNone.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)⟩
  let p := Real.exp (-u)
  let r := (L : ℝ)⁻¹
  let t := p * m / 4
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hp' : p ≤ 1 / 2 := exp_neg_half hu
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hr : 0 < r := inv_pos.mpr hLr
  -- Each potential is at least one if the corresponding constraint fails.
  let A (w : Word κ k) (c : Bool) (g : s → Bool) := Real.exp (r * t) *
    Real.exp (-r * (hits w (fun v => xor («prefix» v) (extendBit s g v)) c : ℝ))
  let B (w : Word κ k) (g : s → Bool) := Real.exp (-u * H / 2) *
    Real.exp ((u / 2) * (hits w (extendBit s g) true : ℝ))
  have boundA (w : Word κ k) (hw : w ∈ create) (c : Bool) :
      tableMean p (A w c) ≤ Real.exp (-p * m / (4 * L)) := by
    have hq (v : κ) : r * (count w v : ℝ) ≤ 1 := calc
      _ ≤ r * L := mul_le_mul_of_nonneg_left (by exact_mod_cast hcreate w hw v) hr.le
      _ = 1 := inv_mul_cancel₀ hLr.ne'
    dsimp only [A]
    rw [tableMean_scale]
    calc
      _ ≤ Real.exp (r * t) * Real.exp ((-p * r / 2) * (mass w : ℝ)) :=
        mul_le_mul_of_nonneg_left (create_mgf (covers (Finset.mem_union_left _ hw))
          hp hp' hr.le hq «prefix» c) (Real.exp_pos _).le
      _ ≤ Real.exp (-(r * t)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        dsimp only [t]
        linarith only [mul_nonneg (mul_nonneg hp hr.le) (sub_nonneg.mpr (hmass w hw))]
      _ = Real.exp (-p * m / (4 * L)) := by
        rw [div_mul_eq_div_div]
        dsimp only [r, t]
        congr 1; ring
  have boundB (w : Word κ k) (hw : w ∈ protect) :
      tableMean p (B w) ≤ Real.exp ((k : ℝ) - u * H / 2) := by
    dsimp only [B]
    rw [tableMean_scale]
    calc
      _ ≤ Real.exp (-u * H / 2) * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left (protect_mgf (covers (Finset.mem_union_right _ hw))
          hu (hprotect w hw)) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let total (g : s → Bool) := (∑ w ∈ create, ∑ c : Bool, A w c g) + ∑ w ∈ protect, B w g
  have havg : tableMean p total < 1 := by
    simp only [total, tableMean_add, tableMean_sum]
    calc
      _ ≤ (∑ _w ∈ create, ∑ _c : Bool, Real.exp (-p * m / (4 * L))) +
          ∑ _w ∈ protect, Real.exp ((k : ℝ) - u * H / 2) :=
        add_le_add (Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun c _ => boundA w hw c)
          (Finset.sum_le_sum fun w hw => boundB w hw)
      _ = (2 : ℝ) * create.card * Real.exp (-p * m / (4 * L)) +
            protect.card * Real.exp ((k : ℝ) - u * H / 2) := by simp [nsmul_eq_mul]; ring
      _ < 1 := hcost
  obtain ⟨g, hg⟩ := exists_table_lt hp (by linarith) total havg
  have hA (w : Word κ k) (c : Bool) : 0 ≤ A w c g := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hB (w : Word κ k) : 0 ≤ B w g := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have hAw (w : Word κ k) : 0 ≤ ∑ c : Bool, A w c g := Finset.sum_nonneg fun c _ => hA w c
  refine ⟨extendBit s g, ?_, ?_⟩
  · intro w hw c
    have h : A w c g < 1 := calc
      _ ≤ ∑ d : Bool, A w d g := Finset.single_le_sum (fun d _ => hA w d) (Finset.mem_univ c)
      _ ≤ ∑ v ∈ create, ∑ d : Bool, A v d g := Finset.single_le_sum (fun v _ => hAw v) hw
      _ ≤ total g := le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => hB v)
      _ < 1 := hg
    dsimp only [A] at h
    rw [← Real.exp_add, Real.exp_lt_one_iff] at h
    change t ≤ _
    apply le_of_lt ∘ (mul_lt_mul_iff_right₀ hr).mp
    linarith only [h]
  · intro w hw
    have h : B w g < 1 := calc
      _ ≤ ∑ v ∈ protect, B v g := Finset.single_le_sum (fun v _ => hB v) hw
      _ ≤ total g := le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => hAw v)
      _ < 1 := hg
    dsimp only [B] at h
    rw [← Real.exp_add, Real.exp_lt_one_iff] at h
    apply le_of_lt ∘ (mul_lt_mul_iff_right₀ (by linarith : 0 < u)).mp
    linarith only [h]

end E138
