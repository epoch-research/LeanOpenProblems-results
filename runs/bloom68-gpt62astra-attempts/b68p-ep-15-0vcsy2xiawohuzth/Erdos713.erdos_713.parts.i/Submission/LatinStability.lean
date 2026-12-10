import FormalConjecturesUtil

/-!
# Stability of closed, almost full partial Latin squares

Rows and columns are completed *separately*: no Latin property of an added cell is used.
The key estimate is in `LatinStability.translationModel`. After indexing the normalized row
permutations `b` by the values in a suitable completed column, define the defect of `w` as
`𝔼 x, permDist (w * b x) (b (w x))`. For each retained row this is small. This formulation
keeps a permutation of the indices as the matching, so defects add under composition.

`LatinStability.TranslationModel.groupModel` rounds differences of retained rows. For two
such differences at distance less than `1/2`, comparing transports on their agreement set
shows that their distance is actually small. This gap allows the rounded product to be
associative and its group to have exponent two. Counting its classes gives
`latin_stability_finite`, and then `latin_stability` for sequences.
-/

namespace E713

open Finset Function
open scoped BigOperators Classical

/-- The Latin and filled-rectangle hypotheses. No restriction is put on a rectangle
containing a hole. -/
structure ClosedPartialLatin {M : ℕ} (T : Fin M → Fin M → Option (Fin M)) : Prop where
  row : ∀ {i x y a}, T i x = some a → T i y = some a → x = y
  col : ∀ {i j x a}, T i x = some a → T j x = some a → i = j
  rect : ∀ {i j x y a b c}, T i x = some a → T j y = some a →
    T i y = some b → T j x = some c → b = c

/-- Number of undefined cells, counted row by row. -/
def latinHoleCount {M : ℕ} (T : Fin M → Fin M → Option (Fin M)) : ℕ :=
  ∑ i, (univ.filter (fun x => T i x = none)).card

namespace LatinStability

noncomputable section

variable {X Y : Type*}

private def bit (P : Prop) : ℝ := if P then 1 else 0

private lemma bit_nn (P : Prop) : 0 ≤ bit P := by simp [bit]; split <;> norm_num
private lemma bit_le (P : Prop) : bit P ≤ 1 := by simp [bit]; split <;> norm_num

private abbrev avg [Fintype X] (f : X → ℝ) : ℝ := 𝔼 x, f x

private lemma monoAvg [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  expect_le_expect fun x _ => h x

private lemma pick [Fintype X] [Nonempty X] {f : X → ℝ} {b : ℝ} (h : avg f ≤ b) : ∃ x, f x ≤ b := by
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty h
  exact ⟨x, hx⟩

private lemma permAvg [Fintype X] (p : Equiv.Perm X) (f : X → ℝ) :
    avg (fun x => f (p x)) = avg f := Fintype.expect_equiv p _ _ fun _ => rfl

private lemma swapAvg [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := expect_comm _ _ _

private lemma avgAdd [Fintype X] (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := expect_add_distrib _ _ _

private lemma avgScale [Fintype X] (c : ℝ) (f : X → ℝ) :
    avg (fun x => c * f x) = c * avg f := (mul_expect _ _ _).symm

private lemma avgConst [Fintype X] [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c :=
  Fintype.expect_const _

private lemma bitFour {P A B C E : Prop} (h : ¬A → ¬B → ¬C → ¬E → ¬P) :
    bit P ≤ bit A + bit B + bit C + bit E := by
  unfold bit; split_ifs <;> norm_num; tauto

private lemma bitAvg [Fintype X] (P : X → Prop) [DecidablePred P] :
    avg (fun x => bit (P x)) = ((univ.filter P).card : ℝ) / Fintype.card X := by
  rw [avg, expect_eq_sum_div_card, card_univ, ← sum_boole P univ]
  congr 1
  apply sum_congr rfl; intro x _; by_cases h : P x <;> simp [bit, h]

/-- Normalized Hamming distance on permutations. -/
def permDist [Fintype X] (u v : Equiv.Perm X) : ℝ := avg fun x => bit (u x ≠ v x)

local notation "D" => permDist

private lemma d_nn [Fintype X] (u v : Equiv.Perm X) : 0 ≤ D u v :=
  expect_nonneg fun _ _ => bit_nn _

private lemma d_le [Fintype X] [Nonempty X] (u v : Equiv.Perm X) : D u v ≤ 1 :=
  expect_le univ_nonempty fun _ _ => bit_le _

@[simp] private lemma d_self [Fintype X] (u : Equiv.Perm X) : D u u = 0 := by
  simp [permDist, bit]

private lemma d_comm [Fintype X] (u v : Equiv.Perm X) : D u v = D v u := by
  simp only [permDist, ne_comm]

private lemma d_tri [Fintype X] (u v w : Equiv.Perm X) : D u w ≤ D u v + D v w := by
  unfold permDist; rw [← expect_add_distrib]
  apply monoAvg; intro x
  by_cases h : u x = v x <;> by_cases h' : v x = w x <;> simp [bit, *] <;> split <;> norm_num

@[simp] private lemma d_left [Fintype X] (u v w : Equiv.Perm X) : D (u*v) (u*w) = D v w := by
  simp [permDist, Equiv.Perm.mul_apply, u.injective.eq_iff]

@[simp] private lemma d_right [Fintype X] (u v w : Equiv.Perm X) : D (u*w) (v*w) = D u v := by
  exact permAvg w (fun x => bit (u x ≠ v x))

/-- Defect of representing the action of `w` on indices by left translation of a table `b`. -/
def transportDefect [Fintype X] (b : X → Equiv.Perm X) (w : Equiv.Perm X) : ℝ :=
  avg fun x => D (w * b x) (b (w x))

private lemma transport_mul [Fintype X] (b : X → Equiv.Perm X) (u v : Equiv.Perm X) :
    transportDefect b (u*v) ≤ transportDefect b u + transportDefect b v := by
  have h := monoAvg (fun x => d_tri (u*(v*b x)) (u*b (v x)) (b (u (v x))))
  rw [avgAdd] at h
  simp only [d_left] at h
  rw [permAvg v (fun y => D (u * b y) (b (u y)))] at h
  simpa only [transportDefect, mul_assoc, Equiv.Perm.mul_apply, add_comm] using h

private lemma transport_inv [Fintype X] (b : X → Equiv.Perm X) (u : Equiv.Perm X) :
    transportDefect b u⁻¹ = transportDefect b u := by
  unfold transportDefect
  rw [← permAvg u (fun x => D (u⁻¹ * b x) (b (u⁻¹ x)))]
  apply expect_congr rfl; intro x _
  change D (u⁻¹ * b (u x)) (b (u.symm (u x))) = _
  rw [u.symm_apply_apply]; rw [← d_left u, ← mul_assoc, mul_inv_cancel, one_mul, d_comm]

/-- Complete a partially injective row (also used for columns). -/
private lemma complete (f : X → Option X) [Finite X]
    (hf : ∀ {x y a}, f x = some a → f y = some a → x = y) :
    ∃ p : Equiv.Perm X, ∀ x, f x ≠ none → f x = some (p x) := by
  let S := {x : X // (f x).isSome}
  let g : S → X := fun x => (f x.val).get x.property
  have hg (x : S) : f x.val = some (g x) := (Option.some_get _).symm
  have gi : Injective g := fun x y e => Subtype.ext (hf (hg x) (e ▸ hg y))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair (fun x : S => x.val) g Subtype.val_injective gi
  refine ⟨p, fun x hx => ?_⟩
  let a : S := ⟨x, Option.isSome_iff_ne_none.mpr hx⟩
  exact (hg a).trans (congrArg some (hp a).symm)

variable {M : ℕ}
private abbrev Sq (M : ℕ) := Fin M → Fin M → Option (Fin M)
private abbrev Perm (M : ℕ) := Equiv.Perm (Fin M)

private def rowLoss (T : Sq M) (i : Fin M) := avg fun x => bit (T i x = none)
private def colLoss (T : Sq M) (x : Fin M) := avg fun i => bit (T i x = none)
private def loss (T : Sq M) := avg (rowLoss T)

private lemma loss_eq (T : Sq M) : loss T = (latinHoleCount T : ℝ) / (M : ℝ)^2 := by
  have hr (i : Fin M) : rowLoss T i = ((univ.filter (fun x => T i x = none)).card : ℝ) / M := by
    unfold rowLoss
    convert bitAvg (fun x => T i x = none) using 2; simp
  simp only [loss, avg, expect_eq_sum_div_card, hr, card_univ, Fintype.card_fin,
    ← sum_div, latinHoleCount, Nat.cast_sum, div_div, sq]

private abbrev Completes (T : Sq M) (p : Fin M → Perm M) :=
  ∀ i x, T i x ≠ none → T i x = some (p i x)

/-- A relative row permutation is nearly an involution. The only excluded points are holes
in the two rows, in the original column or its image under the relative permutation. -/
private lemma relative_inv (T : Sq M) (ht : ClosedPartialLatin T) (p : Fin M → Perm M)
    (hp : Completes T p) (i j : Fin M) :
    D ((p i)⁻¹ * p j) (((p i)⁻¹ * p j)⁻¹) ≤ 2 * (rowLoss T i + rowLoss T j) := by
  let q := (p i)⁻¹ * p j
  have H (x : Fin M) : bit (q x ≠ q⁻¹ x) ≤ bit (T i x = none) + bit (T j x = none) +
      bit (T i (q x) = none) + bit (T j (q x) = none) := by
    apply bitFour; intro h₁ h₂ h₃ h₄
    apply not_not_intro
    have hq : p i (q x) = p j x := by simp [q, Equiv.Perm.mul_apply]
    have hr := ht.rect ((hp i (q x) h₃).trans (congrArg some hq)) (hp j x h₂) (hp i x h₁) (hp j (q x) h₄)
    apply q.injective
    change (p i).symm (p j (q x)) = q (q.symm x)
    rw [← hr, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have h := monoAvg H
  simp only [avgAdd, permAvg q (fun x => bit (T i x = none)),
    permAvg q (fun x => bit (T j x = none))] at h
  change D q q⁻¹ ≤ _
  change D q q⁻¹ ≤ rowLoss T i + rowLoss T j + rowLoss T i + rowLoss T j at h
  linarith

private lemma d_path [Fintype X] (a b c d : Equiv.Perm X) :
    D a d ≤ D a b + D b c + D c d := by linarith [d_tri a b c, d_tri a c d]

private lemma comm_bound [Fintype X] (u v : Equiv.Perm X) :
    D (u*v) (v*u) ≤ D u u⁻¹ + D (u⁻¹*v) (u⁻¹*v)⁻¹ + D v v⁻¹ := by
  simpa only [mul_inv_rev, inv_inv, d_right, d_comm v⁻¹ v] using
    d_path (u*v) (u⁻¹*v) (v⁻¹*u) (v*u)

private lemma swap_relative [Fintype X] (u v : Equiv.Perm X) :
    D (u*v⁻¹) (u*v⁻¹)⁻¹ = D (v⁻¹*u) (v⁻¹*u)⁻¹ := by
  rw [← d_right (u*v⁻¹) (u*v⁻¹)⁻¹ v, ← d_left v⁻¹]
  congr 1 <;> group

/-- A common reference row makes all row permutations nearly commute. Column completions
are in the same coordinates and agree with row completions at the original entries. -/
private lemma row_system [NeZero M] (T : Sq M) (hT : ClosedPartialLatin T) :
    ∃ s c : Fin M → Perm M,
    (∀ i x, T i x ≠ none → c x i = s i x) ∧
    (∀ i j, i ≠ j → 1 - rowLoss T i - rowLoss T j ≤ D (s i) (s j)) ∧
    (∀ i j, D (s i * (s j)⁻¹) (s i * (s j)⁻¹)⁻¹ ≤ 2*(rowLoss T j + rowLoss T i)) ∧
    (∀ i j, D (s i * s j) (s j * s i) ≤ 4*(loss T + rowLoss T i + rowLoss T j)) := by
  choose p hp using fun i => complete (T i) (fun hx hy => hT.row hx hy)
  choose q hq using fun x => complete (fun i => T i x) (fun hi hj => hT.col hi hj)
  obtain ⟨o, ho⟩ : ∃ o, rowLoss T o ≤ loss T := pick le_rfl
  let s (i : Fin M) := (p o)⁻¹ * p i
  let c (x : Fin M) := (p o)⁻¹ * q x
  have hc (i x : Fin M) (h : T i x ≠ none) : c x i = s i x := by
    exact congrArg (p o).symm (Option.some.inj ((hq x i h).symm.trans (hp i x h)))
  have hi (i : Fin M) := relative_inv T hT p hp o i
  have hij (i j : Fin M) : D ((s i)⁻¹ * s j) ((s i)⁻¹ * s j)⁻¹ ≤ 2*(rowLoss T i + rowLoss T j) := by
    have h : (s i)⁻¹ * s j = (p i)⁻¹ * p j := by dsimp [s]; group
    rw [h]; exact relative_inv T hT p hp i j
  refine ⟨s, c, hc, ?_, fun i j => (swap_relative _ _).le.trans (hij j i), ?_⟩
  · intro i j hn
    have H (x : Fin M) : 1 ≤ bit (s i x ≠ s j x) + bit (T i x = none) + bit (T j x = none) := by
      have h (a : T i x ≠ none) (b : T j x ≠ none) : s i x ≠ s j x := by
        rw [← hc i x a, ← hc j x b]; exact (c x).injective.ne hn
      unfold bit; split_ifs <;> norm_num; tauto
    have h := monoAvg H
    simp only [avgConst, avgAdd] at h
    change 1 ≤ D (s i) (s j) + rowLoss T i + rowLoss T j at h
    linarith
  · intro i j
    have hi' (k : Fin M) : D (s k) (s k)⁻¹ ≤ 2 * (rowLoss T o + rowLoss T k) := hi k
    linarith [comm_bound (s i) (s j), hij i j, hi' i, hi' j]

private lemma column_transport [NeZero M] (T : Sq M) (s c : Fin M → Perm M)
    (hc : ∀ i x, T i x ≠ none → c x i = s i x)
    (hs : ∀ i j, D (s i * s j) (s j * s i) ≤ 4*(loss T + rowLoss T i + rowLoss T j))
    (i : Fin M) : transportDefect c (s i) ≤ 4*rowLoss T i + 10*loss T := by
  let w := s i
  have H (x k : Fin M) : bit (w (c x k) ≠ c (w x) k) ≤
      bit (w (s k x) ≠ s k (w x)) + bit (T k x = none) + bit (T k (w x) = none) := by
    have h (a : T k x ≠ none) (b : T k (w x) ≠ none) := And.intro (hc k x a) (hc k (w x) b)
    unfold bit; split_ifs <;> norm_num; grind
  calc
    transportDefect c w ≤ _ := monoAvg (fun x => monoAvg (H x))
    _ = avg (fun k => D (w*s k) (s k*w) + rowLoss T k + rowLoss T k) := by
      rw [swapAvg]; apply congrArg avg; funext k
      rw [avgAdd, avgAdd, permAvg w (fun x => bit (T k x = none))]; rfl
    _ ≤ avg (fun k => 4*(loss T + rowLoss T i + rowLoss T k) + rowLoss T k + rowLoss T k) :=
      monoAvg fun k => by gcongr; exact hs i k
    _ = _ := by simp only [avgAdd, avgScale, avgConst]; change 4*(_ + loss T) + loss T + loss T = _; ring

private lemma reindex_transport [Fintype X] (b c : X → Equiv.Perm X) (a w : Equiv.Perm X) :
    transportDefect b w ≤ transportDefect c w + 2*avg (fun x => D (b x * a) (c x)) := by
  have H (x : X) : D (w * b x) (b (w x)) ≤
      D (b x*a) (c x) + D (w*c x) (c (w x)) + D (b (w x)*a) (c (w x)) := by
    have h := d_path (w*(b x*a)) (w*c x) (c (w x)) (b (w x)*a)
    rw [d_left, ← mul_assoc, d_right, d_comm (c (w x))] at h; exact h
  have h := monoAvg H
  rw [avgAdd, avgAdd, permAvg w (fun x => D (b x*a) (c x))] at h
  change transportDefect b w ≤ _ + transportDefect c w + _ at h
  linarith

/-- Column matching: index the rows by their (completed) values in one column. In these
coordinates the row permutations act approximately by left translation on the row table. -/
private lemma match_rows [NeZero M] (T : Sq M) (s c : Fin M → Perm M)
    (hc : ∀ i x, T i x ≠ none → c x i = s i x)
    (hs : ∀ i, transportDefect c (s i) ≤ 4*rowLoss T i + 10*loss T) :
    ∃ e : Perm M, ∀ i, transportDefect (fun x => s (e x)) (s i) ≤ 4*rowLoss T i + 40*loss T := by
  have hmean := monoAvg hs
  simp only [avgAdd, avgScale, avgConst] at hmean
  change avg (fun i => transportDefect c (s i)) ≤ 4*loss T + 10*loss T at hmean
  let err (x i : Fin M) := D (s i * c x) (c (s i x))
  have hbase : avg (fun x => avg (err x) + colLoss T x) ≤ 15*loss T := by
    rw [avgAdd, swapAvg err]
    have hcol : avg (colLoss T) = loss T := swapAvg (fun x i => bit (T i x = none))
    rw [hcol]; change avg (fun i => transportDefect c (s i)) + loss T ≤ _; linarith
  obtain ⟨z, hz⟩ := pick hbase
  let b (x : Fin M) := s ((c z).symm x)
  let L (x : Fin M) := D (b x * c z) (c x)
  have hl (i : Fin M) : L (c z i) ≤ err z i + bit (T i z = none) := by
    simp only [L, b, Equiv.symm_apply_apply]
    by_cases h : T i z = none
    · have hn := d_nn (s i * c z) (c (s i z)); have hu := d_le (s i * c z) (c (c z i))
      simp only [bit, if_pos h, err]; linarith
    · simp [bit, h, hc i z h, err]
  have hl' := monoAvg hl
  rw [permAvg, avgAdd] at hl'
  change avg L ≤ avg (err z) + colLoss T z at hl'
  refine ⟨(c z).symm, fun i => ?_⟩
  have ht := reindex_transport b c (c z) (s i)
  change transportDefect b (s i) ≤ transportDefect c (s i) + 2*avg L at ht
  change transportDefect b (s i) ≤ _
  linarith [hs i]

/-- A set of translations with *both* separation and near-full product matching.
The action on the indices in the last field is by the very same permutations. -/
structure TranslationModel (M : ℕ) (t : ℝ) where
  table : Fin M → Equiv.Perm (Fin M)
  good : Finset (Fin M)
  size : (1-t)*(M:ℝ) ≤ good.card
  separated : ∀ x ∈ good, ∀ y ∈ good, x ≠ y → 1-2*t ≤ permDist (table x) (table y)
  invol : ∀ x ∈ good, ∀ y ∈ good,
    permDist (table x * (table y)⁻¹) (table x * (table y)⁻¹)⁻¹ ≤ 4*t
  transport : ∀ x ∈ good, transportDefect table (table x) ≤ 44*t

private lemma badMass [Fintype X] [Nonempty X] (G : Finset X) :
    avg (fun x => bit (x ∉ G)) = 1 - (G.card : ℝ) / Fintype.card X := by
  rw [bitAvg]
  have h : univ.filter (fun x => x ∉ G) = Gᶜ := by ext; simp
  rw [h, card_compl, Nat.cast_sub (card_le_univ G), sub_div, div_self]
  exact_mod_cast Fintype.card_ne_zero

private lemma markov_sq [Fintype X] {f : X → ℝ} (hn : ∀ x, 0 ≤ f x) {t : ℝ}
    (ht : 0 ≤ t) (hf : avg f ≤ t^2) : avg (fun x => bit (t < f x)) ≤ t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    have hf0 : avg f = 0 := le_antisymm (by simpa using hf) (expect_nonneg fun x _ => hn x)
    have hz := (Fintype.expect_eq_zero_iff_of_nonneg (show 0 ≤ f from hn)).mp hf0
    simp [hz, bit, avg]
  · have H (x : X) : t * bit (t < f x) ≤ f x := by
      by_cases e : t < f x
      · simpa [bit, e] using e.le
      · simp [bit, e, hn]
    have h' := monoAvg H
    rw [avgScale] at h'; exact (le_of_mul_le_mul_left (a := t) (by linarith [sq t]) h)

/-- Steps 1 and 2 in transport form. This includes the zero-defect case. -/
theorem translationModel {M : ℕ} (hM : 0 < M) (T : Fin M → Fin M → Option (Fin M))
    (hT : ClosedPartialLatin T) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (holes : (latinHoleCount T : ℝ) ≤ t^2 * (M:ℝ)^2) : Nonempty (TranslationModel M t) := by
  let : NeZero M := ⟨hM.ne'⟩
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hl : loss T ≤ t^2 := by rw [loss_eq]; exact (div_le_iff₀ (sq_pos_of_pos hm)).mpr holes
  have hlt : loss T ≤ t := hl.trans (by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')])
  obtain ⟨s,c,hc,hsep,hi,hs⟩ := row_system T hT
  obtain ⟨e, he⟩ := match_rows T s c hc (column_transport T s c hc hs)
  let G := univ.filter (fun x => rowLoss T (e x) ≤ t)
  have hG {x : Fin M} : x ∈ G ↔ rowLoss T (e x) ≤ t := by simp [G]
  refine ⟨⟨fun x => s (e x), G, ?_, ?_, ?_, ?_⟩⟩
  · have hmark := markov_sq (f := fun x => rowLoss T (e x))
        (fun x => expect_nonneg (fun _ _ => bit_nn _)) ht ((permAvg e (rowLoss T)).le.trans hl)
    have hbad : avg (fun x => bit (x ∉ G)) ≤ t := by simpa only [hG, not_le] using hmark
    rw [badMass, Fintype.card_fin] at hbad
    exact (le_div_iff₀ hm).mp (by linarith : 1-t ≤ (G.card : ℝ)/M)
  · intro x hx y hy hne; linarith [hsep _ _ (e.injective.ne hne), hG.mp hx, hG.mp hy]
  · intro x hx y hy; linarith [hi (e x) (e y), hG.mp hx, hG.mp hy]
  · intro x hx; linarith [he (e x), hG.mp hx]

/- Rounding a translation model. -/

/-- If `u` and `v` agree at `x`, transport at `x` compares `u * b x` and `v * b x`
with precisely the same element. Averaging separates the small and large distances. -/
private lemma transport_gap [Fintype X] [Nonempty X] (b : X → Equiv.Perm X) (u v : Equiv.Perm X)
    (huv : D u v < 1/2) : D u v ≤ 2*(transportDefect b u + transportDefect b v) := by
  have H (x : X) : D u v ≤ D (u*b x) (b (u x)) + D (v*b x) (b (v x)) + D u v * bit (u x ≠ v x) := by
    by_cases h : u x = v x
    · have hh := d_tri (u*b x) (b (v x)) (v*b x)
      rw [d_right, d_comm (b (v x)) (v*b x)] at hh
      simpa [bit, h] using hh
    · simp only [bit, if_pos h, mul_one]
      linarith [d_nn (u*b x) (b (u x)), d_nn (v*b x) (b (v x))]
  have hh := monoAvg H
  simp only [avgConst, avgAdd, avgScale] at hh
  change D u v ≤ transportDefect b u + transportDefect b v + D u v * D u v at hh
  nlinarith [mul_nonneg (d_nn u v) (sub_nonneg.mpr huv.le)]

namespace TranslationModel

variable {t : ℝ} (A : TranslationModel M t)

private abbrev Pair := A.good × A.good
private def word (p : A.Pair) : Perm M := A.table p.1 * (A.table p.2)⁻¹

private lemma word_defect (p : A.Pair) : transportDefect A.table (A.word p) ≤ 88*t := by
  have h := transport_mul A.table (A.table p.1) (A.table p.2)⁻¹
  rw [transport_inv] at h; change transportDefect A.table (A.word p) ≤ _ at h
  linarith [A.transport _ p.1.prop, A.transport _ p.2.prop]

private lemma word_invol (p : A.Pair) : D (A.word p) (A.word p)⁻¹ ≤ 4*t :=
  A.invol _ p.1.prop _ p.2.prop

private lemma word_gap [NeZero M] (p q : A.Pair) (h : D (A.word p) (A.word q) < 1/2) :
    D (A.word p) (A.word q) ≤ 352*t := by
  linarith [transport_gap A.table _ _ h, A.word_defect p, A.word_defect q]

private lemma small_bad [NeZero M] : avg (fun x => bit (x ∉ A.good)) ≤ t := by
  rw [badMass, Fintype.card_fin]
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  linarith [(le_div_iff₀ hm).mpr A.size]

/-- Approximate product in the set of row differences. Pick a good matched pair of
indices `x,w x`; the difference of the rows at those indices approximates `w`. -/
private lemma approximate [NeZero M] (ht : t ≤ 1/10000) (p q : A.Pair) :
    ∃ r : A.Pair, D (A.word p * A.word q) (A.word r) ≤ 178*t := by
  let w := A.word p * A.word q
  have hw : transportDefect A.table w ≤ 176*t :=
    (transport_mul _ _ _).trans (by linarith [A.word_defect p, A.word_defect q])
  have havg : avg (fun x => D (w*A.table x) (A.table (w x)) + bit (x ∉ A.good) + bit (w x ∉ A.good)) ≤
      178*t := by
    rw [avgAdd, avgAdd, permAvg w (fun x => bit (x ∉ A.good))]
    change transportDefect A.table w + _ + _ ≤ _; linarith [A.small_bad]
  obtain ⟨x,hx⟩ := pick havg
  have hn := d_nn (w*A.table x) (A.table (w x))
  have hnx := bit_nn (x ∉ A.good)
  have hny := bit_nn (w x ∉ A.good)
  have gx : x ∈ A.good := by
    by_contra h; have he : bit (x ∉ A.good) = 1 := by simp [bit, h]
    linarith
  have gy : w x ∈ A.good := by
    by_contra h; have he : bit (w x ∉ A.good) = 1 := by simp [bit, h]
    linarith
  refine ⟨(⟨w x, gy⟩, ⟨x, gx⟩), ?_⟩
  change D w (A.table (w x) * (A.table x)⁻¹) ≤ _
  rw [← d_right _ _ (A.table x), mul_assoc (A.table (w x)), inv_mul_cancel, mul_one]; linarith

private def classRel [NeZero M] (ht : t ≤ 1/10000) : Setoid A.Pair where
  r p q := D (A.word p) (A.word q) < 1/2
  iseqv := {
    refl := fun _ => by simp
    symm := fun {p q} h => by simpa only [d_comm (A.word q) (A.word p)] using h
    trans := fun {p q r} h₁ h₂ => by
      have a := A.word_gap p q h₁; have b := A.word_gap q r h₂
      linarith [d_tri (A.word p) (A.word q) (A.word r)] }

private abbrev Cls [NeZero M] (ht : t ≤ 1/10000) := Quotient (A.classRel ht)
private abbrev cls [NeZero M] (ht : t ≤ 1/10000) (p : A.Pair) : A.Cls ht := Quotient.mk _ p
private def rep [NeZero M] {ht : t ≤ 1/10000} (q : A.Cls ht) := A.word q.out

private lemma rep_close [NeZero M] (ht : t ≤ 1/10000) (p : A.Pair) :
    D (A.rep (A.cls ht p)) (A.word p) ≤ 352*t :=
  A.word_gap _ _ (Quotient.mk_out (s := A.classRel ht) p)

private lemma eq_of_near [NeZero M] {ht : t ≤ 1/10000} (a b : A.Cls ht) (h : D (A.rep a) (A.rep b) < 1/2) :
    a = b := (Quotient.out_eq a).symm.trans ((Quotient.sound (s := A.classRel ht) h).trans (Quotient.out_eq b))

private def prod [NeZero M] {ht : t ≤ 1/10000} (a b : A.Cls ht) : A.Cls ht :=
  A.cls ht (A.approximate ht a.out b.out).choose

private lemma prod_close [NeZero M] {ht : t ≤ 1/10000} (a b : A.Cls ht) :
    D (A.rep (A.prod a b)) (A.rep a * A.rep b) ≤ 530*t := by
  let h := A.approximate ht a.out b.out
  have hc := A.rep_close ht h.choose
  have hs := h.choose_spec
  rw [d_comm] at hs
  change D (A.rep (A.prod a b)) (A.word h.choose) ≤ 352*t at hc
  change D (A.word h.choose) (A.rep a * A.rep b) ≤ 178*t at hs
  exact (d_tri _ (A.word h.choose) _).trans (by linarith)

end TranslationModel

private lemma d_via [Fintype X] (a b c : Equiv.Perm X) : D a b ≤ D a c + D b c := by
  simpa only [d_comm c b] using d_tri a c b

/-- Algebraic rounding: representatives approximately respect a chosen binary operation;
within the separation radius all four group axioms become exact. -/
private lemma group_laws {K : Type*} [Fintype X] {t : ℝ} (ht : t ≤ 1/10000)
    (r : K → Equiv.Perm X) (F : K → K → K) (e : K)
    (heq : ∀ a b, D (r a) (r b) < 1/2 → a = b)
    (hop : ∀ a b, D (r (F a b)) (r a * r b) ≤ 530*t)
    (hid : D (r e) 1 ≤ 352*t) (hi : ∀ a, D (r a) (r a)⁻¹ ≤ 4*t) :
    ∃ _ : CommGroup K, ∀ a : K, a^2 = 1 := by
  have assoc (a b c : K) : F (F a b) c = F a (F b c) := by
    apply heq
    have L := d_tri (r (F (F a b) c)) (r (F a b)*r c) ((r a*r b)*r c)
    have R := d_tri (r (F a (F b c))) (r a*r (F b c)) (r a*(r b*r c))
    rw [d_right, mul_assoc] at L
    rw [d_left] at R
    have H := d_via (r (F (F a b) c)) (r (F a (F b c))) (r a*(r b*r c))
    linarith [hop (F a b) c, hop a b, hop a (F b c), hop b c]
  have unit (a : K) : F e a = a := by
    apply heq
    have H := d_tri (r (F e a)) (r e*r a) (1*r a); rw [d_right, one_mul] at H
    linarith [hop e a]
  have square (a : K) : F a a = e := by
    apply heq
    have h := hi a; rw [← d_right _ _ (r a), inv_mul_cancel] at h
    have H := d_path (r (F a a)) (r a*r a) 1 (r e); rw [d_comm 1 (r e)] at H
    linarith [hop a a]
  let _ : Mul K := ⟨F⟩
  let _ : One K := ⟨e⟩
  let _ : Inv K := ⟨id⟩
  let _ : Group K := Group.ofLeftAxioms assoc unit square
  -- Since inversion is the identity, the inverse-product law gives commutativity.
  let cg : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun a b => (mul_inv_rev a b : (a*b)⁻¹ = b⁻¹*a⁻¹) }
  exact ⟨cg, fun a => (pow_two a).trans (square a)⟩

/-- Counting the rounded elements: fix a single index at which most of the
representatives pass the transport test. Their target indices are pairwise distinct. -/
private lemma count_upper {K : Type*} [Fintype K] [Nonempty K] [NeZero M] {t : ℝ}
    (b : Fin M → Perm M) (r : K → Perm M)
    (heq : ∀ a a', D (r a) (r a') < 1/2 → a = a')
    (he : ∀ a, transportDefect b (r a) ≤ 88*t) :
    (1-352*t)*(Fintype.card K : ℝ) ≤ (M : ℝ) := by
  let f (a : K) (x : Fin M) := D (r a*b x) (b (r a x))
  have H (a : K) (x : Fin M) : bit (1/4 ≤ f a x) ≤ 4 * f a x := by
    have hn : 0 ≤ f a x := d_nn _ _
    by_cases h : 1/4 ≤ f a x <;> simp only [bit, h, if_true, if_false] <;> linarith
  have hmean (a : K) : avg (fun x => bit (1/4 ≤ f a x)) ≤ 352*t := by
    have h := monoAvg (H a); rw [avgScale] at h
    change _ ≤ 4*transportDefect b (r a) at h; linarith [he a]
  have hmean' := monoAvg hmean
  rw [swapAvg, avgConst] at hmean'
  obtain ⟨x,hx⟩ := pick hmean'
  let S := univ.filter (fun a => f a x < 1/4)
  have hS {a : K} : a ∈ S ↔ f a x < 1/4 := by simp [S]
  have hbad : avg (fun a => bit (a ∉ S)) ≤ 352*t := by simpa only [hS, not_lt] using hx
  have hc : S.card ≤ M := by
    rw [← Fintype.card_fin M, ← Fintype.card_coe S]
    apply Fintype.card_le_of_injective (fun a : S => r a.val x)
    intro a a' ha; apply Subtype.ext; apply heq
    have hp := d_via (r a.val * b x) (r a'.val * b x) (b (r a'.val x))
    rw [d_right] at hp
    have h1 := hS.mp a.prop; have h2 := hS.mp a'.prop
    change D (r a.val*b x) (b (r a.val x)) < 1/4 at h1
    change r a.val x = r a'.val x at ha
    rw [ha] at h1
    change D (r a'.val*b x) (b (r a'.val x)) < 1/4 at h2
    linarith
  rw [badMass] at hbad
  have hn : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs := (le_div_iff₀ hn).mp (by linarith : 1-352*t ≤ (S.card:ℝ)/Fintype.card K)
  exact hs.trans (by exact_mod_cast hc)

namespace TranslationModel

variable {t : ℝ}

/-- The finite elementary abelian 2-group obtained by rounding row differences modulo
Hamming distance `< 1/2`, with lower and upper bounds on its cardinality. -/
theorem groupModel (A : TranslationModel M t) (hM : 0 < M) (ht : t ≤ 1/10000) :
    ∃ (K : Type) (_ : Fintype K) (_ : CommGroup K), (∀ a : K, a^2 = 1) ∧
      (1-t)*(M:ℝ) ≤ (Fintype.card K:ℝ) ∧ (1-352*t)*(Fintype.card K:ℝ) ≤ M := by
  classical
  let : NeZero M := ⟨hM.ne'⟩
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hg : 0 < (A.good.card : ℝ) := (mul_pos (by linarith : 0 < 1-t) hm).trans_le A.size
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < A.good.card by exact_mod_cast hg)
  let o : A.good := ⟨z,hz⟩
  let e := A.cls ht (o,o)
  have hid : D (A.rep e) 1 ≤ 352*t := by simpa [e, word] using A.rep_close ht (o,o)
  let K := A.Cls ht
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Nonempty K := ⟨e⟩
  obtain ⟨cg, hs⟩ := group_laws ht (A.rep : K → _) A.prod e A.eq_of_near A.prod_close hid
    (fun a => A.word_invol a.out)
  refine ⟨K, inferInstance, cg, hs, ?_, ?_⟩
  · suffices hinj : A.good.card ≤ Fintype.card K from A.size.trans (by exact_mod_cast hinj)
    rw [← Fintype.card_coe A.good]
    apply Fintype.card_le_of_injective (fun x : A.good => A.cls ht (x,o))
    intro x y h; by_contra hn
    have hd : D (A.word (x,o)) (A.word (y,o)) < 1/2 := Quotient.exact (s := A.classRel ht) h
    simp only [word, d_right] at hd
    have hxy := A.separated x x.prop y y.prop (Subtype.coe_injective.ne hn)
    linarith
  · exact count_upper A.table A.rep A.eq_of_near (fun a => A.word_defect a.out)

end TranslationModel

end
end LatinStability

/-- Finite Latin stability. With positive order and at most `t² M²` holes, `t ≤ 1/10000`,
the relative distance from the order to a power of two is at most `704 t`. -/
theorem latin_stability_finite {M : ℕ} (hM : 0 < M) (T : Fin M → Fin M → Option (Fin M))
    (hT : ClosedPartialLatin T) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10000)
    (holes : (latinHoleCount T : ℝ) ≤ t^2 * (M:ℝ)^2) :
    ∃ k : ℕ, |(2:ℝ)^k / M - 1| ≤ 704*t := by
  obtain ⟨A⟩ := LatinStability.translationModel hM T hT ht (by linarith) holes
  obtain ⟨K, fK, gK, hs, lo, hi⟩ := A.groupModel hM ht'
  have hp : IsPGroup 2 K := fun a => ⟨1, by simpa only [pow_one] using hs a⟩
  obtain ⟨k,hk⟩ := hp.exists_card_eq
  rw [Nat.card_eq_fintype_card] at hk
  have hc : (Fintype.card K : ℝ) = (2:ℝ)^k := by exact_mod_cast hk
  rw [hc] at lo hi
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlo := (le_div_iff₀ hm).mpr lo
  have hhi : (1-352*t)*((2:ℝ)^k/M) ≤ 1 := by rw [← mul_div_assoc, div_le_one hm]; exact hi
  have hb : 1 ≤ (1-352*t)*(1+704*t) := by
    nlinarith [mul_nonneg ht (by linarith : 0 ≤ 1-704*t)]
  have hhi' := le_of_mul_le_mul_left (hhi.trans hb) (by linarith : 0 < 1-352*t)
  exact ⟨k, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- In particular a fully defined closed Latin square of positive order has order `2^k`. -/
theorem latin_stability_exact {M : ℕ} (hM : 0 < M) (T : Fin M → Fin M → Option (Fin M))
    (hT : ClosedPartialLatin T) (holes : latinHoleCount T = 0) : ∃ k : ℕ, 2^k = M := by
  obtain ⟨k,h⟩ := latin_stability_finite hM T hT (t := 0) le_rfl (by norm_num) (by simp [holes])
  have h' : (2:ℝ)^k / M = 1 := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  exact ⟨k, by exact_mod_cast (div_eq_one_iff_eq hm).mp h'⟩

open Filter Asymptotics Topology

/-- Asymptotic Latin stability for a sequence of closed partial squares whose hole counts
are little-o of the number of cells. -/
theorem latin_stability (M : ℕ → ℕ) (T : ∀ i : ℕ, Fin (M i) → Fin (M i) → Option (Fin (M i)))
    (hM : Tendsto M atTop atTop) (hT : ∀ i, ClosedPartialLatin (T i))
    (holes : (fun i => (latinHoleCount (T i) : ℝ)) =o[atTop] (fun i => (M i : ℝ)^2)) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => (2:ℝ)^(k i) / (M i : ℝ)) atTop (𝓝 1) := by
  let t (i : ℕ) := Real.sqrt ((latinHoleCount (T i) : ℝ)/(M i : ℝ)^2)
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using holes.tendsto_div_nhds_zero.sqrt
  let P (i k : ℕ) := |(2:ℝ)^k / (M i : ℝ) - 1| ≤ 704*t i
  have hev : ∀ᶠ i in atTop, ∃ k, P i k := by
    filter_upwards [hM.eventually_ge_atTop 1, ht.eventually_le_const (by norm_num : (0:ℝ) < 1/10000)] with i hi hs
    apply latin_stability_finite hi (T i) (hT i) (Real.sqrt_nonneg _) hs
    have hm : (M i : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hi).ne'
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hm)]
  let k (i : ℕ) : ℕ := if h : ∃ k, P i k then h.choose else 0
  have hk : ∀ᶠ i in atTop, P i (k i) := hev.mono fun i h => by simpa only [k, dif_pos h] using h.choose_spec
  refine ⟨k, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [hk, ht.eventually_lt_const (by positivity : 0 < ε/704)] with i hi he
  change |(2:ℝ)^(k i) / (M i : ℝ) - 1| ≤ 704*t i at hi
  rw [Real.dist_eq]; linarith

end E713
