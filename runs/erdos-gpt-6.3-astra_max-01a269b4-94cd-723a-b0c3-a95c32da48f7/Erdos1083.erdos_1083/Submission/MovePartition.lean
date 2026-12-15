import Submission.Regular
import Submission.Move
import Submission.Partition
import Submission.Sheets

/-!
# Cell moves from polynomial cuts and algebraic sheets

Discard the edges on the cuts. On each endpoint fiber, choose one sheet sample
per remaining sign pattern, so the sheet bound controls the incidence count
used for cell selection.
-/

noncomputable section
namespace Erdos1083
open Filter Finset MvPolynomial

variable {E A T : Type}

/-- Avoidance applies uniformly to a bounded number of cuts, even when the
cuts depend on the chosen dense subset. -/
private lemma discard_zeros {U : Ultrafilter ℕ} {s : ℕ → Finset E} {S : Set (ℕ × E)}
    {x : ℕ × E → T → ℝ} (h : Avoid U s S x) (m D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in (U : Filter ℕ), ∀ t : Finset E, t ⊆ s n → (∀ e ∈ t, (n,e) ∈ S) →
      c * (s n).card ≤ (t.card : ℝ) → ∀ p : Fin m → MvPolynomial T ℝ,
      (∀ l, p l ≠ 0 ∧ (p l).totalDegree ≤ D) →
      ∃ r ⊆ t, (t.card : ℝ) ≤ 2 * r.card ∧ ∀ e ∈ r, ∀ l, eval (x (n,e)) (p l) ≠ 0 := by
  classical
  let ε := c / (2 * ((m : ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hm : 2 * (m : ℝ) * ε ≤ c := by
    calc
      _ ≤ 2 * ((m : ℝ) + 1) * ε := by gcongr; linarith
      _ = c := mul_div_cancel₀ _ (by positivity)
  filter_upwards [h D ε hε] with n hn
  intro t hts hS hct p hp
  let Z (l : Fin m) := (s n).filter fun e => (n,e) ∈ S ∧ eval (x (n,e)) (p l) = 0
  let B := univ.biUnion Z
  have hB : (B.card : ℝ) ≤ (m : ℝ) * ε * (s n).card := by
    calc
      _ ≤ ∑ l, ((Z l).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := univ) (t := Z))
      _ ≤ ∑ _ : Fin m, ε * (s n).card :=
        sum_le_sum fun l _ => (hn (p l) (hp l).1 (hp l).2).le
      _ = _ := by simp [mul_assoc]
  refine ⟨t \ B, sdiff_subset, ?_, ?_⟩
  · have hcover : (t.card : ℝ) ≤ ((t \ B).card : ℝ) + B.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := t) (t := B))
    linarith only [hcover, hB, hct, mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (s n).card)]
  · intro e he l hz
    obtain ⟨het, heB⟩ := mem_sdiff.mp he
    exact heB (mem_biUnion.mpr ⟨l, mem_univ _, mem_filter.mpr ⟨hts het, hS e het, hz⟩⟩)

private def signCode {I : Type} (p : I → MvPolynomial T ℝ) (z : T → ℝ) (l : I) : Bool :=
  decide (0 < eval z (p l))

/-- Restricting to the nonzero edges turns the strict sign classes of `pcuts`
into fibers of a function. Their sizes are at most twice the new average. -/
private lemma code_size {m : ℕ} {t r : Finset E} (x : E → T → ℝ)
    (p : Fin m → MvPolynomial T ℝ) (hr : r ⊆ t) (hhalf : (t.card : ℝ) ≤ 2 * r.card)
    (hne : ∀ e ∈ r, ∀ l, eval (x e) (p l) ≠ 0)
    (hcut : ∀ q : Fin m → Bool, 2 ^ m * (t.filter (fun e => ∀ l,
      if q l then 0 < eval (x e) (p l) else eval (x e) (p l) < 0)).card ≤ t.card) :
    ∀ q, ((r.filter fun e => signCode p (x e) = q).card : ℝ) *
      Fintype.card (Fin m → Bool) ≤ 2 * (r.card : ℝ) := by
  intro q
  have hsub : (r.filter fun e => signCode p (x e) = q) ⊆ t.filter (fun e => ∀ l,
      if q l then 0 < eval (x e) (p l) else eval (x e) (p l) < 0) := by
    intro e he
    obtain ⟨her, rfl⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hr her, fun l => ?_⟩
    simp only [signCode, decide_eq_true_eq]
    split
    · assumption
    · exact lt_of_le_of_ne (le_of_not_gt ‹_›) (hne e her l)
  refine le_trans ?_ hhalf
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, mul_comm]
  exact_mod_cast (Nat.mul_le_mul_left (2 ^ m) (card_le_card hsub)).trans (hcut q)

private def codeBound (C w i k : ℕ) : ℝ :=
  (C : ℝ) * (1 + (k : ℝ) * w * ((w : ℝ) * 2 ^ k)) ^ i

open scoped Classical in
/-- The uniform constant here depends on the sheet data, not the scale,
the particular cuts, or the endpoint. -/
private lemma sheet_codes [Fintype T] {a : E → A} {S : Set (ℕ × E)}
    {x : ℕ × E → T → ℝ} {i : ℕ} (h : Sheet a S x i) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n k : ℕ) (p : Fin (k * Fintype.card T) → MvPolynomial T ℝ)
      (r : Finset E), (∀ l, (p l).totalDegree ≤ Fintype.card T * 2 ^ k) →
      (∀ e ∈ r, (n,e) ∈ S) → (∀ e ∈ r, ∀ l, eval (x (n,e)) (p l) ≠ 0) →
      ∀ v, (((r.filter fun e => a e = v).image fun e => signCode p (x (n,e))).card : ℝ) ≤
        codeBound C (Fintype.card T) i k := by
  obtain ⟨D, u, P, hD, hP⟩ := h
  obtain ⟨C, hC, hbound⟩ := sheetBound (T := Fin i) (F := T) D
  refine ⟨C, hC, ?_⟩
  intro n k p r hdeg hS hne v
  let fiber := r.filter fun e => a e = v
  let codes := fiber.image fun e => signCode p (x (n,e))
  let sample (e : E) := (u (n,e), x (n,e))
  let tag (z : (Fin i → ℝ) × (T → ℝ)) := signCode p z.2
  have hsurj : Set.SurjOn tag (sample '' ↑fiber) ↑codes := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    exact ⟨sample e, ⟨e, he, rfl⟩, rfl⟩
  obtain ⟨G, hG, hinj, hcodes⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  have hsize := hbound p G (P n v) (hD n v)
    (by
      intro z hz f
      obtain ⟨e, he, rfl⟩ := hG hz
      obtain ⟨her, ha⟩ := mem_filter.mp he
      rw [← ha]
      exact hP (n,e) (hS e her) f)
    (by
      intro z hz l
      obtain ⟨e, he, rfl⟩ := hG hz
      exact hne e (mem_filter.mp he).1 l)
    (by
      intro z hz w hw heq
      apply hinj hz hw
      funext l
      exact decide_eq_decide.mpr (heq l))
  rw [Fintype.card_fin] at hsize
  have hsum : ∑ l, (p l).totalDegree ≤ k * Fintype.card T * (Fintype.card T * 2 ^ k) := by
    calc
      _ ≤ ∑ _ : Fin (k * Fintype.card T), Fintype.card T * 2 ^ k :=
        sum_le_sum fun l _ => hdeg l
      _ = _ := by simp
  have hcard : codes.card ≤ C * (1 + k * Fintype.card T * (Fintype.card T * 2 ^ k)) ^ i := by
    rw [← hcodes, card_image_of_injOn hinj]
    exact hsize.trans (by gcongr)
  unfold codeBound
  exact_mod_cast hcard

/-- The slack in a move absorbs fixed constants times any fixed power of `k`. -/
private lemma poly_slack (K : ℝ) (i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, K * (k : ℝ) ^ i ≤ ((2 : ℝ) ^ k) ^ δ := by
  have h2 : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) i h2).const_mul_left K
  filter_upwards [ho.bound zero_lt_one] with k hk
  calc
    _ ≤ ‖K * (k : ℝ) ^ i‖ := le_abs_self _
    _ ≤ 1 * ‖((2 : ℝ) ^ δ) ^ k‖ := hk
    _ = _ := by
      rw [one_mul, Real.norm_of_nonneg (by positivity), ← Real.rpow_mul_natCast (by norm_num),
        mul_comm, Real.rpow_natCast_mul (by norm_num)]

private lemma code_slack (C w i : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 16 * codeBound C w i k ≤ ((2 : ℝ) ^ k) ^ i * ((2 : ℝ) ^ k) ^ δ := by
  let K := (16 : ℝ) * C * (1 + (w : ℝ) * w) ^ i
  filter_upwards [eventually_ge_atTop 1, poly_slack K i hδ] with k hk hK
  have h1 : 1 ≤ (k : ℝ) * 2 ^ k :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (one_le_pow₀ (by norm_num))
  have hb : 1 + (k : ℝ) * w * ((w : ℝ) * 2 ^ k) ≤ 2 ^ k * ((1 + (w : ℝ) * w) * k) := by
    linarith only [h1]
  unfold codeBound
  calc
    _ ≤ 16 * ((C : ℝ) * (2 ^ k * ((1 + (w : ℝ) * w) * k)) ^ i) := by gcongr
    _ = ((2 : ℝ) ^ k) ^ i * (K * (k : ℝ) ^ i) := by simp only [K, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hK (by positivity)

open scoped Classical in
private lemma save_endpoint {a : E → A} {r t u : Finset E} {D δ M : ℝ} {w i : ℕ}
    (hr : r ⊆ t) (hD : 0 < D) (hslack : 16 * M ≤ D ^ i * D ^ δ)
    (hcell : ((u.image a).card : ℝ) * D ^ w ≤ 16 * M * (r.image a).card) :
    D ^ w * occ a u ≤ D ^ i * D ^ δ * occ a t := by
  unfold occ
  rw [mul_comm]
  exact hcell.trans (mul_le_mul hslack (Nat.cast_le.mpr (card_le_card (image_subset_image hr)))
    (Nat.cast_nonneg _) (by positivity))

/-- Polynomial avoidance and sheets at the two endpoints give a cell move
with loss exponents determined by the ambient and sheet dimensions. -/
theorem move_of_data {E X Y T : Type} [Fintype T] {a : E → X} {b : E → Y}
    {U : Ultrafilter ℕ} {s : ℕ → Finset E} {V : Ultrafilter (ℕ × E)}
    {x : ℕ × E → T → ℝ} {i j : ℕ}
    (haz : ∃ S ∈ (V : Filter (ℕ × E)), Avoid U s S x)
    (ha : ∃ S ∈ (V : Filter (ℕ × E)), Sheet a S x i)
    (hb : ∃ S ∈ (V : Filter (ℕ × E)), Sheet b S x j) :
    Move a b U s V (Fintype.card T) i j := by
  classical
  obtain ⟨S, hS, hAvoid⟩ := haz
  obtain ⟨Sa, hSa, hA⟩ := ha
  obtain ⟨Sb, hSb, hB⟩ := hb
  obtain ⟨M, hM, hleft⟩ := sheet_codes hA
  obtain ⟨N, hN, hright⟩ := sheet_codes hB
  let w := Fintype.card T
  refine ⟨S ∩ (Sa ∩ Sb), inter_mem hS (inter_mem hSa hSb), fun δ hδ => ?_⟩
  have hedge : ∀ᶠ k : ℕ in atTop, 8 ≤ ((2 : ℝ) ^ k) ^ δ := by
    simpa only [pow_zero, mul_one] using poly_slack 8 0 hδ
  filter_upwards [hedge, code_slack M w i hδ, code_slack N w j hδ] with k h8 hL hR
  intro c hc
  filter_upwards [discard_zeros hAvoid (k * w) (w * 2 ^ k) hc] with n hn
  intro t hts ht hct htne
  obtain ⟨p, hp, hcut⟩ := pcuts t (fun e => x (n,e)) k
  obtain ⟨r, hr, hhalf, hne⟩ := hn t hts (fun e he => (ht e he).1) hct p hp
  have hrne : r.Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    have htpos : (0 : ℝ) < t.card := Nat.cast_pos.mpr (card_pos.mpr htne)
    linarith only [htpos, hhalf]
  obtain ⟨u, hu, hue, hua, hub⟩ :=
    pick_cell r (fun e => signCode p (x (n,e))) a b (codeBound M w i k) (codeBound N w j k)
      hrne (by unfold codeBound; positivity) (by unfold codeBound; positivity)
      (code_size (fun e => x (n,e)) p hr hhalf hne hcut)
      (hleft n k p r (fun l => (hp l).2) (fun e he => (ht e (hr he)).2.1) hne)
      (hright n k p r (fun l => (hp l).2) (fun e he => (ht e (hr he)).2.2) hne)
  have hcard : (Fintype.card (Fin (k * w) → Bool) : ℝ) = ((2 : ℝ) ^ k) ^ w := by
    simp [pow_mul]
  rw [hcard] at hue hua hub
  refine ⟨u, hu.trans hr, ?_, save_endpoint hr (by positivity) hL hua,
    save_endpoint hr (by positivity) hR hub⟩
  unfold count
  calc
    _ ≤ 2 * (r.card : ℝ) := hhalf
    _ ≤ 2 * (4 * ((2 : ℝ) ^ k) ^ w * u.card) := mul_le_mul_of_nonneg_left hue (by norm_num)
    _ = ((2 : ℝ) ^ k) ^ w * 8 * u.card := by ring
    _ ≤ _ := by gcongr

end Erdos1083
