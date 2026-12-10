import Submission.Wire713.WedgeBasics

/-!
# Degree and seed budgets for ball extraction

A degree outlier pays for both its count and its degree out of the square-error
budget. An arc with no usable seed pays either out of the missed-wedge budget or
out of the partner incidences of degree outliers. The latter are counted from the
outlier end of the two-walk, so the partner cap applies at exactly the right arcs.
-/

open Finset SimpleGraph
open scoped Classical

namespace Wire713.BallBudget
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def badDegree (d δ : ℝ) : Finset V :=
  univ.filter fun v ↦ δ ^ 2 * d < |(G.degree v : ℝ) - d|

def missRow (M : ℕ) (A : ℝ) (y x : V) : ℕ :=
  ((G.neighborFinset y).filter fun z ↦ ¬ GoodWedge G M A y x z).card

/-- Both defects of this directed arc are small. -/
def Seed (M : ℕ) (d s δ : ℝ) (y x : V) : Prop :=
  G.Adj y x ∧ (missRow G M ((1 - δ ^ 2) * s) y x : ℝ) ≤ δ ^ 2 * G.degree y ∧
    (((partners G M y x ∩ badDegree G d δ).card : ℝ)) ≤ δ ^ 2 * s

lemma degree_bounds {d δ : ℝ} {v : V} (hv : v ∉ badDegree G d δ) :
    (1 - δ ^ 2) * d ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + δ ^ 2) * d := by
  have h : |(G.degree v : ℝ) - d| ≤ δ ^ 2 * d := by simpa [badDegree] using hv
  obtain ⟨hl, hu⟩ := abs_le.mp h
  constructor <;> linarith only [hl, hu]

/-- The variance pays `δ⁴ d²` for each outlier, and pays `δ² d` times
its absolute deviation. In particular their *degree mass* is small as well. -/
theorem degree_outlier_budget {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hvar : (∑ v, ((G.degree v : ℝ) - d) ^ 2) ≤
      6 * δ ^ 10 * (Fintype.card V : ℝ) * d ^ 2) :
    ((badDegree G d δ).card : ℝ) ≤ 6 * δ ^ 6 * (Fintype.card V : ℝ) ∧
    (∑ v ∈ badDegree G d δ, (G.degree v : ℝ)) ≤
      12 * δ ^ 6 * (Fintype.card V : ℝ) * d := by
  let B := badDegree G d δ
  let n : ℝ := Fintype.card V
  let t := δ ^ 2 * d
  let D (v : V) := (G.degree v : ℝ) - d
  have ht : 0 < t := mul_pos (sq_pos_of_pos hδ) hd
  have hB (v : V) (hv : v ∈ B) : t ≤ |D v| := (mem_filter.mp hv).2.le
  have hE : (∑ v ∈ B, (D v) ^ 2) ≤ 6 * δ ^ 10 * n * d ^ 2 :=
    (sum_le_univ_sum_of_nonneg fun v ↦ sq_nonneg (D v)).trans hvar
  have hc : (B.card : ℝ) ≤ 6 * δ ^ 6 * n := by
    apply le_of_mul_le_mul_right (a := t ^ 2) _ (sq_pos_of_pos ht)
    calc
      _ = ∑ _v ∈ B, t ^ 2 := by simp
      _ ≤ ∑ v ∈ B, (D v) ^ 2 := sum_le_sum fun v hv ↦
        (pow_le_pow_left₀ ht.le (hB v hv) 2).trans_eq (sq_abs _)
      _ ≤ _ := hE.trans_eq (by dsimp only [t]; ring)
  have hdev : (∑ v ∈ B, D v) ≤ 6 * δ ^ 8 * n * d := by
    apply le_of_mul_le_mul_right (a := t) _ ht
    calc
      _ = ∑ v ∈ B, D v * t := sum_mul ..
      _ ≤ ∑ v ∈ B, (D v) ^ 2 := by
        refine sum_le_sum fun v hv ↦ ?_
        calc
          _ ≤ |D v| * |D v| := mul_le_mul (le_abs_self _) (hB v hv) ht.le (abs_nonneg _)
          _ = _ := by rw [← sq, sq_abs]
      _ ≤ _ := hE.trans_eq (by dsimp only [t]; ring)
  have he : δ ^ 8 ≤ δ ^ 6 := pow_le_pow_of_le_one hδ.le hδ1 (by decide : 6 ≤ 8)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨hc, ?_⟩
  change (∑ v ∈ B, (G.degree v : ℝ)) ≤ _
  simp only [D, sum_sub_distrib, sum_const, nsmul_eq_mul] at hdev
  have hsmall : 6 * δ ^ 8 * n * d ≤ 6 * δ ^ 6 * n * d := by gcongr
  linarith only [hdev, hsmall, mul_le_mul_of_nonneg_right hc hd.le]

/-- Reversing a two-walk with its middle vertex fixed preserves the heavy-partner
relation, including its diagonal exception. -/
theorem sum_partner_inter (M : ℕ) (B : Finset V) :
    (∑ y, ∑ x ∈ G.neighborFinset y, (partners G M y x ∩ B).card) =
      ∑ w ∈ B, ∑ x ∈ G.neighborFinset w, (partners G M w x).card := by
  have row (x : V) : (∑ y ∈ G.neighborFinset x, (partners G M y x ∩ B).card) =
      ∑ w ∈ G.neighborFinset x ∩ B, (partners G M w x).card := by
    simp_rw [card_eq_sum_ones]
    apply sum_comm'
    intro y w
    simp only [mem_inter, mem_partners, mem_neighborFinset]
    rw [codeg_comm G y w, eq_comm (a := w) (b := y)]
    tauto
  calc
    _ = ∑ x, ∑ y ∈ G.neighborFinset x, (partners G M y x ∩ B).card :=
      sum_comm' (by simp [adj_comm])
    _ = ∑ x, ∑ w ∈ G.neighborFinset x ∩ B, (partners G M w x).card := by simp_rw [row]
    _ = _ := sum_comm' (by simp [adj_comm])

/-- A real-valued budget on outlier partner incidences, normalized by degree mass. -/
theorem partner_inter_budget (M : ℕ) (B : Finset V) {t : ℝ}
    (hcap : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ t) :
    (∑ y, ∑ x ∈ G.neighborFinset y, ((partners G M y x ∩ B).card : ℝ)) ≤
      (∑ w ∈ B, (G.degree w : ℝ)) * t := by
  have h : (∑ y, ∑ x ∈ G.neighborFinset y, ((partners G M y x ∩ B).card : ℝ)) =
      ∑ w ∈ B, ∑ x ∈ G.neighborFinset w, ((partners G M w x).card : ℝ) := by
    exact_mod_cast sum_partner_inter G M B
  rw [h, sum_mul]
  refine sum_le_sum fun w _ ↦ ?_
  simpa only [nsmul_eq_mul, card_neighborFinset_eq_degree] using
    sum_le_card_nsmul (G.neighborFinset w) (fun x ↦ ((partners G M w x).card : ℝ)) t
      fun x hx ↦ hcap w x ((G.mem_neighborFinset w x).mp hx)

/-- A seedless vertex of degree at least `d/2` charges *every* outgoing arc.
The two terms are weighted to use a common threshold without division. -/
private theorem seedless_charge (M : ℕ) {d s δ : ℝ} (hd : 0 < d) (hs : 0 < s)
    (T : Finset V) (hdeg : ∀ y ∈ T, d / 2 ≤ (G.degree y : ℝ))
    (hno : ∀ y ∈ T, ∀ x, ¬ Seed G M d s δ y x) :
    (∑ y ∈ T, (G.degree y : ℝ)) * (δ ^ 2 * d * s) ≤
      (2 * s) * (missedWedges G M ((1 - δ ^ 2) * s) : ℝ) +
        d * (∑ y, ∑ x ∈ G.neighborFinset y, ((partners G M y x ∩ badDegree G d δ).card : ℝ)) := by
  let A := (1 - δ ^ 2) * s
  let m (y x : V) : ℝ := missRow G M A y x
  let b (y x : V) : ℝ := (partners G M y x ∩ badDegree G d δ).card
  have point (y : V) (hy : y ∈ T) (x : V) (hx : x ∈ G.neighborFinset y) :
      δ ^ 2 * d * s ≤ (2 * s) * m y x + d * b y x := by
    have hm0 : 0 ≤ m y x := Nat.cast_nonneg _
    have hb0 : 0 ≤ b y x := Nat.cast_nonneg _
    by_cases hm : m y x ≤ δ ^ 2 * G.degree y
    · have hb : δ ^ 2 * s ≤ b y x := (lt_of_not_ge fun h ↦
        hno y hy x ⟨(G.mem_neighborFinset y x).mp hx, hm, h⟩).le
      nlinarith only [mul_le_mul_of_nonneg_left hb hd.le, mul_nonneg hs.le hm0]
    · have hsmall := mul_le_mul_of_nonneg_left (hdeg y hy) (sq_nonneg δ)
      have hlarge := hsmall.trans (le_of_not_ge hm)
      nlinarith only [mul_le_mul_of_nonneg_right hlarge hs.le, mul_nonneg hd.le hb0]
  have hm : (∑ y, ∑ x ∈ G.neighborFinset y, m y x) = (missedWedges G M A : ℝ) := by
    simp only [m, missRow, missedWedges, Nat.cast_sum]
  calc
    _ = ∑ y ∈ T, ∑ _x ∈ G.neighborFinset y, δ ^ 2 * d * s := by
      simp only [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, sum_mul]
    _ ≤ ∑ y ∈ T, ∑ x ∈ G.neighborFinset y, ((2 * s) * m y x + d * b y x) :=
      sum_le_sum fun y hy ↦ sum_le_sum fun x hx ↦ point y hy x hx
    _ ≤ ∑ y, ∑ x ∈ G.neighborFinset y, ((2 * s) * m y x + d * b y x) :=
      sum_le_univ_sum_of_nonneg fun y ↦ sum_nonneg fun x _ ↦
        add_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
          (mul_nonneg hd.le (Nat.cast_nonneg _))
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, hm, A, b]

/-- Extract simultaneous typical-degree and two-defect seed conditions. This
controls the exceptional *degree sum* as well as the number of exceptions. -/
theorem good_seed_budget (M : ℕ) {d s δ : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100)
    (hpartners : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ (1 + δ ^ 10) * s)
    (hvar : (∑ v, ((G.degree v : ℝ) - d) ^ 2) ≤
      6 * δ ^ 10 * (Fintype.card V : ℝ) * d ^ 2)
    (hmiss : (missedWedges G M ((1 - δ ^ 2) * s) : ℝ) ≤
      10 * δ ^ 8 * (Fintype.card V : ℝ) * d ^ 2) :
    ∃ good : Finset V, (1 - δ) * (Fintype.card V : ℝ) ≤ good.card ∧
      (∑ y ∈ goodᶜ, (G.degree y : ℝ)) ≤ δ * (Fintype.card V : ℝ) * d ∧
      ∀ y ∈ good, y ∉ badDegree G d δ ∧ ∃ x, Seed G M d s δ y x := by
  let n : ℝ := Fintype.card V
  let B := badDegree G d δ
  let good := univ.filter fun y ↦ y ∉ B ∧ ∃ x, Seed G M d s δ y x
  let T := goodᶜ \ B
  have hBsub : B ⊆ goodᶜ := fun y hy ↦ mem_compl.mpr fun hg ↦ (mem_filter.mp hg).2.1 hy
  have hδ1 : δ ≤ 1 := by linarith only [hδmax]
  have hδ2 : δ ^ 2 ≤ δ := by simpa using pow_le_pow_of_le_one hδ.le hδ1 (by decide : 1 ≤ 2)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨hBc, hBd⟩ := degree_outlier_budget G hd hδ hδ1 hvar
  change (B.card : ℝ) ≤ 6 * δ ^ 6 * n at hBc
  change (∑ v ∈ B, (G.degree v : ℝ)) ≤ 12 * δ ^ 6 * n * d at hBd
  have hTd (y : V) (hy : y ∈ T) : d / 2 ≤ (G.degree y : ℝ) := by
    have htyp := (degree_bounds G (mem_sdiff.mp hy).2).1
    have hhalf : 1 / 2 ≤ 1 - δ ^ 2 := by linarith only [hδ2, hδmax]
    linarith only [htyp, mul_le_mul_of_nonneg_right hhalf hd.le]
  have hTno (y : V) (hy : y ∈ T) (x : V) : ¬ Seed G M d s δ y x := by
    obtain ⟨hyng, hynB⟩ := mem_sdiff.mp hy
    exact fun h ↦ mem_compl.mp hyng (mem_filter.mpr ⟨mem_univ _, hynB, x, h⟩)
  have hcap : ∀ y x, G.Adj y x → ((partners G M y x).card : ℝ) ≤ 2 * s := by
    intro y x hxy
    exact (hpartners y x hxy).trans (mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_one₀ hδ.le hδ1 (n := 10)]) hs.le)
  have hpart := (partner_inter_budget G M B hcap).trans
    (mul_le_mul_of_nonneg_right hBd (by positivity))
  have h46 : δ ^ 6 ≤ δ ^ 4 := pow_le_pow_of_le_one hδ.le hδ1 (by decide : 4 ≤ 6)
  have hTmass : (∑ y ∈ T, (G.degree y : ℝ)) ≤ 44 * δ ^ 4 * n * d := by
    apply le_of_mul_le_mul_right (a := δ ^ 2 * d * s) _ (by positivity)
    calc
      _ ≤ _ := seedless_charge G M hd hs T hTd hTno
      _ ≤ (2 * s) * (10 * δ ^ 8 * n * d ^ 2) + d * (12 * δ ^ 6 * n * d * (2 * s)) :=
        add_le_add (mul_le_mul_of_nonneg_left hmiss (by positivity))
          (mul_le_mul_of_nonneg_left hpart hd.le)
      _ = (20 * δ ^ 6 + 24 * δ ^ 4) * n * d * (δ ^ 2 * d * s) := by ring
      _ ≤ _ := by gcongr; linarith only [h46]
  have hTc : (T.card : ℝ) ≤ 88 * δ ^ 4 * n := by
    apply le_of_mul_le_mul_right (a := d / 2) _ (by positivity)
    calc
      _ = ∑ _y ∈ T, d / 2 := by simp
      _ ≤ _ := sum_le_sum hTd
      _ ≤ _ := hTmass.trans_eq (by ring)
  have h42 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ.le hδ1 (by decide : 2 ≤ 4)
  have h100 : 100 * δ ^ 2 ≤ δ := by nlinarith only [mul_le_mul_of_nonneg_left hδmax hδ.le]
  have hc' : (B.card : ℝ) + T.card ≤ δ * n := calc
    _ ≤ (6 * δ ^ 6 + 88 * δ ^ 4) * n := (add_le_add hBc hTc).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h46, h42, h100, sq_nonneg δ]) hn
  have hd' : (∑ y ∈ T, (G.degree y : ℝ)) + (∑ y ∈ B, (G.degree y : ℝ)) ≤ δ * n * d := calc
    _ ≤ (44 * δ ^ 4 + 12 * δ ^ 6) * n * d := (add_le_add hTmass hBd).trans_eq (by ring)
    _ ≤ _ := by gcongr; linarith only [h46, h42, h100, sq_nonneg δ]
  have hparts : (T.card : ℝ) + B.card = goodᶜ.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hBsub
  have htot : (goodᶜ.card : ℝ) + good.card = n := by
    dsimp only [n]; exact_mod_cast card_compl_add_card good
  refine ⟨good, ?_, ?_, fun y hy ↦ (mem_filter.mp hy).2⟩
  · change (1 - δ) * n ≤ _
    linarith only [hparts, htot, hc']
  · rw [← sum_sdiff hBsub]
    exact hd'

end
end Wire713.BallBudget
