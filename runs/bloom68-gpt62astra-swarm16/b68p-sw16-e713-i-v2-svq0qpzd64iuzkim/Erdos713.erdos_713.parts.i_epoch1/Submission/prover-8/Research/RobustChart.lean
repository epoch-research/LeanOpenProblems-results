import Submission.Research.FamilyRigidity

/-!
# Chart rigidity with a bounded number of anti-Fano occurrences

A violating rectangle either has a missing join/meet or gives an exact labelled
occurrence whose first four point roles are its ordered corners. Those corners
determine even the chart, so the latter contribution to the global rectangle
count is at most the number of occurrences, with coefficient one.
-/

open Finset Function

namespace Erdos713.FanoChart

open PartialLatin MetricRounding RigidityNums

universe u v
variable {P : Type u} {L : Type v} {q : ℕ} {G : Geometry P L q}

/- A meet may be absent; the partial decoder also works when `P` is empty. -/
private noncomputable def readMeet (G : Geometry P L q) (l m : L) : Option P := by
  classical exact if h : ∃ p, G.I p l ∧ G.I p m then some h.choose else none

private theorem readMeet_eq {l m : L} (hne : l ≠ m) {p : P} (hl : G.I p l) (hm : G.I p m) :
    readMeet G l m = some p := by
  classical
  have hex : ∃ x, G.I x l ∧ G.I x m := ⟨p, hl, hm⟩
  rw [readMeet, dif_pos hex]
  exact congrArg some (G.meet_unique hne hex.choose_spec.1 hex.choose_spec.2 hl hm)

variable [Fintype P] [Fintype L]

/-- A missing pair, with two objects incident to each endpoint. Use `G.flip`
for a missing meet rather than a missing join. -/
private abbrev PortBlock (G : Geometry P L q) :=
  Σ m : ↥(Trim.missingPairs G.I), {l // G.I m.val.1 l} × {l // G.I m.val.1 l} ×
    {l // G.I m.val.2 l} × {l // G.I m.val.2 l}

open scoped Classical in
private theorem card_portBlock_le (G : Geometry P L q) :
    Fintype.card (PortBlock G) ≤ (Trim.missingPairs G.I).card * q ^ 4 := by
  have h (p : P) : Fintype.card {l // G.I p l} ≤ q := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (G.pport p)
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _m : ↥(Trim.missingPairs G.I), q ^ 4 := by
      apply sum_le_sum
      intro m _
      simp only [Fintype.card_prod]
      rw [show q ^ 4 = q * (q * (q * q)) by ring]
      gcongr <;> exact h _
    _ = _ := by simp

private abbrev RobustCode (G : Geometry P L q) :=
  (↥(Trim.missingPairs G.I) × P × P) ⊕ PortBlock G.flip ⊕ PortBlock G ⊕ AntiWitness.Occurrence G.I

private noncomputable def readCorners (G : Geometry P L q) : RobustCode G → Option (P × P × P × P)
  | .inl (bc, a, d) => some (a, bc.val.1, bc.val.2, d)
  | .inr (.inl ⟨_, a, d, b, c⟩) => some (a.val, b.val, c.val, d.val)
  | .inr (.inr (.inl ⟨_, ab, cd, ad, bc⟩)) => do
    let a ← readMeet G ab.val ad.val
    let b ← readMeet G ab.val bc.val
    let c ← readMeet G cd.val bc.val
    let d ← readMeet G cd.val ad.val
    return (a, b, c, d)
  | .inr (.inr (.inr w)) => some (w.pts 0, w.pts 1, w.pts 2, w.pts 3)

private theorem exists_robustCode (C : Chart G) (r : Rectangle C.lab) :
    ∃ w : RobustCode G, readCorners G w = some (r.a.val, r.b.val, r.c.val, r.d.val) := by
  classical
  by_cases hBC : ∃ t, G.I r.b.val t ∧ G.I r.c.val t
  case neg =>
    exact ⟨.inl (⟨(r.b.val, r.c.val), Trim.mem_missingPairs.mpr hBC⟩, r.a.val, r.d.val), rfl⟩
  obtain ⟨t, bt, ct⟩ := hBC
  have R := C.antiRectangle_of_rectangle r
  have dAD : G.I r.d.val (C.ray r.a 2) := R.sym_ad ▸ C.on_ray r.d 2
  by_cases hmeet : ∃ z, G.I z (C.ray r.a 2) ∧ G.I z t
  case neg =>
    have miss : (C.ray r.a 2, t) ∈ Trim.missingPairs G.flip.I := Trim.mem_missingPairs.mpr hmeet
    exact ⟨.inr (.inl ⟨⟨_, miss⟩, ⟨_, C.on_ray r.a 2⟩, ⟨_, dAD⟩, ⟨_, bt⟩, ⟨_, ct⟩⟩), rfl⟩
  obtain ⟨z, zAD, zt⟩ := hmeet
  by_cases hXz : ∃ u, G.I (C.x 0) u ∧ G.I z u
  · obtain ⟨u, Xu, zu⟩ := hXz
    exact ⟨.inr (.inr (.inr (C.antiWitness R bt ct zt zAD zu Xu))), rfl⟩
  have miss : (C.x 0, z) ∈ Trim.missingPairs G.I := Trim.mem_missingPairs.mpr hXz
  refine ⟨.inr (.inr (.inl ⟨⟨_, miss⟩, ⟨_, C.dir_ray r.a 0⟩, ⟨_, C.dir_ray r.c 0⟩,
    ⟨_, zAD⟩, ⟨_, zt⟩⟩)), ?_⟩
  have row_ne_t (p : C.Cell) : C.ray p 0 ≠ t :=
    fun h ↦ R.dir_not_on_BC bt ct 0 (h ▸ C.dir_ray p 0)
  have cd_ne_ad : C.ray r.c 0 ≠ C.ray r.a 2 := by
    rw [R.row_cd, R.sym_ad]
    exact (C.ray_inj r.d).ne (by decide)
  have bAB : G.I r.b.val (C.ray r.a 0) := R.row_ab ▸ C.on_ray r.b 0
  have dCD : G.I r.d.val (C.ray r.c 0) := R.row_cd ▸ C.on_ray r.d 0
  simp [readCorners, readMeet_eq ((C.ray_inj r.a).ne (by decide : (0 : Fin 3) ≠ 2))
    (C.on_ray r.a 0) (C.on_ray r.a 2), readMeet_eq (row_ne_t r.a) bAB bt,
    readMeet_eq (row_ne_t r.c) (C.on_ray r.c 0) ct, readMeet_eq cd_ne_ad dCD dAD]

/-- Robust missing-pair count: in the fourth case, charge the chart and its
rectangle to the occurrence itself, with no multiplicity factor. -/
theorem sum_card_rectangle_le_missingPairs_add_occurrences (G : Geometry P L q)
    [Fintype (AntiWitness.Occurrence G.I)] :
    (∑ C : Chart G, Fintype.card (Rectangle C.lab)) ≤
      (Trim.missingPairs G.I).card * Fintype.card P ^ 2 +
      ((Trim.missingPairs (Trim.transpose G.I)).card + (Trim.missingPairs G.I).card) * q ^ 4 +
      Fintype.card (AntiWitness.Occurrence G.I) := by
  classical
  choose enc henc using fun r : Σ C : Chart G, Rectangle C.lab ↦ exists_robustCode r.1 r.2
  have inj : Injective enc := by
    intro r s h
    apply rectangle_corners_injective G
    exact Option.some.inj ((henc r).symm.trans ((congrArg (readCorners G) h).trans (henc s)))
  calc
    _ = Fintype.card (Σ C : Chart G, Rectangle C.lab) := Fintype.card_sigma.symm
    _ ≤ Fintype.card (RobustCode G) := Fintype.card_le_of_injective enc inj
    _ ≤ _ := by
      simp only [RobustCode, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe]
      have hl : Fintype.card (PortBlock G.flip) ≤ (Trim.missingPairs (Trim.transpose G.I)).card * q ^ 4 :=
        card_portBlock_le G.flip
      linarith only [hl, card_portBlock_le G]

/-- Uniform version with at most `B` missing ordered pairs on either side. -/
theorem sum_card_rectangle_le_add_occurrences (G : Geometry P L q) [Fintype (AntiWitness.Occurrence G.I)]
    {B : ℕ} (hP : Fintype.card P = q ^ 2) (hp : (Trim.missingPairs G.I).card ≤ B)
    (hl : (Trim.missingPairs (Trim.transpose G.I)).card ≤ B) :
    (∑ C : Chart G, Fintype.card (Rectangle C.lab)) ≤
      3 * B * q ^ 4 + Fintype.card (AntiWitness.Occurrence G.I) := by
  apply (sum_card_rectangle_le_missingPairs_add_occurrences G).trans
  rw [hP]
  linarith only [Nat.mul_le_mul_right (q ^ 4) hp, Nat.mul_le_mul_right (q ^ 4) hl]

/-- Complete the partial tables simultaneously. Each occurrence contributes at
most nine to the total relative-row and table error budget. -/
theorem total_error_le_add_occurrences (G : Geometry P L q) [Fintype (AntiWitness.Occurrence G.I)]
    {B : ℕ} (hP : Fintype.card P = q ^ 2) (hp : (Trim.missingPairs G.I).card ≤ B)
    (hl : (Trim.missingPairs (Trim.transpose G.I)).card ≤ B) :
    ∃ T : Chart G → LatinRows (Fin q),
      (∑ C : Chart G, (9 * relativeRowError (T C) + 3 * q * tableError (T C))) ≤
        144 * B * q ^ 4 + 39 * Fintype.card (Chart G) * q ^ 2 + 9 * Fintype.card (AntiWitness.Occurrence G.I) := by
  classical
  choose T _h hW hD using fun C : Chart G ↦ exists_completion C.lab C.two_lab_inj
  refine ⟨T, ?_⟩
  let miss (C : Chart G) := q ^ 2 - Fintype.card C.Cell
  let rect (C : Chart G) := Fintype.card (Rectangle C.lab)
  have hmiss : (∑ C, miss C) ≤ Fintype.card (Chart G) * q + 3 * B * q ^ 3 :=
    (sum_holes G hP).trans (by gcongr)
  have hrect : (∑ C, rect C) ≤ 3 * B * q ^ 4 + Fintype.card (AntiWitness.Occurrence G.I) :=
    sum_card_rectangle_le_add_occurrences G hP hp hl
  calc
    _ ≤ ∑ C : Chart G, (39 * q * miss C + 9 * rect C) := sum_le_sum fun C _ ↦ by
      have hi := Nat.mul_le_mul_left (3 * q) (hW C)
      change _ ≤ 3 * q * miss C at hi
      have hd := hD C
      change _ ≤ 4 * q * miss C + rect C at hd
      linarith only [hi, hd]
    _ = 39 * q * (∑ C, miss C) + 9 * (∑ C, rect C) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by linarith only [Nat.mul_le_mul_left (39 * q) hmiss, hrect]

/-- The `200 B q⁴` in the existing aggregate bound has coefficient slack
`200 - 144 = 56`. For the budget calculation only, allow a deficit of at
least `4 q²`: its missing-pair allowance is then at least `9 q³`, so the
slack pays for the `9 · 56 q⁷` coming from occurrences. This allowed deficit
still satisfies the original density threshold. -/
private theorem budget_of_few_occurrences {q e B c n : ℕ} (hq : 2 ^ 60 ≤ q)
    (he : (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3 ≤ e) (hc : q ^ 5 ≤ 2 * c)
    (hB : B ≤ 2 * q * (q ^ 3 - e) + q ^ 3) (hn : n ≤ 56 * q ^ 7) :
    144 * B * q ^ 4 + 39 * c * q ^ 2 + 9 * n ≤ c * chartBudget q := by
  let e' := min e (q ^ 3 - 4 * q ^ 2)
  have hscaled : 2 ^ 50 * (4 * q ^ 2) ≤ q ^ 3 := by
    linarith only [Nat.mul_le_mul_right (q ^ 2) (show 4 * 2 ^ 50 ≤ q by omega)]
  have hsmall : 4 * q ^ 2 ≤ q ^ 3 := by omega
  have he' : (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3 ≤ e' := by
    dsimp [e']
    rw [Nat.cast_min, le_min_iff, Nat.cast_sub hsmall]
    refine ⟨he, ?_⟩
    push_cast
    have hr : (2 : ℝ) ^ 50 * (4 * (q : ℝ) ^ 2) ≤ (q : ℝ) ^ 3 := by exact_mod_cast hscaled
    linarith only [hr]
  let B' := 2 * q * (q ^ 3 - e') + q ^ 3
  have hBB' : B ≤ B' := hB.trans (by dsimp [B']; gcongr; exact min_le_left _ _)
  have hfloor : 4 * q ^ 2 ≤ q ^ 3 - e' := by dsimp [e']; omega
  have h9 : 9 * q ^ 3 ≤ B' := by dsimp [B']; linarith only [Nat.mul_le_mul_left q hfloor]
  apply aggregate_budget (B := B') hq he' hc le_rfl
  linarith only [Nat.mul_le_mul_right (q ^ 4) hBB', Nat.mul_le_mul_right (q ^ 4) h9,
    hn, Nat.zero_le (c * q ^ 2)]

/-- High-density capped geometry on two sides of size `q²` has near-dyadic
order even if it contains up to `56 q⁷` exact labelled anti-Fano occurrences.
No relationship between the two underlying types is assumed. -/
theorem close_to_power_of_few_occurrences (G : Geometry P L q) [Fintype (AntiWitness.Occurrence G.I)]
    (hP : Fintype.card P = q ^ 2) (hL : Fintype.card L = q ^ 2) (hq : 2 ^ 60 ≤ q)
    (he : (1 - 1 / (2 : ℝ) ^ 50) * (q : ℝ) ^ 3 ≤ Trim.incidences G.I)
    (hn : Fintype.card (AntiWitness.Occurrence G.I) ≤ 56 * q ^ 7) :
    ∃ j : ℕ, q ≤ 2 ^ j + 3 * (q / 64) ∧ 2 ^ j * (q - 6 * (q / 64)) ≤ q ^ 2 := by
  classical
  have hcap := Trim.incidences_le_of_degree_le hP G.degree_le
  obtain ⟨hp, hl⟩ := Trim.missingPairs_bounds (I := G.I) (by exact fun _ _ _ _ ↦ G.linear') hP hL hcap
  obtain ⟨T, hT⟩ := total_error_le_add_occurrences G hP hp hl
  have he' := scaled_deficit_of_density he
  have hc := card_chart_large G hL (show 64 ≤ q by omega) (by omega)
  have hsum := hT.trans (budget_of_few_occurrences hq he hc le_rfl hn)
  have hne : (univ : Finset (Chart G)).Nonempty := by
    apply card_pos.mp
    rw [card_univ]
    have : 0 < q ^ 5 := pow_pos (by omega) _
    omega
  obtain ⟨C, -, hC⟩ := exists_le_of_sum_le (f := fun C ↦ 9 * relativeRowError (T C) + 3 * q * tableError (T C))
    (g := fun _ ↦ chartBudget q) hne (by simpa using hsum)
  obtain ⟨hm, hd⟩ := scale_bounds (show 0 < q by omega)
  simpa only [Fintype.card_fin] using latin_relative_two_order (T C) (by simpa using hm)
    (by simpa using hd) (by simpa only [Fintype.card_fin, relativeRowError, chartBudget, pow_two] using hC)

end Erdos713.FanoChart
