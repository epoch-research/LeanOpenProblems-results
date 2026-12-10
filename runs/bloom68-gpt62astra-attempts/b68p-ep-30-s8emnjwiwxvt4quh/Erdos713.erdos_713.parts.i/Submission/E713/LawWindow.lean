import Submission.E713.LawGrowth
import Submission.E713.LawTrim

/-! # A near-peak degree window under the power-law hypothesis

On `R = 3*2^k` the square order eventually splits exactly into any fixed
power of four many equal blocks. Cap a maximum graph, charge unused edges
to the block budget, then peel. The uniform window parameter is chosen
before the order, even when the extremal density tends to infinity.
-/

namespace E713
open SimpleGraph Finset Filter
open scoped Topology

namespace Law

open Classical in
private theorem extremizer (n : ℕ) : ∃ G : SimpleGraph (Fin n), H.Free G ∧
    G.edgeFinset.card = extremalNumber n H := by
  have hn : H ≠ ⊥ := by
    intro h
    have e := H_card_edges
    rw [edgeFinset_eq_empty.mpr h] at e
    simp at e
  obtain ⟨G, _, he⟩ := exists_isExtremal_free (V := Fin n) hn
  obtain ⟨hf, count⟩ := isExtremal_free_iff.mp he
  refine ⟨G,hf,?_⟩
  rw [Fintype.card_fin] at count
  convert! count

open Classical in
private theorem rate_square {R : ℕ} (G : SimpleGraph (Fin (R^2))) :
    rate G = 2*(G.edgeFinset.card : ℝ)/(R:ℝ)^3 := by
  rw [rate, Fintype.card_fin, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg R), pow_succ (R:ℝ) 2]

private theorem density_square (R : ℕ) :
    density (R^2) = 2*(extremalNumber (R^2) H : ℝ)/(R:ℝ)^3 := by
  rw [density, three_halves (Nat.cast_nonneg _), Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg R),
    pow_succ (R:ℝ) 2]

/-- Finite assembly at a square order. In the incomplete-cap case the loss
is a fraction of the *extremal* count, not of the imposed cap. -/
private theorem window_at_order {R B m K : ℕ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ord : R^2 = B*m) (hB : 2 ≤ B) (room : 3*B ≤ K) (hR : K ≤ R) (inv : 2 ≤ η*(K:ℝ))
    (low : Real.sqrt 5 - η ≤ density (R^2))
    (blocks : B * (extremalNumber (2*m) H : ℝ) ≤ η * extremalNumber (B*m) H) :
    ∃ G : SimpleGraph (Fin (R^2)), H.Free G ∧ Pack.Window G R K ∧
      Real.sqrt 5 - 5*η ≤ rate G ∧ rate G ≤ Real.sqrt 5 := by
  classical
  obtain ⟨G, free, extG⟩ := extremizer (R^2)
  let L := ⌊Real.sqrt 5 / 2 * (R:ℝ)^3⌋₊
  have hk : 0 < K := by omega
  have hr : 0 < R := by omega
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  have hr3 : 0 < (R:ℝ)^3 := by positivity
  have sq5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr (by norm_num)
  have floor_hi : (L:ℝ) ≤ Real.sqrt 5/2*(R:ℝ)^3 := Nat.floor_le (by positivity)
  have floor_lo : Real.sqrt 5/2*(R:ℝ)^3 < (L:ℝ) + 1 := Nat.lt_floor_add_one _
  have mass : 2*L ≤ m*(K*R) := calc
    2*L ≤ 3*R^3 := by
      exact_mod_cast (show 2*(L:ℝ) ≤ 3*(R:ℝ)^3 by
        linarith only [floor_hi,mul_le_mul_of_nonneg_right sq5 hr3.le])
    _ = m*(3*B*R) := by rw [pow_succ R 2, ord]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room)
  obtain ⟨J, hJG, maxJ, capJ, full⟩ := cap_edges G free (by simpa using ord) hB
    (Nat.mul_pos hk hr) mass
  rw [← ord, ← extG] at blocks
  rw [density_square, ← extG] at low
  have highG := (le_div_iff₀ hr3).mp low
  have hiJ : 2*(J.edgeFinset.card:ℝ) ≤ Real.sqrt 5*(R:ℝ)^3 := by
    have h : (J.edgeFinset.card:ℝ) ≤ L := by exact_mod_cast capJ
    linarith only [h, floor_hi]
  have loJ : (Real.sqrt 5 - 4*η) * (R:ℝ)^3 ≤ 2*(J.edgeFinset.card:ℝ) := by
    rcases full with h | h
    · rw [h]
      have hkr : (K:ℝ) ≤ (R:ℝ)^3 := by exact_mod_cast (hR.trans (Nat.le_pow (by decide : 0 < 3)))
      have unit := inv.trans (mul_le_mul_of_nonneg_left hkr hη.le)
      linarith only [unit, floor_lo]
    · have hj : (G.edgeFinset.card:ℝ) ≤ J.edgeFinset.card + B*(extremalNumber (2*m) H : ℝ) := by
        exact_mod_cast h
      calc
        _ ≤ (1-η) * ((Real.sqrt 5 - η) * (R:ℝ)^3) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hr3.le
          nlinarith only [mul_le_mul_of_nonneg_right sq5 hη.le, sq_nonneg η]
        _ ≤ (1-η) * (2*(G.edgeFinset.card:ℝ)) := mul_le_mul_of_nonneg_left highG (sub_nonneg.mpr hη1)
        _ ≤ _ := by linarith only [hj, blocks]
  obtain ⟨F, hFJ, minF, cost⟩ := peel J R K
  have hsup : Fintype.card J.support ≤ R^2 := by
    simpa using (Fintype.card_subtype_le (fun x => x ∈ J.support))
  have cost' : (K:ℝ)*J.edgeFinset.card ≤ (K:ℝ)*F.edgeFinset.card + (R:ℝ)^3 := by
    have u : R*Fintype.card J.support ≤ R^3 := by
      exact (Nat.mul_le_mul_left R hsup).trans_eq (by ring)
    exact_mod_cast cost.trans (Nat.add_le_add_left u _)
  have loss : 2*(J.edgeFinset.card:ℝ) ≤ 2*(F.edgeFinset.card:ℝ) + η*(R:ℝ)^3 := by
    apply le_of_mul_le_mul_left (a := (K:ℝ)) _ hk'
    linarith only [cost', mul_le_mul_of_nonneg_right inv hr3.le]
  have hcount : (F.edgeFinset.card : ℝ) ≤ J.edgeFinset.card := by
    exact_mod_cast card_le_card (edgeFinset_subset_edgeFinset.mpr hFJ)
  refine ⟨F, fun h => free (h.trans_le (hFJ.trans hJG)),
    ⟨by simp, fun x => (degree_le_of_le hFJ).trans (maxJ x), minF⟩, ?_, ?_⟩
  · rw [rate_square, le_div_iff₀ hr3]
    linarith only [loJ, loss]
  · rw [rate_square, div_le_iff₀ hr3]
    linarith only [hcount, hiJ]

end Law

/-- A positive power law would supply gadget-free graphs arbitrarily close
to the five-fold peak on every sufficiently large off-peak square order,
with a single active-degree window for each accuracy. -/
theorem law_window
    (Hex : ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n => c * (n:ℝ)^α)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
      let R := 3 * 2^k
      ∃ G : SimpleGraph (Fin (R^2)), H.Free G ∧ Pack.Window G R K ∧
        Real.sqrt 5 - ε ≤ rate G ∧ rate G ≤ Real.sqrt 5 := by
  obtain ⟨α,c,_,hc,law⟩ := Hex
  intro ε hε
  let η := min (1/2 : ℝ) (ε/8)
  have hp : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left ..).trans (by norm_num)
  have hηε : 5*η ≤ ε := by have := min_le_right (1/2:ℝ) (ε/8); dsimp only [η]; linarith
  obtain ⟨ha, low⟩ := Law.density_lower hc law
  obtain ⟨l, hB, blocks⟩ := Law.choose_blocks (lt_of_lt_of_le (by norm_num : (1:ℝ)<3/2) ha) hc law hp
  let B := 4^l
  let K := 3*B + ⌈2/η⌉₊
  have room : 3*B ≤ K := Nat.le_add_right ..
  have inv : 2 ≤ η*(K:ℝ) := by
    have hk : ⌈2/η⌉₊ ≤ K := Nat.le_add_left ..
    have h := (div_le_iff₀ hp).mp ((Nat.le_ceil (2/η)).trans (by exact_mod_cast hk : (⌈2/η⌉₊:ℝ) ≤ K))
    linarith
  refine ⟨K,?_⟩
  -- Shift the exponent by `l`, so the small block order is exactly `(3*2^i)^2`.
  rw [← map_add_atTop_eq_nat l, eventually_map]
  let r (i : ℕ) := 3 * 2^i
  have top : Tendsto r atTop atTop := tendsto_atTop_mono (fun i => by dsimp [r]; omega)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
  have shift := top.comp (tendsto_add_atTop_nat l)
  have sqTop : Tendsto (fun n : ℕ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [(sqTop.comp top).eventually blocks, (sqTop.comp shift).eventually (low η hp),
    shift.eventually_ge_atTop K] with i hb hd hk
  have ord : (r (i+l))^2 = B * (r i)^2 := by
    simp only [B,r,pow_add, mul_pow]
    rw [← pow_mul (2:ℕ) l 2, Nat.mul_comm l 2, pow_mul (2:ℕ) 2 l]
    ring
  obtain ⟨G,hf,win,hlo,hhi⟩ := Law.window_at_order hp hη1 ord hB room hk inv hd hb
  exact ⟨G,hf,win,(by linarith : Real.sqrt 5 - ε ≤ Real.sqrt 5 - 5*η).trans hlo,hhi⟩

end E713
