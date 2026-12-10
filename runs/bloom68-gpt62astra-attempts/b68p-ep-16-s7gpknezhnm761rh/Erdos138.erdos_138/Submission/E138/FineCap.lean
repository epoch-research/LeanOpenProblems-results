import Submission.E138.FineCapBasic
import Submission.E138.FineCapGap
import Submission.E138.CoarseCount

/-! # An absolute cap on the multiplicity of a fine key

`fineKey` reads only the site. In `cap` the separated modular points on one
checksum level are affine in the *original* slot variable. Their common patch
keeps the chord in the range of the frozen curvature estimate; no restriction
on the speed of the block, and no cutting at seams, is needed.
-/

namespace E138.FineCap
noncomputable section
open ModPath

variable {m k : ℕ} {q : Fin m → ℕ} {A γ s : ℝ}

/-- The line on a checksum level of a modular AP, in normalized coordinates. -/
theorem checksum_line (hq : ∀ j, 0 < q j) (hinc : Monotone q) (K x d T : ℤ) :
    ∃ o v : Vect m, ∀ i : Fin k,
      Checksum.value (Checksum.base k) (site q K (x+(i.val:ℤ)*d)) = T →
      point q K (x+(i.val:ℤ)*d) = o + (i.val:ℝ) • v := by
  let z (i : Fin k) := site q K (x+(i.val:ℤ)*d)
  have hz (i) : Checksum.InBox q (z i) := fun j => digit_mem (hq j) ..
  have ha : Checksum.ModAffine q z := by
    refine ⟨fun _ => K*x, fun _ => K*d, fun i j => ?_⟩
    change (K*(x+(i.val:ℤ)*d)) % (q j:ℤ) ≡ K*x + (i.val:ℤ)*(K*d) [ZMOD (q j:ℤ)]
    rw [show K*(x+(i.val:ℤ)*d) = K*x + (i.val:ℤ)*(K*d) by ring]
    exact Int.mod_modEq ..
  obtain ⟨o,v,h⟩ := Checksum.exists_normalized_affine_on_level hinc hz ha T
  exact ⟨o, v, fun i hi => funext (h i hi)⟩

private theorem no_three (P : FinePair m) (p : Setup q k A γ s) {x d : ℕ} (hd : 0 < d)
    (hfit : ∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) {a b e : Fin k}
    (hab : a < b) (hbe : b < e) {key : FineKey m}
    (ha : fineKey P k q (x+(a.val:ℤ)*d) = key) (hb : fineKey P k q (x+(b.val:ℤ)*d) = key)
    (he : fineKey P k q (x+(e.val:ℤ)*d) = key) : False := by
  let K : ℤ := rectifier k
  let y (i : Fin k) : ℤ := x+(i.val:ℤ)*d
  let w (i : Fin k) := fineKey P k q (y i)
  let Y (i : Fin k) := point q K (y i)
  let Q : ℝ := maxPeriod q
  let Δ := c P / Q^2
  -- The denominator is positive even without a dimension hypothesis: separation
  -- of a pair supplies an actual coordinate with a positive period.
  have sep {i j : Fin k} (hij : i ≠ j) : 0 < Q ∧ 1/Q ≤ ‖Y i - Y j‖ := by
    obtain ⟨l, hl⟩ := p.separated_fitting hd hfit hij
    exact ⟨by dsimp only [Q]; exact_mod_cast ((p.prime l).pos.trans_le (le_maxPeriod q l)),
      hl.trans (norm_le_pi_norm (Y i - Y j) l)⟩
  obtain ⟨hQ, hba⟩ := sep hab.ne'
  have hΔ : 0 < Δ := div_pos (c_pos P) (sq_pos_of_pos hQ)
  obtain ⟨o, v, hline⟩ := checksum_line (k := k) (fun j => (p.prime j).pos) p.increasing.monotone
    K x d key.2.1
  have line {i : Fin k} (hi : w i = key) : Y i = o + (i.val:ℝ) • v :=
    hline i (congrArg (fun z : FineKey m => z.2.1) hi)
  have shift {i j : Fin k} (hi : w i = key) (hj : w j = key) :
      Y j = Y i + ((j.val:ℝ) - i.val) • v := by
    rw [line hj, line hi, sub_smul]; abel
  have dist_eq {i j : Fin k} (hij : i ≤ j) (hi : w i = key) (hj : w j = key) :
      ‖Y j - Y i‖ = ((j.val:ℝ) - i.val) * ‖v‖ := by
    rw [shift hi hj, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (show (i.val:ℝ) ≤ j.val by exact_mod_cast hij))]
  let B : ℝ := (b.val:ℝ) - a.val
  let R : ℝ := (e.val:ℝ) - a.val
  have hB : 0 < B := sub_pos.mpr (by exact_mod_cast hab)
  have hBR : B < R := sub_lt_sub_right (show (b.val:ℝ) < e.val by exact_mod_cast hbe) _
  have hpatch : coarseCell q (L P) (K*y e) = coarseCell q (L P) (K*y a) :=
    congrArg (fun z : FineKey m => z.1) (he.trans ha.symm)
  have hr : R*‖v‖ ≤ P.radius := (dist_eq (hab.trans hbe).le ha he).symm.le.trans
    (norm_sub_le_of_patch_eq P hpatch)
  have bins {i j : Fin k} (hi : w i = key) (hj : w j = key) :
      ⌊P.F (Y i)/Δ⌋ = ⌊P.F (Y j)/Δ⌋ ∧ ⌊P.G (Y i)/Δ⌋ = ⌊P.G (Y j)/Δ⌋ :=
    ⟨congrArg (fun z : FineKey m => z.2.2.1) (hi.trans hj.symm),
     congrArg (fun z : FineKey m => z.2.2.2) (hi.trans hj.symm)⟩
  have h₀ := bins ha hb
  have h₁ := bins he hb
  rw [shift ha hb] at h₀ h₁
  rw [shift ha he] at h₁
  have hupper := chord_bound P (Y a) v hB hBR hr hΔ h₀.1 h₀.2 h₁.1 h₁.2
  have hleft : 1/Q ≤ B*‖v‖ := hba.trans_eq (dist_eq hab.le ha hb)
  have hright : 1/Q ≤ (R-B)*‖v‖ := by
    rw [show R-B = (e.val:ℝ) - b.val by dsimp only [R, B]; ring]
    exact (sep hbe.ne').2.trans_eq (dist_eq hbe.le hb he)
  have hprod := mul_le_mul hleft hright (one_div_nonneg.mpr hQ.le) (mul_nonneg hB.le (norm_nonneg v))
  have hlower : P.bend/2/Q^2 ≤ P.bend/2*(B*‖v‖)*((R-B)*‖v‖) := calc
    _ = P.bend/2*(1/Q*(1/Q)) := by ring
    _ ≤ P.bend/2*((B*‖v‖)*((R-B)*‖v‖)) := mul_le_mul_of_nonneg_left hprod (half_pos P.bend_pos).le
    _ = _ := (mul_assoc ..).symm
  apply (hlower.trans hupper).not_gt
  calc (1+P.bound)*Δ = ((1+P.bound)*c P)/Q^2 := (mul_div_assoc ..).symm
       _ < _ := div_lt_div_of_pos_right (c_small P) (sq_pos_of_pos hQ)

/-- On **every** fitting positive-step block of a setup, each site key occurs
at most twice, uniformly in the dimension, pair, periods and block length. -/
theorem cap (P : FinePair m) (p : Setup q k A γ s) {x d : ℕ} (hd : 0 < d)
    (hfit : ∀ i : Fin k, x+i.val*d < ⌈Real.exp (A*k)⌉₊) (key : FineKey m) :
    (Finset.univ.filter (fun i : Fin k => fineKey P k q (x+(i.val:ℤ)*d) = key)).card ≤ 2 := by
  classical
  let S := Finset.univ.filter (fun i : Fin k => fineKey P k q (x+(i.val:ℤ)*d) = key)
  change S.card ≤ 2
  by_contra! hS
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (s := S) (show 3 ≤ S.card by omega)
  let e : Fin 3 ↪o Fin k := T.orderEmbOfFin hT
  have hit (i : Fin 3) : fineKey P k q (x+((e i).val:ℤ)*d) = key :=
    (Finset.mem_filter.mp (hTS (T.orderEmbOfFin_mem hT i))).2
  exact no_three P p hd hfit (e.strictMono (show (0:Fin 3) < 1 by decide))
    (e.strictMono (show (1:Fin 3) < 2 by decide)) (hit 0) (hit 1) (hit 2)

/-- The patch projection of the canonical key has a global coarse schedule.
The start and step fed to the coarse chart are *both* rectified by `K`. -/
theorem patch_mem_coarseWords (P : FinePair m) (hk : 2 ≤ k) (q : Fin m → ℕ) (x d : ℤ) :
    (fun i : Fin k => (fineKey P k q (x+(i.val:ℤ)*d)).1) ∈ coarseWords m k (L P) := by
  let K : ℤ := rectifier k
  have hw : (fun i : Fin k => (fineKey P k q (x+(i.val:ℤ)*d)).1) =
      coarseWord q k (L P) (K*x) (K*d) := by
    funext i
    change coarseCell q (L P) (K*(x+(i.val:ℤ)*d)) = coarseCell q (L P) (K*x+(i.val:ℤ)*(K*d))
    rw [mul_add, mul_left_comm K (i.val:ℤ) d]
  rw [hw, coarseWord_eq_cellWord q (L_pos P)]
  exact cellWord_mem_coarseWords hk (two_le_L P) _ _

/-- Polynomial size of the covering family for all patch schedules: neither
the constant nor the power of `k` depends on the periods. -/
theorem card_patchWords (P : FinePair m) (k : ℕ) :
    (coarseWords m k (L P)).card ≤ (8*(L P)^2)^m * k^(3*m) := calc
  _ ≤ (8*k^3*(L P)^2)^m := card_coarseWords ..
  _ = _ := by rw [show 8*k^3*(L P)^2 = (8*(L P)^2)*k^3 by ring, mul_pow, pow_mul]

end
end E138.FineCap
