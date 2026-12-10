import Submission.StabDefs713

/-! # Small and large neighborhood balls at typical vertices

Count cap incidences over all flags at a center. Outside the small ball each
incidence costs many missing neighbors; inside the large ball each vertex is
listed and contributes almost the entire degree of the center in incidences.
-/

namespace Erdos713.Stab
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private noncomputable def bMiss (G : SimpleGraph V) (v w : V) : ℝ :=
  (N G v \ N G w).card

private noncomputable def bMass (G : SimpleGraph V) (L : V → Finset V) (v : V) : ℝ :=
  ∑ x ∈ N G v, a G L v x

private noncomputable def bDev (G : SimpleGraph V) (L : V → Finset V) (R : ℝ) (v : V) : ℝ :=
  ∑ x ∈ N G v, |a G L v x / R - 1|

private noncomputable def bLoss (G : SimpleGraph V) (L : V → Finset V) (v : V) : ℝ :=
  ∑ x ∈ N G v, ∑ y ∈ N G v, (((N G x ∩ L v) \ N G y).card : ℝ)

private lemma bPart (G : SimpleGraph V) (v w : V) :
    bMiss G v w + codeg G v w = d G v := by
  unfold bMiss codeg d
  exact_mod_cast card_sdiff_add_card_inter (N G v) (N G w)

private lemma bDist (G : SimpleGraph V) (v w : V) :
    dist G v w = 2 * bMiss G v w + d G w - d G v := by
  have h := bPart G w v
  have hc : codeg G w v = codeg G v w := by unfold codeg; rw [inter_comm]
  rw [hc] at h
  change bMiss G v w + bMiss G w v = _
  linarith only [h, bPart G v w]

private lemma bCodeg (G : SimpleGraph V) (v w : V) :
    d G v - dist G v w ≤ codeg G v w := by
  change d G v - (bMiss G v w + bMiss G w v) ≤ _
  have hn : 0 ≤ bMiss G w v := Nat.cast_nonneg _
  linarith only [bPart G v w, hn]

private lemma bMassDev (G : SimpleGraph V) (L : V → Finset V) {R : ℝ} (hR : 0 < R) (v : V) :
    |bMass G L v - d G v * R| ≤ bDev G L R v * R := by
  have h : (∑ x ∈ N G v, (a G L v x / R - 1)) * R = bMass G L v - d G v * R := by
    simp [bMass, d, sum_mul, sub_mul, hR.ne', sum_sub_distrib]
  rw [← h, abs_mul, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hR.le

/-- A point of `S` outside `T` pays at least `k`. -/
private lemma bCut {α : Type*} (S T : Finset α) (f : α → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hn : ∀ w ∈ S, 0 ≤ f w) (hf : ∀ w ∈ S, w ∉ T → k ≤ f w) :
    k * S.card ≤ k * T.card + ∑ w ∈ S, f w := by
  classical
  have h : (S.card : ℝ) ≤ ((S \ T).card : ℝ) + T.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := T))
  have hp : k * (S \ T).card ≤ ∑ w ∈ S, f w := calc
    _ = ∑ _w ∈ S \ T, k := by simp [mul_comm]
    _ ≤ ∑ w ∈ S \ T, f w := sum_le_sum fun w hw => hf w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun w hw _ => hn w hw)
  linarith only [mul_le_mul_of_nonneg_left h hk, hp]

private lemma bSwap (G : SimpleGraph V) (S C : Finset V) :
    (∑ y ∈ S, ((C ∩ N G y).card : ℝ)) = ∑ w ∈ C, ((S ∩ N G w).card : ℝ) := by
  classical
  simp only [← filter_mem_eq_inter, natCast_card_filter, N, SimpleGraph.mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [G.adj_comm y w]

private lemma bSwapMiss (G : SimpleGraph V) (S C : Finset V) :
    (∑ y ∈ S, ((C \ N G y).card : ℝ)) = ∑ w ∈ C, ((S \ N G w).card : ℝ) := by
  classical
  simp only [sdiff_eq_filter, natCast_card_filter, N, SimpleGraph.mem_neighborFinset]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [G.adj_comm y w]

/-- Upper count: a set from the center's list spends at least its size times its
minimum codegree out of the center's cap mass. -/
private lemma bUpperInc (G : SimpleGraph V) (L : V → Finset V) (v : V) (B : Finset V)
    (hB : B ⊆ L v) {q : ℝ} (hc : ∀ w ∈ B, q ≤ codeg G v w) :
    (B.card : ℝ) * q ≤ bMass G L v := calc
  _ = ∑ _w ∈ B, q := by simp
  _ ≤ ∑ w ∈ B, codeg G v w := sum_le_sum hc
  _ = ∑ x ∈ N G v, ((B ∩ N G x).card : ℝ) := bSwap G B (N G v)
  _ ≤ _ := sum_le_sum fun x _ => Nat.cast_le.mpr <| card_le_card fun w hw =>
    mem_inter.mpr ⟨(mem_inter.mp hw).2, hB (mem_inter.mp hw).1⟩

/-- Lower count: each cap incidence outside `B` costs at least `k` in the row loss. -/
private lemma bLowerInc (G : SimpleGraph V) (L : V → Finset V) (v : V) (B : Finset V)
    {k : ℝ} (hk : 0 ≤ k) (hf : ∀ w, w ∉ B → k ≤ bMiss G v w) :
    k * bMass G L v ≤ d G v * (k * B.card) + bLoss G L v := calc
  _ = ∑ x ∈ N G v, k * a G L v x := mul_sum ..
  _ ≤ ∑ x ∈ N G v, (k * B.card + ∑ y ∈ N G v, (((N G x ∩ L v) \ N G y).card : ℝ)) := by
    apply sum_le_sum; intro x _
    rw [bSwapMiss]
    exact bCut (N G x ∩ L v) B (bMiss G v) hk (fun w _ => Nat.cast_nonneg _) (fun w _ => hf w)
  _ = _ := by simp only [bLoss, d, sum_add_distrib, sum_const, nsmul_eq_mul]

/-- Pointwise conclusion under rowwise cap and loss budgets, with a uniform radius. -/
private lemma bLocal (G : SimpleGraph V) (L : V → Finset V) (v : V) {R D t : ℝ}
    (hR : 0 < R) (hD : 0 < D) (ht : 0 < t) (hts : 64*t ≤ 1)
    (hh : ∀ w, D/2 ≤ codeg G v w → w ∈ L v)
    (hd : ∀ w, d G w ≤ (1+t)*D) (hv : (1-t)*D ≤ d G v)
    (hc : bDev G L R v ≤ t*D) (hl : bLoss G L v ≤ t^2*R*D^2) :
    (1-4*t)*R ≤ ((ball G v (4*t*D)).card : ℝ) ∧
    ((ball G v (2*(4*t*D))).card : ℝ) ≤ (1+18*t)*R := by
  let A := ball G v (4*t*D)
  let B := ball G v (2*(4*t*D))
  have htD := mul_le_mul_of_nonneg_right hts hD.le
  have hdv : D/2 ≤ d G v := by linarith only [hv, htD, hD]
  have hdv' : 0 < d G v := by linarith only [hdv, hD]
  have hcap := (bMassDev G L hR v).trans (mul_le_mul_of_nonneg_right hc hR.le)
  have hm := abs_le.mp hcap
  constructor
  · change (1-4*t)*R ≤ (A.card : ℝ)
    have hf (w : V) (hw : w ∉ A) : t*D ≤ bMiss G v w := by
      have hn : ¬ dist G v w ≤ 4*t*D := fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
      linarith only [not_le.mp hn, bDist G v w, hd w, hv]
    have hcut := bLowerInc G L v A (mul_pos ht hD).le hf
    have hlo : bMass G L v ≤ d G v * A.card + t*D*R := by
      apply (mul_le_mul_iff_right₀ (mul_pos ht hD)).mp
      calc
        _ ≤ d G v * (t*D*A.card) + bLoss G L v := hcut
        _ ≤ d G v * (t*D*A.card) + t^2*R*D^2 := add_le_add_right hl _
        _ = _ := by ring
    have hp : 2*(t*D)*R ≤ d G v * (4*t*R) := calc
      _ = (D/2)*(4*t*R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdv (by positivity)
    apply (mul_le_mul_iff_right₀ hdv').mp
    linarith only [hm.1, hlo, hp]
  · change (B.card : ℝ) ≤ (1+18*t)*R
    have hq : D/2 ≤ d G v - 2*(4*t*D) := by linarith only [htD, hv, hD]
    have hq' : 0 < d G v - 2*(4*t*D) := by linarith only [hq, hD]
    have hcw (w : V) (hw : w ∈ B) : d G v - 2*(4*t*D) ≤ codeg G v w := by
      have hdw : dist G v w ≤ 2*(4*t*D) := (mem_filter.mp hw).2
      linarith only [hdw, bCodeg G v w]
    have hhi := bUpperInc G L v B (fun w hw => hh w (hq.trans (hcw w hw))) hcw
    have hp : 9*t*D*R ≤ (18*t*R)*(d G v - 2*(4*t*D)) := calc
      _ = (18*t*R)*(D/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)
    apply (mul_le_mul_iff_left₀ hq').mp
    linarith only [hhi, hm.2, hp]

/-- For nearly all centers a single small radius captures essentially `R` vertices,
and doubling that radius still captures at most essentially `R`. -/
theorem balls {ε : ℝ} (he : 0 < ε) : ∃ ζ : ℝ, 0 < ζ ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (L : V → Finset V) {R D : ℝ},
    0 < nr V → 1 ≤ R → 0 < D → (∀ v w, D/2 ≤ codeg G v w → w ∈ L v) →
    (∀ v, d G v ≤ (1+ζ)*D) → (∑ v, |d G v-D|) ≤ ζ*nr V*D →
    capDev G L R ≤ ζ*nr V*D → loss G L ≤ ζ*nr V*R*D^2 →
    ∃ (T : Finset V) (s : ℝ), 0 ≤ s ∧ s ≤ ε*D ∧ (1-ε)*nr V ≤ (T.card : ℝ) ∧
    ∀ v ∈ T, (1-ε)*D ≤ d G v ∧ (1-ε)*R ≤ ((ball G v s).card : ℝ) ∧
      ((ball G v (2*s)).card : ℝ) ≤ (1+ε)*R := by
  classical
  let t := min ε 1 / 64
  have ht : 0 < t := div_pos (lt_min he zero_lt_one) (by norm_num)
  have hts : 64*t ≤ 1 := by dsimp [t]; linarith only [min_le_right ε (1 : ℝ)]
  have hte : 64*t ≤ ε := by dsimp [t]; linarith only [min_le_left ε (1 : ℝ)]
  have ht1 : t ≤ 1 := by linarith only [hts]
  have ht2 : t^2 ≤ t := by linarith only [mul_le_mul_of_nonneg_left ht1 ht.le]
  have ht3 : t^3 ≤ t := by linarith only [mul_le_mul_of_nonneg_left ht2 ht.le, ht2]
  refine ⟨t^3, by positivity, ?_⟩
  intro V _ G L R D hn hR1 hD hh hd hdg hc hl
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRD := mul_pos hR hD
  let F : V → ℝ := fun v => (|d G v-D| + bDev G L R v)*(R*D) + bLoss G L v
  let T := univ.filter fun v => F v ≤ t^2*R*D^2
  have hc0 (v : V) : 0 ≤ bDev G L R v := sum_nonneg fun _ _ => abs_nonneg _
  have hl0 (v : V) : 0 ≤ bLoss G L v :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hF0 (v : V) : 0 ≤ F v :=
    add_nonneg (mul_nonneg (add_nonneg (abs_nonneg _) (hc0 v)) hRD.le) (hl0 v)
  have hsum : ∑ v, F v ≤ 3*t^3*nr V*R*D^2 := calc
    _ = ((∑ v, |d G v-D|) + capDev G L R)*(R*D) + loss G L := by
      simp only [F, bDev, bLoss, capDev, loss, sum_add_distrib, ← sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (add_le_add hdg hc) hRD.le) hl
    _ = _ := by ring
  have hk : 0 < t^2*R*D^2 := by positivity
  have hcut := bCut (univ : Finset V) T F hk.le (fun v _ => hF0 v)
    (fun v _ hw => le_of_lt (lt_of_not_ge fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hcov : (1-3*t)*nr V ≤ (T.card : ℝ) := by
    have H : t^2*R*D^2 * nr V ≤ t^2*R*D^2 * T.card + 3*t^3*nr V*R*D^2 :=
      hcut.trans (add_le_add_right hsum _)
    apply (mul_le_mul_iff_right₀ hk).mp
    linarith only [H]
  have hmax (w : V) : d G w ≤ (1+t)*D :=
    (hd w).trans (mul_le_mul_of_nonneg_right (by linarith only [ht3]) hD.le)
  refine ⟨T, 4*t*D, by positivity, ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hte, ht]) hD.le
  · exact (mul_le_mul_of_nonneg_right (show 1-ε ≤ 1-3*t by linarith only [hte, ht]) hn.le).trans hcov
  · intro v hv
    have hgood : (|d G v-D| + bDev G L R v)*(R*D) + bLoss G L v ≤ t^2*R*D^2 :=
      (mem_filter.mp hv).2
    have hparts : |d G v-D| + bDev G L R v ≤ t^2*D := by
      apply (mul_le_mul_iff_left₀ hRD).mp
      linarith only [hgood, hl0 v]
    have hsmall := hparts.trans (mul_le_mul_of_nonneg_right ht2 hD.le)
    have hdv : (1-t)*D ≤ d G v := by linarith only [neg_le_abs (d G v-D), hsmall, hc0 v]
    have hcv : bDev G L R v ≤ t*D := by linarith only [hsmall, abs_nonneg (d G v-D)]
    have hlv : bLoss G L v ≤ t^2*R*D^2 :=
      (le_add_of_nonneg_left (mul_nonneg (add_nonneg (abs_nonneg _) (hc0 v)) hRD.le)).trans hgood
    obtain ⟨hA, hB⟩ := bLocal G L v hR hD ht hts (hh v) hmax hdv hcv hlv
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [hte, ht]) hD.le).trans hdv,
      (mul_le_mul_of_nonneg_right (by linarith only [hte, ht]) hR.le).trans hA,
      hB.trans (mul_le_mul_of_nonneg_right (by linarith only [hte, ht]) hR.le)⟩

end Erdos713.Stab
