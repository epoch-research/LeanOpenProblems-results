import Submission.R970.FundamentalUnitsEuler
import Submission.R970.FundamentalLevel

/-!
# Transferring the polynomial level to mixed prime-unit denominators

Two facts suffice: an actual-prime suffix costs at most its denominator
suffix, and the mixed root inverse density costs at most twice the ordinary
one. Thus the mixed tree embeds as a sublist of the certified ordinary tree
at twice the budget multiplier. In particular, both signs retain the same
squarefreeness and multiplicity certificate.
-/
namespace Erdos970.FundamentalUnits
open EulerLoss EulerBridge Rosser Finset
noncomputable section

/-- At `2`, only the ordinary choice is admissible. No conditions off `P`. -/
def Admissible (P : Finset ℕ) (den : ℕ → ℕ) : Prop :=
  ∀ p ∈ P, 1 < den p ∧ (den p = p ∨ den p = p - 1)

private abbrev Bounds (den : ℕ → ℕ) (p : ℕ) :=
  1 < den p ∧ p - 1 ≤ den p ∧ den p ≤ p

private lemma bounds_of_admissible {P : Finset ℕ} {den : ℕ → ℕ} (h : Admissible P den)
    {p : ℕ} (hp : p ∈ P) : Bounds den p := by
  obtain ⟨h₁, h₂⟩ := h p hp
  exact ⟨h₁, by omega, by omega⟩

lemma gt_on_map {den : ℕ → ℕ} {L : List ℕ} (h : ∀ p ∈ L, 1 < den p) :
    ∀ n ∈ L.map den, 1 < n := by
  intro n hn
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  exact h p hp

private lemma recip_antitone {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : recip y ≤ recip x :=
  one_div_le_one_div_of_le (by exact_mod_cast hx : 0 < (x : ℝ)) (by exact_mod_cast hxy)

private lemma v_map_le (den : ℕ → ℕ) (L : List ℕ) (h : ∀ p ∈ L, Bounds den p) :
    v (L.map den) ≤ v L := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    have hh := h p (.head _)
    have ht := fun q (hq : q ∈ l) => h q (.tail p hq)
    have hgd := (v_bounds_of_gt (gt_on_map (fun q hq => (ht q hq).1))).1
    have hr := recip_antitone (Nat.zero_lt_of_lt hh.1) hh.2.2
    exact mul_le_mul (sub_le_sub_left hr 1) (ih ht) hgd.le
      (one_sub_recip_pos_of_gt (hh.1.trans_le hh.2.2)).le

/-- Finite telescoping comparison. If the head is `p`, every smaller label is
`≤ den p`, since `p-1 ≤ den p`. Using `den p` as the new endpoint makes the
next factor cancel. This includes the admissible choice at `2`. -/
private lemma v_le_endpoint_mul (den : ℕ → ℕ) (L : List ℕ) (hd : ∀ p ∈ L, Bounds den p)
    (hdec : L.Pairwise (· > ·)) (w : ℕ) (hw : 2 ≤ w) (hle : ∀ p ∈ L, p ≤ w) :
    v L ≤ (2 * (1 - recip w)) * v (L.map den) := by
  induction L generalizing w with
  | nil =>
    simp only [List.map_nil, v, mul_one]
    have h : recip w ≤ 1/2 := recip_antitone (by decide : 0 < 2) hw
    linarith
  | cons p l ih =>
    have hh := hd p (.head _)
    have ht := fun q (hq : q ∈ l) => hd q (.tail p hq)
    obtain ⟨hlarge,hs⟩ := List.pairwise_cons.mp hdec
    have hrec := ih ht hs (den p) hh.1 (fun q hq => by have := hlarge q hq; have := hh.2.1; omega)
    have hp : 1 < p := hh.1.trans_le hh.2.2
    have hr := recip_antitone (Nat.zero_lt_of_lt hp) (hle p (.head _))
    have hg := (v_bounds_of_gt (gt_on_map (fun q hq => (hd q hq).1))).1
    calc v (p :: l) ≤ (1-recip p) * ((2 * (1-recip (den p))) * v (l.map den)) :=
           mul_le_mul_of_nonneg_left hrec (one_sub_recip_pos_of_gt hp).le
      _ = (2*(1-recip p)) * v ((p :: l).map den) := by simp only [List.map_cons, v, recip]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hg.le

/-- For every sieve set, the mixed density lies between one half and one times
its ordinary density. The finite lower estimate is even endpoint-sensitive. -/
theorem density_compare {w : ℕ} (hw : 2 ≤ w) {P : Finset ℕ} (hle : ∀ p ∈ P, p ≤ w)
    {den : ℕ → ℕ} (hd : Admissible P den) :
    euler den P ≤ euler id P ∧ euler id P ≤ (2 * (1 - recip w)) * euler den P := by
  let L := P.sort (· ≥ ·)
  have hh (p : ℕ) (hp : p ∈ L) := bounds_of_admissible hd ((mem_sort ..).mp hp)
  have hdec : L.Pairwise (· > ·) := (sortedGT_sort P).pairwise
  have h₁ := v_map_le den L hh
  have h₂ := v_le_endpoint_mul den L hh hdec w hw (fun p hp => hle p ((mem_sort ..).mp hp))
  simpa only [← v_map_sort, List.map_id_fun, id_eq] using And.intro h₁ h₂

theorem euler_pos {P : Finset ℕ} {den : ℕ → ℕ} (hd : ∀ p ∈ P, 1 < den p) :
    0 < euler den P := prod_pos (fun p hp => one_sub_recip_pos_of_gt (hd p hp))

/-- The `1/2` comparison, without an endpoint or a primality hypothesis. -/
theorem density_compare_half (P : Finset ℕ) {den : ℕ → ℕ} (hd : Admissible P den) :
    euler id P / 2 ≤ euler den P ∧ euler den P ≤ euler id P := by
  let w := max 2 (P.sup id)
  have hle (p : ℕ) (hp : p ∈ P) : p ≤ w := (le_sup (f := id) hp).trans (le_max_right ..)
  have h := density_compare (le_max_left 2 (P.sup id)) hle hd
  have hr : 0 ≤ recip w := by unfold recip; positivity
  have hg := (euler_pos (fun p hp => (hd p hp).1)).le
  have h' : euler id P ≤ 2 * euler den P := h.2.trans
    (mul_le_mul_of_nonneg_right (show 2 * (1 - recip w) ≤ 2 by linarith) hg)
  exact ⟨by linarith, h.1⟩

/-- Mixed Euler mass above a given prime-label threshold. -/
def scale (den : ℕ → ℕ) (P : Finset ℕ) (p : ℕ) : ℝ := euler den (P.filter (p ≤ ·))

/-- The same one-sided prime band charges the actual `log p` to mixed Euler
mass, at a cost of at most twice the ordinary band factor. -/
theorem log_le_scaled_log {K : ℝ} (hK : 0 ≤ K) (hband : Support.PrimeBand K)
    {w p : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≤ w) {den : ℕ → ℕ}
    (hd : Admissible P den) (hp : 2 ≤ p) (hpw : p ≤ w) :
    Real.log p ≤ (2 * FundamentalLevel.bandFactor K) * scale den P p * Real.log w := by
  let A := P.filter (p ≤ ·)
  have hA : Admissible A den := fun q hq => hd q (mem_filter.mp hq).1
  have h := (density_compare_half A hA).1
  have h' : Support.scale P p ≤ 2 * scale den P p := by
    change euler id A ≤ 2 * euler den A; linarith
  have hwl : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ w))
  calc Real.log p ≤ FundamentalLevel.bandFactor K * Support.scale P p * Real.log w :=
       FundamentalLevel.log_le_scaled_log hK hband hP hp hpw
    _ ≤ FundamentalLevel.bandFactor K * (2 * scale den P p) * Real.log w :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le) hwl
    _ = _ := by ring

private lemma mem_of_mem_after (L : List ℕ) {p q : ℕ} (hq : q ∈ after L p) : q ∈ L := by
  induction L with
  | nil => simp [after] at hq
  | cons r rs ih =>
    rw [after] at hq; split at hq
    · exact .tail _ hq
    · exact .tail _ (ih hq)

/-- The loss test in `optCut` always succeeds once the Euler cost test succeeds. -/
theorem optCut_true_iff {S : ℝ} {sm : CostMap} {d p : ℕ} (h : ∀ n ∈ sm p, 1 < n) :
    optCut S sm d p = true ↔ 3 * cost sm p ≤ available S sm d := by
  change decide (_ ∧ _) = true ↔ _
  rw [decide_eq_true_eq]
  unfold cost
  refine ⟨And.left, fun hS => ⟨hS, ?_⟩⟩
  have hv := (v_bounds_of_gt h).1
  have ha : 0 < a (sm p) := one_div_pos.mpr hv
  have h₂ : 2 * a (sm p) ≤ available S sm d - a (sm p) := by linarith
  calc W (sm p) false (available S sm d - a (sm p)) ≤ 2 / (available S sm d - a (sm p)) :=
         W_le_two_div h h₂
    _ ≤ 2 / (2*a (sm p)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h₂
    _ = v (sm p) := by unfold a; field_simp

/-- Monotonicity of the *list* of leaves: deleting upper take branches also
preserves the absence of duplicate prime products. -/
theorem moduli_sublist {T U : Cutoff} (h : ∀ d p, T d p = true → U d p = true)
    (L : List ℕ) (d : ℕ) (b : Bool) : (moduli T L d b).Sublist (moduli U L d b) := by
  induction L generalizing d b with
  | nil => rfl
  | cons p l ih =>
    cases b with
    | false => exact (ih d false).append (ih (d*p) true)
    | true =>
      cases hc : T d p with
      | false =>
        simp only [moduli, hc, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        exact List.sublist_append_of_sublist_left (ih d true)
      | true => simpa [moduli, hc, h d p hc] using (ih d true).append (ih (d*p) false)

/-- The level and no-repeat certificate for a mixed tree. -/
abbrev AtLevel (B : ℝ) (J : ℕ) : Prop :=
  ∀ (w : ℕ), 2 ≤ w → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≤ w) →
    ∀ den : ℕ → ℕ, Admissible P den → ∀ b : Bool,
      let L := P.sort (· ≥ ·)
      let ds := moduli (optCut (B * a (L.map den)) (denAfter den L)) L 1 b
      ds.Nodup ∧ ∀ d ∈ ds, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ w ^ J

/-- No new band constant is needed: run the ordinary level theorem at `2*B`. -/
theorem atLevel_of_ordinary {B : ℝ} {J : ℕ} (hB : 0 ≤ B)
    (hJ : FundamentalLevel.AtLevel (2*B) J) : AtLevel B J := by
  intro w hw P hP den hd b
  let L := P.sort (· ≥ ·)
  have hh (p : ℕ) (hp : p ∈ L) := bounds_of_admissible hd ((mem_sort ..).mp hp)
  have hpr (p : ℕ) (hp : p ∈ L) := (hP p ((mem_sort ..).mp hp)).1
  have hv := (v_bounds L hpr).1
  have hg := (v_bounds_of_gt (gt_on_map (fun p hp => (hh p hp).1))).1
  have h₂ := v_le_endpoint_mul den L hh (sortedGT_sort P).pairwise w hw
    (fun p hp => (hP p ((mem_sort ..).mp hp)).2)
  have hw₀ : 0 ≤ recip w := by unfold recip; positivity
  have hv₂ : v L ≤ 2 * v (L.map den) := h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hg.le)
  have ha : a (L.map den) ≤ 2 * a L := calc
    1 / v (L.map den) ≤ 2 / v L := (div_le_div_iff₀ hg hv).mpr (by linarith)
    _ = _ := by unfold a; ring
  have hS : B * a (L.map den) ≤ (2*B) * a L :=
    (mul_le_mul_of_nonneg_left ha hB).trans_eq (by ring)
  have hc (p : ℕ) : cost (after L) p ≤ cost (denAfter den L) p := by
    have ht (q) (hq : q ∈ after L p) := hh q (mem_of_mem_after L hq)
    exact one_div_le_one_div_of_le (v_bounds_of_gt (gt_on_map (fun q hq => (ht q hq).1))).1
      (v_map_le den (after L p) ht)
  have hcut (d p : ℕ) (hT : optCut (B * a (L.map den)) (denAfter den L) d p = true) :
      optCut ((2*B) * a L) (after L) d p = true := by
    apply (optCut_true_iff (fun q hq => (hpr q (mem_of_mem_after L hq)).one_lt)).mpr
    have h₃ : 3 * cost (denAfter den L) p ≤ available (B * a (L.map den)) (denAfter den L) d :=
      (of_decide_eq_true hT).1
    have hsp : spent (after L) d ≤ spent (denAfter den L) d := sum_le_sum (fun q _ => hc q)
    unfold available at *; linarith [hc p]
  have hs := moduli_sublist hcut L 1 b
  have hcert := hJ w hw P hP b
  exact ⟨hs.nodup hcert.1, fun d hmem => hcert.2 d (hs.subset hmem)⟩

theorem exists_level (B : ℝ) (hB : 1 ≤ B) : ∃ J : ℕ, AtLevel B J := by
  obtain ⟨J, hJ⟩ := FundamentalLevel.exists_level (2*B) (by linarith)
  exact ⟨J, atLevel_of_ordinary (by linarith) hJ⟩

end
end Erdos970.FundamentalUnits
