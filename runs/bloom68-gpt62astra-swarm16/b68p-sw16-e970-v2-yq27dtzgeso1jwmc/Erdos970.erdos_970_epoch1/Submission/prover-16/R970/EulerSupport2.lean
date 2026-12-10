import Submission.R970.EulerDepth2
namespace Erdos970.EulerBridge
open EulerLoss Rosser
noncomputable section

/-- A descent invariant gives a uniform conclusion over all feasible moduli. -/
theorem moduli_forall (T : Cutoff) (ok : List ℕ → ℕ → Bool → Prop) (out : ℕ → Prop)
    (base : ∀ d b, ok [] d b → out d)
    (skipStep : ∀ p ps d b, ok (p::ps) d b → ok ps d b)
    (takeStep : ∀ p ps d b, ok (p::ps) d b → (b=true → T d p=true) → ok ps (d*p) (!b))
    (ps : List ℕ) (d : ℕ) (b : Bool) (h : ok ps d b) : ∀ x ∈ moduli T ps d b, out x := by
  induction ps generalizing d b with
  | nil => simpa [moduli] using base d b h
  | cons p ps ih =>
    have hskip := ih d b (skipStep p ps d b h)
    cases b with
    | false =>
      have htake := ih (d*p) true (takeStep p ps d false h (by simp))
      intro x hx; simp [moduli] at hx; exact hx.elim (hskip x) (htake x)
    | true =>
      cases hT : T d p with
      | true =>
        have htake := ih (d*p) false (takeStep p ps d true h (fun _ => hT))
        intro x hx; simp [moduli,hT] at hx; exact hx.elim (hskip x) (htake x)
      | false => simpa [moduli,hT] using hskip

private def OrderedState (all ps : List ℕ) (d : ℕ) : Prop :=
  ps.Nodup ∧ d ≠ 0 ∧ (∀ q ∈ ps, q.Prime ∧ ¬q ∣ d ∧ q ∈ all) ∧ Squarefree d ∧
  (∀ q ∈ d.primeFactors, q ∈ all)
private theorem ord_skip {L : List ℕ} {p ps d} (h : OrderedState L (p::ps) d) : OrderedState L ps d :=
  ⟨(List.nodup_cons.mp h.1).2,h.2.1,(fun q hq => h.2.2.1 q (.tail _ hq)),h.2.2.2⟩
private theorem ord_take {L : List ℕ} {p ps d} (h : OrderedState L (p::ps) d) : OrderedState L ps (d*p) := by
  obtain ⟨hn,hd,hps,hs,hm⟩ := h
  obtain ⟨hp,hpd,hmL⟩ := hps p (.head _)
  have ht := tailFacts hn hp (fun q hq => ⟨(hps q (.tail _ hq)).1,(hps q (.tail _ hq)).2.1⟩)
  refine ⟨(List.nodup_cons.mp hn).2,Nat.mul_ne_zero hd hp.ne_zero,
    fun q hq => ⟨(ht q hq).1,(ht q hq).2,(hps q (.tail _ hq)).2.2⟩,?_,?_⟩
  · exact (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hpd).symm).mpr ⟨hs,hp.squarefree⟩
  · intro q hq
    rw [Nat.primeFactors_mul hd hp.ne_zero,hp.primeFactors] at hq
    simpa using (Finset.mem_union.mp hq).elim (hm q) (fun h => by simpa [Finset.mem_singleton.mp h] using hmL)

lemma a_after_le (ps : List ℕ) (q : ℕ) (hp : ∀ p ∈ ps, p.Prime) : a (after ps q) ≤ a ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ht := fun t hm => hp t (.tail _ hm)
    have hpos := (v_bounds ps ht).1
    have hv : v (p::ps) ≤ v ps := by
      rw [v]; calc
        _ ≤ 1 * v ps := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hpos.le
        _ = _ := one_mul _
    have h : a ps ≤ a (p::ps) := one_div_le_one_div_of_le (v_bounds _ hp).1 hv
    rw [after]; split_ifs <;> first | exact h | exact (ih ht).trans h

private lemma sm_pairwise (ps : List ℕ) (sm : CostMap) (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) (hsm : ∀ t ∈ ps, sm t = after ps t) :
    ps.Pairwise (fun t q => cost sm q ≤ cost sm t) ∧ ∀t∈ps, 1 ≤ cost sm t := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hnp,hn⟩ := List.nodup_cons.mp hnd
    have ht := fun t hm => hp t (.tail _ hm)
    have hsp : sm p = ps := by simpa [after] using hsm p (.head _)
    have hst (t) (hm : t ∈ ps) : sm t = after ps t := by
      simpa [after,show t≠p from fun h => hnp (h ▸ hm)] using hsm t (.tail _ hm)
    obtain ⟨hs,hm⟩ := ih hn ht hst
    refine ⟨List.pairwise_cons.mpr ⟨?_,hs⟩, List.forall_mem_cons.mpr ⟨?_,hm⟩⟩
    · intro q hq; simpa [cost,hst q hq,hsp] using a_after_le ps q ht
    · have hv := v_bounds ps ht
      rw [cost,hsp,a]; exact (one_le_div hv.1).mpr hv.2

/-- Every prime in the root list costs at least one unit. -/
lemma one_le_cost_after (L : List ℕ) (hn : L.Nodup) (hp : ∀ p ∈ L, p.Prime) :
    ∀ p ∈ L, 1 ≤ cost (after L) p :=
  (sm_pairwise L (after L) hn hp (fun _ _ => rfl)).2

private lemma at_start (L : List ℕ) (hn : L.Nodup) (hp : ∀p∈L, p.Prime) : OrderedState L L 1 :=
  ⟨hn,one_ne_zero, fun q hq => ⟨hp q hq,(hp q hq).not_dvd_one,hq⟩,squarefree_one, by simp⟩

/-- Squarefreeness and prime support, independently of the sign of the root. -/
theorem moduli_support_root (T : Cutoff) (L : List ℕ) (hn : L.Nodup) (hp : ∀p∈L,p.Prime) (b : Bool) :
    ∀x∈moduli T L 1 b, Squarefree x ∧ ∀q∈x.primeFactors, q∈L :=
  moduli_forall T (fun ps d _ => OrderedState L ps d) _ (fun _ _ h => h.2.2.2)
    (fun _ _ _ _ h => ord_skip h) (fun _ _ _ _ h _ => ord_take h) _ _ _ (at_start L hn hp)

theorem moduli_support (T : Cutoff) (L : List ℕ) (hn : L.Nodup) (hp : ∀p∈L,p.Prime) :
    ∀x∈moduli T L 1 false, Squarefree x ∧ ∀q∈x.primeFactors, q∈L :=
  moduli_support_root T L hn hp false

theorem depthCut_support (R : ℕ) (hR : R%2=1) (T : Cutoff) (L : List ℕ)
    (hn : L.Nodup) (hp : ∀p∈L,p.Prime) :
    ∀x∈moduli (depthCut R T) L 1 false, x.primeFactors.card ≤ R := by
  let ok (ps : List ℕ) (d : ℕ) (b : Bool) : Prop := OrderedState L ps d ∧ d.primeFactors.card ≤ R ∧
      b = decide (d.primeFactors.card%2=1)
  apply moduli_forall (ok:=ok)
  · exact fun _ _ h => h.2.1
  · exact fun _ _ _ _ h => ⟨ord_skip h.1,h.2⟩
  · intro p ps d b h hT
    obtain ⟨ho,hl,hb⟩ := h
    have ha := ho.2.2.1 p (.head _)
    have hs := depth_mul_prime ha.1 ho.2.1 ha.2.1
    refine ⟨ord_take ho,?_,?_⟩
    · by_cases hb' : b=true
      · have hT' := hT hb'
        simp [depthCut] at hT'; omega
      · have hne : d.primeFactors.card ≠ R := by intro he; simp [he,hR] at hb; contradiction
        omega
    · rw [hs,hb]
      by_cases h : d.primeFactors.card%2=1
      · simp [h,show (d.primeFactors.card+1)%2=0 by omega]
      · simp [h,show (d.primeFactors.card+1)%2=1 by omega]
  · exact ⟨at_start L hn hp,by simp,by simp⟩

/-- The remaining-budget invariant is independent of the root sign. -/
theorem optCut_support_root (T : Cutoff) (L : List ℕ) (S : ℝ) (hn : L.Nodup) (hp : ∀p∈L,p.Prime)
    (hS : 2*a L ≤ S) (hT : ∀ d p, T d p = true → optCut S (after L) d p = true) (root : Bool) :
    ∀x∈moduli T L 1 root, spent (after L) x ≤ S-1 := by
  let sm := after L
  let ok (ps : List ℕ) (d : ℕ) (b : Bool) : Prop := OrderedState L ps d ∧
    ps.Pairwise (fun t q => cost sm q ≤ cost sm t) ∧ 1 ≤ available S sm d ∧
    (b=false → ∀p∈ps, 2*cost sm p ≤ available S sm d)
  obtain ⟨hs,hm⟩ := sm_pairwise L sm hn hp (fun _ _ => rfl)
  apply moduli_forall (ok:=ok)
  · intro d b h
    have he := h.2.2.1; dsimp [available,sm] at he; linarith
  · exact fun p ps d b h => ⟨ord_skip h.1,(List.pairwise_cons.mp h.2.1).2,
      h.2.2.1, fun hb q hq => h.2.2.2 hb q (.tail _ hq)⟩
  · intro p ps d b h hstop
    obtain ⟨ho,hpw,h1,hr⟩ := h
    have hpp := ho.2.2.1 p (.head _)
    have hcost := hm p hpp.2.2
    have hav := available_mul_prime hpp.1 ho.2.1 hpp.2.1 S sm
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hpw
    refine ⟨ord_take ho,ht,?_,?_⟩
    · rw [hav]; cases b with
      | false => linarith [hr rfl p (.head _)]
      | true => have hT' := hT d p (hstop rfl)
                change decide (_ ∧ _) = true at hT'
                have h3 : 3*cost sm p ≤ available S sm d := (of_decide_eq_true hT').1
                linarith
    · intro hb q hq
      have hb' : b=true := by cases b <;> simp_all
      have hT' := hT d p (hstop hb')
      change decide (_ ∧ _) = true at hT'
      have h3 : 3*cost sm p ≤ available S sm d := (of_decide_eq_true hT').1
      rw [hav]; linarith [hl q hq]
  · refine ⟨at_start L hn hp,hs,?_,?_⟩
    · simp only [available,spent,Nat.primeFactors_one,Finset.sum_empty,sub_zero]
      have hv := v_bounds L hp
      have ha : 1 ≤ a L := (one_le_div hv.1).mpr hv.2
      linarith
    · intro _ p hmem
      simp only [available,spent,Nat.primeFactors_one,Finset.sum_empty,sub_zero]
      have h := a_after_le L p hp
      change 2 * a (after L p) ≤ S; linarith

theorem optCut_support (T : Cutoff) (L : List ℕ) (S : ℝ) (hn : L.Nodup) (hp : ∀p∈L,p.Prime)
    (hS : 2*a L ≤ S) (hT : ∀ d p, T d p = true → optCut S (after L) d p = true) :
    ∀x∈moduli T L 1 false, spent (after L) x ≤ S-1 :=
  optCut_support_root T L S hn hp hS hT false

theorem depthCut_leaves_cost (R : ℕ) (hR : R%2=1) (L : List ℕ) (S A B : ℝ)
    (hn : L.Nodup) (hp : ∀p∈L,p.Prime) (hS : 2*a L ≤ S) (hA : 0≤A) (hB : 0≤B)
    (hcost : ∀p∈L, Real.log p ≤ A*cost (after L) p+B) :
    leaves (depthCut R (optCut S (after L))) L 1 false ≤ ⌊Real.exp (A*(S-1)+B*R)⌋₊+1 := by
  let T := depthCut R (optCut S (after L))
  have ht : ∀ d p, T d p = true → optCut S (after L) d p = true := by
    intro d p h; exact (Bool.and_eq_true_iff.mp h).2
  apply leaves_le_of_moduli_le _ _ _ hp hn
  intro x hx
  obtain ⟨hsq,hfac⟩ := moduli_support T L hn hp x hx
  have hs := optCut_support T L S hn hp hS ht x hx
  have hcard := depthCut_support R hR (optCut S (after L)) L hn hp x hx
  have hprod : ∏ q ∈ x.primeFactors, (q:ℝ) = x := by rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  have hlog : Real.log x = ∑ q ∈ x.primeFactors, Real.log q := by
    rw [← hprod]; simpa [hprod] using (@Real.log_prod ℕ x.primeFactors (fun q => q) (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero))
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
  apply Nat.le_floor
  rw [← Real.log_le_iff_le_exp hx0,hlog]
  calc
    _ ≤ ∑ q ∈ x.primeFactors, (A*cost (after L) q+B) := Finset.sum_le_sum (fun q hq => hcost q (hfac q hq))
    _ = A * spent (after L) x + B*x.primeFactors.card := by simp [spent,Finset.sum_add_distrib,Finset.mul_sum,mul_comm]
    _ ≤ _ := by gcongr

theorem depthCut_interval (R : ℕ) (hR : R%2=1) (L : List ℕ) (S A B : ℝ)
    (hn : L.Nodup) (hp : ∀p∈L,p.Prime) (hS : 2*a L ≤ S) (hA : 0≤A) (hB : 0≤B)
    (hcost : ∀p∈L, Real.log p ≤ A*cost (after L) p+B) (x : ℤ) (m : ℕ) :
    (m:ℝ)*(v L - W L false S - (tot L)^(R+1)/(R+1).factorial) -
      (Real.exp (A*(S-1)+B*R)+1) ≤ (actual x m L 1).card := by
  let T := depthCut R (optCut S (after L))
  have H := interval_lower x m T L hp hn
  have h₁ := depthCut_leaves_cost R hR L S A B hn hp hS hA hB hcost
  have h₁' : (leaves T L 1 false:ℝ) ≤ Real.exp (A*(S-1)+B*R)+1 := by
    have hh : (leaves T L 1 false:ℝ) ≤ (⌊Real.exp (A*(S-1)+B*R)⌋₊:ℝ)+1 := by exact_mod_cast h₁
    exact hh.trans (add_le_add_left (Nat.floor_le (Real.exp_pos _).le) _)
  change (m:ℝ)*mass recip L*(1-loss T recip L 1 false) - leaves T L 1 false ≤ _ at H
  rw [mass_eq] at H
  have h₂ := depthCut_raw_le R (optCut S (after L)) L hR hn hp
  rw [optCut_raw _ _ hn hp] at h₂
  have h₂' : raw T L 1 false ≤ W L false S + (tot L)^(R+1)/(R+1).factorial :=
    h₂.trans (add_le_add_right (elem_le_tot_pow_div L _) _)
  have hm := mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg m)
  unfold raw at hm
  linarith

end
end Erdos970.EulerBridge
