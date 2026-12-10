import Submission.R970.PhysicalOffsetRoot12

/-!
# Actual marked sites and the physical lower Rosser slack

Indices are the signed sites themselves, with no randomization of the translate.
For a mark on parent `d` at `x`, assign the stopped product `d * x.natAbs.minFac`.
Retaining `x` makes this assignment injective *even across overlapping parent rows*.
We use `PhysicalRosser.Legal` and `Rosser.siftFormula_firstStops` literally.
-/
namespace Erdos970.Marks3
open Finset Rosser PhysicalRosser
noncomputable section

/-- The sifted contribution at an immediately stopped product `e`: all smaller primes
than the least factor of the (decreasing, squarefree) stopped word must be missed. -/
def stopSites (a : ℤ) (H e : ℕ) : Finset ℤ := actual a H (primesDescending e.minFac) e

def stopProducts (H : ℕ) (ps : List ℕ) : Finset ℕ := (stoppedModuli (cubeCut H) ps 1 false).toFinset

def leaf (a : ℤ) (H d : ℕ) : ℝ := (actual a H [] d).card

/-- Floor discrepancy for the literal integer interval, made public for f199. -/
theorem leaf_error (a : ℤ) (H : ℕ) {d : ℕ} (hd : 0 < d) : |leaf a H d - H/(d:ℝ)| ≤ 1 := by
  have hE : actual a H [] d = (Ico a (a+H)).filter fun x => (d:ℤ) ∣ x := by
    ext x; simp [actual, Int.natCast_dvd]
  rw [leaf, hE]
  have hp : 0 < (d:ℤ) := by exact_mod_cast hd
  let A : ℚ := (a:ℚ)/d
  let B : ℚ := ((a:ℚ)+H)/d
  have hab : A ≤ B := by dsimp [A,B]; gcongr; simp
  have hf : (((Ico a (a+H)).filter fun x => (d:ℤ) ∣ x).card : ℚ) = (⌈B⌉:ℚ) - ⌈A⌉ := by
    have hI := Int.Ico_filter_dvd_card a (a+H) hp
    push_cast at hI
    change (_ : ℤ) = max (⌈B⌉-⌈A⌉) 0 at hI
    rw [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil hab))] at hI
    exact_mod_cast hI
  have he : (H:ℚ)/d = B-A := by simp [A,B,add_div]
  have hQ : |(((Ico a (a+H)).filter fun x => (d:ℤ) ∣ x).card : ℚ) - H/d| ≤ 1 := by
    rw [hf, he, abs_le]
    have h1 := Int.le_ceil A
    have h2 := Int.le_ceil B
    have h3 := Int.ceil_lt_add_one A
    have h4 := Int.ceil_lt_add_one B
    constructor <;> linarith
  simpa using (Rat.cast_le (K:=ℝ) |>.mpr hQ)

private structure Good (ps : List ℕ) (d : ℕ) : Prop where
  seg : PrimeSegment ps
  large : ∀ q ∈ ps, ∀ r : ℕ, r.Prime → r ∣ d → q < r

private theorem Good.step {p d : ℕ} {ps : List ℕ} (h : Good (p::ps) d) :
    Good ps d ∧ Good ps (d*p) := by
  have ht (q : ℕ) (hq : q∈ps) := h.large q (.tail _ hq)
  refine ⟨⟨h.seg.tail, ht⟩, ⟨h.seg.tail, ?_⟩⟩
  intro q hq r hr hrd
  rcases hr.dvd_mul.mp hrd with hrd | hrp
  · exact ht q hq r hr hrd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (h.seg.prime _ (.head _))).mp hrp
    exact (List.pairwise_cons.mp h.seg.descending).1 q hq

private theorem minFac_snoc {d p : ℕ} (hp : p.Prime)
    (hlarge : ∀ r, r.Prime → r ∣ d → p < r) : (d*p).minFac = p := by
  have hdiv : p ∣ d*p := dvd_mul_left ..
  have hprime : (d*p).minFac.Prime := Nat.minFac_prime (fun h => hp.not_dvd_one (h ▸ hdiv))
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hdiv)
  rcases hprime.dvd_mul.mp (Nat.minFac_dvd (d*p)) with h | h
  · exact (hlarge _ hprime h).le
  · exact ((Nat.prime_dvd_prime_iff_eq hprime hp).mp h).ge

private theorem actual_split (a : ℤ) (H : ℕ) {p d : ℕ} {ps : List ℕ} (h : Good (p::ps) d) :
    ((actual a H (p::ps) d).card : ℝ) = (actual a H ps d).card - (actual a H ps (d*p)).card := by
  have hp := h.seg.prime p (.head _)
  have hcop : d.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun hd => (h.large p (.head _) p hp hd).false)).symm
  have hplus : (actual a H ps d).filter (fun x => p ∣ x.natAbs) = actual a H ps (d*p) := by
    ext x; simp only [actual, mem_filter]
    constructor
    · rintro ⟨⟨hi,hd,hs⟩,hx⟩; exact ⟨hi,hcop.mul_dvd_of_dvd_of_dvd hd hx,hs⟩
    · rintro ⟨hi, hx, hs⟩; exact ⟨⟨hi,(dvd_mul_right ..).trans hx,hs⟩,(dvd_mul_left ..).trans hx⟩
  have hminus : (actual a H ps d).filter (fun x => ¬p ∣ x.natAbs) = actual a H (p::ps) d := by
    ext x; simp only [actual, mem_filter,List.forall_mem_cons]; tauto
  have hH := card_filter_add_card_filter_not (s := actual a H ps d) (fun x => p ∣ x.natAbs)
  rw [hplus, hminus] at hH
  exact eq_sub_of_add_eq (by exact_mod_cast (Nat.add_comm ..).trans hH)

private theorem actual_at_stop (a : ℤ) (H : ℕ) {p d : ℕ} {ps : List ℕ} (h : Good (p::ps) d) :
    actual a H ps (d*p) = stopSites a H (d*p) := by
  rw [stopSites, minFac_snoc (h.seg.prime _ (.head _)) (h.large p (.head _))]
  have hm (q : ℕ) : q ∈ ps ↔ q ∈ primesDescending p := by
    change q ∈ ps ↔ q ∈ p.primesBelow.sort _
    rw [mem_sort,Nat.mem_primesBelow]
    exact ⟨fun hq => ⟨(List.pairwise_cons.mp h.seg.descending).1 _ hq,h.seg.tail.prime _ hq⟩,
      fun ⟨hqp,hq⟩ => h.seg.smaller_in_tail hq hqp⟩
  ext x; simp only [actual, mem_filter, ← hm]

/-- Exact genuine signed-interval stop accounting, including all translates a. -/
theorem stop_sum (a : ℤ) (H : ℕ) {ps : List ℕ} (hs : PrimeSegment ps) :
    ∑ e ∈ stopProducts H ps, ((stopSites a H e).card : ℝ) =
      (actual a H ps 1).card - siftFormula (cubeCut H) (leaf a H) ps 1 false := by
  let V (e : ℕ) : ℝ := (stopSites a H e).card
  have he := siftFormula_firstStops (cubeCut H) (leaf a H) V
    (fun qs d => ((actual a H qs d).card : ℝ)) (fun qs d _ => Good qs d)
    (fun _ _ _ => rfl) (fun _ _ _ _ h => actual_split a H h)
    (fun _ _ _ _ h => h.step) (fun _ _ _ h _ => by dsimp [V]; rw [actual_at_stop a H h])
    ps 1 false ⟨hs,fun _ _ _ hr hd => (hr.not_dvd_one hd).elim⟩
  rw [stopProducts, List.sum_toFinset _ (stoppedModuli_cubeCut_nodup H hs.descending hs.prime)]
  change ((stoppedModuli _ ps 1 false).map V).sum = _
  simpa only [Bool.false_eq_true, ↓reduceIte, eq_sub_iff_add_eq, add_comm] using
    (eq_sub_iff_add_eq.mp he)

private theorem flag_snoc (v : List ℕ) (p : ℕ) : decide (Odd (v++[p]).length) = !decide (Odd v.length) := by
  simp only [List.length_append, List.length_singleton, ← decide_not]
  congr 1; apply propext; rw [Nat.odd_iff, Nat.odd_iff]; omega

/-- Converse trace direction, keeping a general already-passed prefix. -/
private theorem trace_append_reject (D : ℝ) (ps v u : List ℕ) (p : ℕ)
    (hs : (u++[p]).Sublist ps) (hlegal : Legal D (v++u)) (ho : Odd (v++u).length)
    (hfail : D < ((v++u).prod:ℝ)*(p:ℝ)^3) :
    u++[p] ∈ trace (physicalCut D) true ps v.prod (decide (Odd v.length)) := by
  induction ps generalizing v u with
  | nil => simp_all
  | cons q ps ih =>
    rw [trace,List.mem_append]
    rcases List.sublist_cons_iff.mp hs with hs | ⟨l,hl,hs⟩
    · exact Or.inl (ih _ _ hs hlegal ho hfail)
    · right
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, List.nil_eq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [List.append_nil] at ho hfail
        have heq : physicalCut D v.prod p = false := decide_eq_false hfail.not_ge
        simp [ho, heq]
      | cons r u =>
        simp only [List.cons_append,List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hpass : ¬(decide (Odd v.length) && !(physicalCut D v.prod r)) = true := by
          intro h
          obtain ⟨hh,hx⟩ : Odd v.length ∧ D < (v.prod:ℝ)*(r:ℝ)^3 := by simpa [physicalCut] using h
          apply hx.not_ge
          apply hlegal v r u rfl
          rw [Nat.odd_iff] at hh; rw [Nat.even_iff]; omega
        rw [if_neg hpass,List.mem_map]
        refine ⟨u++[p],?_,rfl⟩
        have e : (v++[r])++u = v++r::u := by simp [List.append_assoc]
        have hh := ih (v++[r]) u hs (e ▸ hlegal) (e ▸ ho) (e ▸ hfail)
        simpa only [flag_snoc, List.prod_append, List.prod_cons, List.prod_nil, mul_one] using hh

/-- Every legal odd parent and rejected smaller take in the prime list occurs in the
actual Rosser stop list (the non-asymptotic converse to `stoppedModuli_firstStop`). -/
theorem mem_stopProducts_of_reject {D p : ℕ} {ps v : List ℕ} (hs : (v++[p]).Sublist ps)
    (hlegal : Legal (D:ℝ) v) (ho : Odd v.length) (hfail : D < v.prod*p^3) :
    v.prod*p ∈ stopProducts D ps := by
  have hf : (D:ℝ) < (v.prod:ℝ)*(p:ℝ)^3 := by exact_mod_cast hfail
  have ht := trace_append_reject (D:ℝ) ps [] v p hs (by simpa using hlegal) (by simpa using ho) (by simpa using hf)
  simp only [stopProducts, List.mem_toFinset, stoppedModuli_trace, cubeCut_eq_physicalCut, one_mul, List.mem_map]
  exact ⟨v++[p], by simpa using ht, by simp⟩

/-- A genuine passing odd parent from the given segment, above `upper`. -/
def Parent (H : ℕ) (ps : List ℕ) (upper : ℝ) (d : ℕ) : Prop :=
  ∃ v : List ℕ, v.prod = d ∧ v.Sublist ps ∧ Odd v.length ∧ Legal (H:ℝ) v ∧ ∀ q∈v, upper < q

/-- The usual f326 combinatorial payload implies `Parent`; proof recovers the
unique prime word from the actual Boolean recursion, not from a relaxed budget. -/
theorem Parent.of_moduli {H d : ℕ} {ps : List ℕ} {Y : ℝ} (hs : PrimeSegment ps)
    (hm : d ∈ moduli (cubeCut H) ps 1 false) (ho : Odd d.primeFactorsList.length)
    (hbig : ∀ q∈d.primeFactorsList, Y < q) : Parent H ps Y d := by
  rw [cubeCut_eq_physicalCut,moduli_trace,List.mem_map] at hm
  obtain ⟨v,hv,he⟩ := hm
  simp only [one_mul] at he
  have hsub := trace_sublist _ false hv
  have hperm := Nat.primeFactorsList_unique he (fun q hq => hs.prime q (hsub.subset hq))
  have hempty : Legal (H:ℝ) [] := by intro u p t h; simp at h
  exact ⟨v,he,hsub,hperm.length_eq ▸ ho,by
    simpa using trace_sound (H:ℝ) false ps [] hempty v (by simpa using hv),
    fun q hq => hbig q (hperm.mem_iff.mp hq)⟩

/-- A dyad-independent parent credit. The second coordinate (the actual signed site)
will be retained by the injection `(d,x) ↦ (d*x.natAbs.minFac,x)`. -/
def credited (a : ℤ) (H : ℕ) (ps : List ℕ) (d : ℕ) : Finset ℤ := by
  classical
  exact (Ico a (a+H)).filter fun x =>
    d*x.natAbs.minFac ∈ stopProducts H ps ∧ x ∈ stopSites a H (d*x.natAbs.minFac)

/-- The full credit on ANY finite parent set is spent at most once in the exact root slack. -/
theorem credits_le_slack (a : ℤ) (H : ℕ) {ps : List ℕ} (hs : PrimeSegment ps) (S : Finset ℕ) :
    ∑ d∈S, ((credited a H ps d).card : ℝ) ≤
      (actual a H ps 1).card - siftFormula (cubeCut H) (leaf a H) ps 1 false := by
  classical
  rw [← stop_sum a H hs]
  have h : (S.sigma (credited a H ps)).card ≤ ((stopProducts H ps).sigma (stopSites a H)).card := by
    apply card_le_card_of_injOn (fun t : Σ _ : ℕ, ℤ => ⟨t.1*t.2.natAbs.minFac,t.2⟩)
    · intro ⟨d,x⟩ hx
      exact mem_sigma.mpr (mem_filter.mp (mem_sigma.mp hx).2).2
    · intro ⟨d,x⟩ _ ⟨f,y⟩ _ h
      obtain ⟨he,hx⟩ := Sigma.ext_iff.mp h
      have hxy : x = y := eq_of_heq hx
      subst y
      have hh : d*x.natAbs.minFac = f*x.natAbs.minFac := he
      obtain rfl := Nat.mul_right_cancel (Nat.minFac_pos x.natAbs) hh
      rfl
  rw [card_sigma, card_sigma] at h
  exact_mod_cast h

/-- True signed-interval site criterion: a marked prime below every parent factor,
no hit at or below `Z`. One arbitrary named mark suffices, not necessarily the
smallest hit. The smallest hit gives the stopped take. -/
theorem credited_of_mark {a x : ℤ} {H d : ℕ} {ps : List ℕ} {Z Y : ℝ}
    (hs : PrimeSegment ps) (hp : Parent H ps Y d) (hx : x ∈ actual a H [] d)
    (havoid : ∀ r : ℕ, r.Prime → (r:ℝ) ≤ Z → ¬r ∣ x.natAbs)
    (hmark : ∃ r : ℕ, r.Prime ∧ (r:ℝ) ≤ Y ∧ r ∣ x.natAbs)
    (hdeep : ∀ p : ℕ, Z < (p:ℝ) → H < d*p^3) : x ∈ credited a H ps d := by
  classical
  obtain ⟨v,he,hsub,ho,hlegal,hbig⟩ := hp
  obtain ⟨s,hsp,hsY,hsx⟩ := hmark
  have hprime : ∀ q∈v, q.Prime := fun q hq => hs.prime q (hsub.subset hq)
  let p := x.natAbs.minFac
  have hpp : p.Prime := Nat.minFac_prime (fun h => hsp.not_dvd_one (h ▸ hsx))
  have hpx : p ∣ x.natAbs := Nat.minFac_dvd _
  have hple : p ≤ s := Nat.minFac_le_of_dvd hsp.two_le hsx
  have hlt (q) (hq : q ∈ v) : p < q := by
    exact_mod_cast ((Nat.cast_le.mpr hple : (p:ℝ) ≤ s).trans hsY).trans_lt (hbig q hq)
  have hpd (r : ℕ) (hr : r.Prime) (hrd : r ∣ d) : p < r :=
    hlt r (mem_list_primes_of_dvd_prod hr.prime (fun q hq => (hprime q hq).prime) (he ▸ hrd))
  have hm : (d*p).minFac = p := minFac_snoc hpp hpd
  have hcop : d.Coprime p := (hpp.coprime_iff_not_dvd.mpr (fun h => (hpd _ hpp h).false)).symm
  obtain ⟨q,hq⟩ := v.exists_mem_of_ne_nil (by rintro rfl; simp at ho)
  have hpseg := hs.complete q (hsub.subset hq) p hpp (hlt q hq)
  have hdesc : (v++[p]).Pairwise (·>·) := List.pairwise_append.mpr
    ⟨hs.descending.sublist hsub, by simp, fun i hi j hj => (List.mem_singleton.mp hj) ▸ hlt i hi⟩
  have hsub' : (v++[p]).Sublist ps := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset hdesc.nodup (by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hsub.subset hr
      · exact (List.mem_singleton.mp hr) ▸ hpseg)) hdesc hs.descending
  have hZ : Z < (p:ℝ) := lt_of_not_ge (fun h => havoid p hpp h hpx)
  have hsprod : d*p ∈ stopProducts H ps := he ▸ mem_stopProducts_of_reject hsub' hlegal ho (he ▸ hdeep p hZ)
  obtain ⟨hI,hdx,_⟩ := mem_filter.mp hx
  have hstop : x ∈ stopSites a H (d*p) := by
    rw [stopSites, hm]
    refine mem_filter.mpr ⟨hI, hcop.mul_dvd_of_dvd_of_dvd hdx hpx, ?_⟩
    intro r hr hx'
    obtain ⟨hrp,hr'⟩ := Nat.mem_primesBelow.mp ((mem_sort _).mp hr)
    exact hrp.not_ge (Nat.minFac_le_of_dvd hr'.two_le hx')
  exact mem_filter.mpr ⟨hI,hsprod,hstop⟩

/-- Annular sites from f185, with real endpoints; their coordinates are the signed
sites (in `[a,a+H)`) rather than 0-based offsets. -/
def annular (a : ℤ) (H : ℕ) (Q : ℝ) (d : ℕ) : Finset ℤ := by
  classical
  exact (actual a H [] d).filter fun x =>
    (∀ p : ℕ, p.Prime → (p:ℝ) ≤ (2*Q)^(1/3 : ℝ) → ¬p ∣ x.natAbs) ∧
    ∃ s : ℕ, s.Prime ∧ Q^(3/8 : ℝ) < s ∧ (s:ℝ) ≤ Q^(2/5 : ℝ) ∧ s ∣ x.natAbs

/-- No equality-boundary loss: at `H/d = 2Q` the least hit is STILL strictly
above `(2Q)^(1/3)` and the weak physical cutoff actually rejects it. -/
theorem annular_subset {a : ℤ} {H d : ℕ} {Q : ℝ} {ps : List ℕ} (hs : PrimeSegment ps)
    (hQ : 0 < Q) (hp : Parent H ps (Q^(2/5:ℝ)) d) (hd : (H:ℝ)/d ≤ 2*Q) :
    annular a H Q d ⊆ credited a H ps d := by
  classical
  intro x hx
  obtain ⟨hx, havoid, s, hsp, _, hsle, hsx⟩ := mem_filter.mp hx
  refine credited_of_mark hs hp hx havoid ⟨s,hsp,hsle,hsx⟩ ?_
  intro p hpZ
  have hp0 := mul_pos two_pos hQ
  have hcube : 2*Q < (p:ℝ)^3 := by
    calc
      2*Q = ((2*Q)^(1/3:ℝ))^3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
        norm_num
      _ < (p:ℝ)^3 := pow_lt_pow_left₀ hpZ (Real.rpow_nonneg hp0.le _) (by decide : 3 ≠ 0)
  obtain ⟨v,rfl,hsub,_⟩ := hp
  have hv : 0 < (v.prod:ℝ) := Nat.cast_pos.mpr (List.prod_pos (fun q hq => (hs.prime _ (hsub.subset hq)).pos))
  have hh := (div_le_iff₀ hv).mp hd
  have hh' : (H:ℝ) < (v.prod:ℝ)*(p:ℝ)^3 := hh.trans_lt (by rw [mul_comm (v.prod:ℝ)]; exact mul_lt_mul_of_pos_right hcube hv)
  exact_mod_cast hh'

end
end Erdos970.Marks3
