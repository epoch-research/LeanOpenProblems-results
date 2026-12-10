import Mathlib

/-! Finite Rosser interval lower sieve, arbitrary Bool cutoff on forced modulus and next prime.
The state b=false is the signed lower state, b=true the upper state. Public `moduli` is the
support of the signed formula; it has no repeats and `leaves` is its cardinality. -/
namespace Erdos970.Rosser

abbrev Cutoff := ℕ → ℕ → Bool

def mass (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | p :: ps => (1 - g p) * mass g ps

def main (T : Cutoff) (g : ℕ → ℝ) : List ℕ → ℕ → Bool → ℝ
  | [], _, _ => 1
  | p :: ps, d, false => main T g ps d false - g p * main T g ps (d*p) true
  | p :: ps, d, true => main T g ps d true -
      (if T d p then g p * main T g ps (d*p) false else 0)

noncomputable def loss (T : Cutoff) (g : ℕ → ℝ) : List ℕ → ℕ → Bool → ℝ
  | [], _, _ => 0
  | p :: ps, d, false => (loss T g ps d false + g p * loss T g ps (d*p) true) / (1-g p)
  | p :: ps, d, true => (loss T g ps d true + g p *
      (if T d p then loss T g ps (d*p) false else 1)) / (1-g p)

theorem mass_pos {g : ℕ → ℝ} {ps : List ℕ} (h : ∀ p ∈ ps, g p < 1) : 0 < mass g ps := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih => exact mul_pos (sub_pos.mpr (h _ (.head _))) (ih fun t ht => h t (.tail _ ht))

theorem main_eq_mass_loss {g : ℕ → ℝ} (T : Cutoff) (ps : List ℕ) (d : ℕ) (b : Bool)
    (h : ∀ p ∈ ps, g p < 1) :
    main T g ps d b = mass g ps * (if b then 1 + loss T g ps d b else 1 - loss T g ps d b) := by
  induction ps generalizing d b with
  | nil => cases b <;> simp [main, loss, mass]
  | cons p ps ih =>
    have hp := h p (.head _)
    have ht := fun d' b' => ih d' b' fun q hq => h q (.tail _ hq)
    cases b <;> simp only [main, mass, loss, ht, Bool.false_eq_true, ↓reduceIte] <;>
      (try split_ifs) <;> field_simp [ne_of_gt (sub_pos.mpr hp)] <;> ring

def leaves (T : Cutoff) : List ℕ → ℕ → Bool → ℕ
  | [], _, _ => 1
  | p :: ps, d, false => leaves T ps d false + leaves T ps (d*p) true
  | p :: ps, d, true => leaves T ps d true + if T d p then leaves T ps (d*p) false else 0

def siftFormula (T : Cutoff) (N : ℕ → ℝ) : List ℕ → ℕ → Bool → ℝ
  | [], d, _ => N d
  | p :: ps, d, false => siftFormula T N ps d false - siftFormula T N ps (d*p) true
  | p :: ps, d, true => siftFormula T N ps d true -
      if T d p then siftFormula T N ps (d*p) false else 0

theorem siftFormula_bounds (T : Cutoff) {S : List ℕ → ℕ → ℝ} {N : ℕ → ℝ}
    (ok : List ℕ → ℕ → Prop)
    (hN : ∀ d, ok [] d → S [] d = N d)
    (hrec : ∀ p l d, ok (p::l) d → S (p::l) d = S l d - S l (d*p))
    (hstate : ∀ p l d, ok (p::l) d → ok l d ∧ ok l (d*p))
    (hpos : ∀ l d, 0 ≤ S l d) (ps : List ℕ) (d : ℕ) (hok : ok ps d) :
    siftFormula T N ps d false ≤ S ps d ∧ S ps d ≤ siftFormula T N ps d true := by
  induction ps generalizing d with
  | nil => simp [siftFormula,hN d hok]
  | cons p ps ih =>
    obtain ⟨ht, hpt⟩ := hstate p ps d hok
    have h₁ := ih d ht
    have h₂ := ih (d*p) hpt
    simp only [siftFormula, hrec p ps d hok]
    constructor
    · linarith
    · split_ifs <;> linarith [hpos ps (d*p)]

theorem siftFormula_error (T : Cutoff) (N : ℕ → ℝ) (X : ℝ) (ps : List ℕ) (d : ℕ) (b : Bool)
    (hE : ∀ r > 0, |N r - X/r| ≤ 1) (hP : ∀ p ∈ ps, 0 < p) (hd : 0 < d) :
    |siftFormula T N ps d b - X/d * main T (fun p => 1/(p:ℝ)) ps d b| ≤ leaves T ps d b := by
  induction ps generalizing d b with
  | nil => simpa [siftFormula,main,leaves] using hE d hd
  | cons p ps ih =>
    have hp := hP p (.head _)
    have ht := fun q hq => hP q (.tail _ hq)
    have harr := ih d b ht hd
    have hmul := ih (d*p) (!b) ht (Nat.mul_pos hd hp)
    have sch : X / (d*p : ℕ) = X / d * (1/(p:ℝ)) := by push_cast; ring
    rw [sch] at hmul
    cases b <;> simp only [siftFormula,main,leaves, Bool.not_true,Bool.not_false] at * <;> (try split_ifs)
    all_goals simp only [Nat.cast_add,add_zero,sub_zero,mul_sub] <;>
      first | exact harr | (
        rw [show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring]
        apply (abs_sub _ _).trans
        gcongr <;> first | exact harr | simpa only [mul_assoc] using hmul)

noncomputable def actual (a : ℤ) (m : ℕ) (ps : List ℕ) (d : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Ico a (a+m)).filter fun x => d ∣ x.natAbs ∧ ∀ p ∈ ps, ¬p ∣ x.natAbs

private theorem count_error (a : ℤ) (m : ℕ) {d : ℕ} (hd : 0 < d) :
    |((actual a m [] d).card : ℝ) - m/d| ≤ 1 := by
  have hE : actual a m [] d = (Finset.Ico a (a+m)).filter fun x => (d:ℤ) ∣ x := by
    ext x; simp [actual, Int.natCast_dvd]
  rw [hE]
  have hp : 0 < (d:ℤ) := by exact_mod_cast hd
  let A : ℚ := (a:ℚ)/d
  let B : ℚ := ((a:ℚ)+m)/d
  have hab : A ≤ B := by dsimp [A,B]; gcongr; simp
  have hf : (((Finset.Ico a (a+m)).filter fun x => (d:ℤ) ∣ x).card : ℚ) =
      (⌈B⌉:ℚ) - ⌈A⌉ := by
    have hI := Int.Ico_filter_dvd_card a (a+m) hp
    push_cast at hI
    change (_ : ℤ) = max (⌈B⌉-⌈A⌉) 0 at hI
    rw [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil hab))] at hI
    exact_mod_cast hI
  have he : (m:ℚ)/d = B-A := by simp [A,B,add_div]
  have hQ : |(((Finset.Ico a (a+m)).filter fun x => (d:ℤ) ∣ x).card : ℚ) - m/d| ≤ 1 := by
    rw [hf, he, abs_le]
    have h1 := Int.le_ceil A
    have h2 := Int.le_ceil B
    have h3 := Int.ceil_lt_add_one A
    have h4 := Int.ceil_lt_add_one B
    constructor <;> linarith
  have hR := Rat.cast_le (K:=ℝ) |>.mpr hQ
  simpa using hR

private def Ok (ps : List ℕ) (d : ℕ) : Prop :=
  ps.Nodup ∧ ∀ p ∈ ps, p.Prime ∧ ¬p ∣ d

private theorem ok_tail (p : ℕ) (ps : List ℕ) (d : ℕ) (h : Ok (p::ps) d) :
    Ok ps d ∧ Ok ps (d*p) := by
  obtain ⟨hnd,h⟩ := h
  obtain ⟨hnp,hnd⟩ := List.nodup_cons.mp hnd
  have ht := fun q hq => h q (.tail _ hq)
  refine ⟨⟨hnd,ht⟩,hnd, fun q hq => ⟨(ht q hq).1, fun hf => ?_⟩⟩
  rcases (ht q hq).1.dvd_mul.mp hf with hqd | hqp
  · exact (ht q hq).2 hqd
  · have heq := (Nat.prime_dvd_prime_iff_eq (ht q hq).1 (h p (.head _)).1).mp hqp
    exact hnp (heq ▸ hq)

def moduli (T : Cutoff) : List ℕ → ℕ → Bool → List ℕ
  | [], d, _ => [d]
  | p::ps,d,false => moduli T ps d false ++ moduli T ps (d*p) true
  | p::ps,d,true => moduli T ps d true ++ (if T d p then moduli T ps (d*p) false else [])

theorem moduli_length (T : Cutoff) (ps : List ℕ) (d) (b) :
    (moduli T ps d b).length = leaves T ps d b := by
  induction ps generalizing d b with
  | nil => rfl
  | cons p ps ih => cases b <;> cases hT : T d p <;> simp [hT,leaves,moduli,ih]

private theorem moduli_dvd (T : Cutoff) (ps : List ℕ) (d) (b) {x} (hx : x ∈ moduli T ps d b) : d ∣ x := by
  induction ps generalizing d b with
  | nil => obtain rfl := (show x = d by simpa [moduli] using hx); rfl
  | cons p ps ih =>
    cases b <;> cases hT : T d p <;> simp [hT,moduli] at hx
    all_goals first | exact ih _ _ hx | (rcases hx with hx|hx <;> first | exact ih _ _ hx | exact (dvd_mul_right ..).trans (ih _ _ hx))

private theorem moduli_nodvd (T : Cutoff) (ps : List ℕ) (d) (b) {x}
    (hx : x ∈ moduli T ps d b) {q} (hq : q.Prime) (hn : q ∉ ps) (hd : ¬q ∣ d)
    (hP : ∀ p ∈ ps, p.Prime) : ¬q ∣ x := by
  induction ps generalizing d b with
  | nil => obtain rfl := (show x = d by simpa [moduli] using hx); exact hd
  | cons p ps ih =>
    have hnp : q ≠ p := fun h => hn (by simp [h])
    have hnt : q ∉ ps := fun h => hn (.tail _ h)
    have hpt := fun t ht => hP t (.tail _ ht)
    have hd' := hq.not_dvd_mul hd (fun hf => hnp ((Nat.prime_dvd_prime_iff_eq hq (hP p (.head _))).mp hf))
    cases b <;> cases hT : T d p <;> simp [hT,moduli] at hx
    all_goals first | exact ih _ _ hx hnt hd hpt | (
      rcases hx with hx|hx <;> first | exact ih _ _ hx hnt hd hpt | exact ih _ _ hx hnt hd' hpt)

private theorem moduli_nodup (T : Cutoff) (ps : List ℕ) (d) (b) (hok : Ok ps d) :
    (moduli T ps d b).Nodup := by
  induction ps generalizing d b with
  | nil => simp [moduli]
  | cons p ps ih =>
    have hp := hok.2 p (.head _)
    obtain ⟨ht,ht'⟩ := ok_tail p ps d hok
    have hdisj (a c : Bool) : List.Disjoint (moduli T ps d a) (moduli T ps (d*p) c) := by
      intro x hx hy
      apply moduli_nodvd T ps d a hx hp.1 (List.nodup_cons.mp hok.1).1 hp.2 (fun q hq => (ht.2 q hq).1)
      exact (dvd_mul_left p d).trans (moduli_dvd T ps (d*p) c hy)
    cases b <;> cases hT : T d p <;> simp [moduli,hT,List.nodup_append',ih _ _ ht, ih _ _ ht',hdisj]

theorem leaves_le_of_moduli_le (D : ℕ) (T : Cutoff) (ps : List ℕ)
    (hP : ∀ p ∈ ps, p.Prime) (hn : ps.Nodup) (hlev : ∀ x ∈ moduli T ps 1 false, x ≤ D) :
    leaves T ps 1 false ≤ D+1 := by
  let l := moduli T ps 1 false
  have hnd : l.Nodup := moduli_nodup T ps _ _ ⟨hn,fun p hm => ⟨hP p hm,(hP p hm).not_dvd_one⟩⟩
  have hsub : l.toFinset ⊆ Finset.range (D+1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hlev x (List.mem_toFinset.mp hx)))
  have hcard := Finset.card_le_card hsub
  simpa [List.toFinset_card_of_nodup hnd, l, moduli_length] using hcard

private theorem actual_rec (a : ℤ) (m p : ℕ) (ps : List ℕ) (d : ℕ) (h : Ok (p::ps) d) :
    ((actual a m (p::ps) d).card : ℝ) = (actual a m ps d).card - (actual a m ps (d*p)).card := by
  classical
  obtain ⟨hpp,hpd⟩ := h.2 p (.head _)
  have hplus : (actual a m ps d).filter (fun x => p ∣ x.natAbs) = actual a m ps (d*p) := by
    ext x
    simp only [actual, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi,hx,hs⟩,hpx⟩
      exact ⟨hi, (hpp.coprime_iff_not_dvd.mpr hpd).symm.mul_dvd_of_dvd_of_dvd hx hpx,hs⟩
    · rintro ⟨hi,hx,hs⟩
      exact ⟨⟨hi,(dvd_mul_right d p).trans hx,hs⟩,(dvd_mul_left p d).trans hx⟩
  have hminus : (actual a m ps d).filter (fun x => ¬p ∣ x.natAbs) = actual a m (p::ps) d := by
    ext x; simp only [actual,Finset.mem_filter,List.forall_mem_cons]; tauto
  have H := Finset.card_filter_add_card_filter_not (s:=actual a m ps d) (fun x => p ∣ x.natAbs)
  rw [hplus,hminus] at H
  exact sub_eq_of_eq_add (by exact_mod_cast H.symm.trans (Nat.add_comm ..)) |>.symm

theorem interval_lower (a : ℤ) (m : ℕ) (T : Cutoff) (ps : List ℕ)
    (hpr : ∀ p ∈ ps, p.Prime) (hn : ps.Nodup) :
    (m:ℝ) * mass (fun p => 1/(p:ℝ)) ps * (1 - loss T (fun p => 1/(p:ℝ)) ps 1 false) -
      leaves T ps 1 false ≤ (actual a m ps 1).card := by
  have hok : Ok ps 1 := ⟨hn, fun p hp => ⟨hpr _ hp,(hpr _ hp).not_dvd_one⟩⟩
  let F (qs : List ℕ) d : ℝ := (actual a m qs d).card
  have HB := (siftFormula_bounds T (S:=F) (N:=F []) Ok (fun _ _ => rfl) (actual_rec a m)
    ok_tail (fun _ _ => Nat.cast_nonneg _) ps 1 hok).1
  have h₀ : ∀ p ∈ ps, 0 < p := fun p hp => (hpr _ hp).pos
  have HE := (abs_le.mp (siftFormula_error T (F []) m ps 1 false (fun r hr => count_error a m hr)
    h₀ one_pos)).1
  have hlt : ∀ p ∈ ps, 1/(p:ℝ) < 1 := by
    intro p hp
    simpa using (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) (by exact_mod_cast (hpr _ hp).one_lt : (1:ℝ)<p))
  rw [main_eq_mass_loss _ _ _ _ hlt] at HE
  norm_num at HE
  dsimp only [F] at HB HE
  simp only [one_div,mul_assoc]
  linarith

theorem exists_coprime_of_margin {n : ℕ} (hn : 0 < n) (ps : List ℕ)
    (hp : ps.toFinset = n.primeFactors) (hnd : ps.Nodup) (T : Cutoff) (m : ℕ)
    (hmargin : (leaves T ps 1 false : ℝ) < (m:ℝ) * mass (fun p => 1/(p:ℝ)) ps *
      (1 - loss T (fun p => 1/(p:ℝ)) ps 1 false)) (a : ℤ) :
    ∃ i : ℕ, i < m ∧ (a+i).natAbs.Coprime n := by
  classical
  have heq (p : ℕ) : p ∈ ps ↔ p ∈ n.primeFactors := by rw [← hp,List.mem_toFinset]
  have H := interval_lower a m T ps (fun p hm => Nat.prime_of_mem_primeFactors ((heq p).mp hm)) hnd
  have hN : 0 < (actual a m ps 1).card := by exact_mod_cast (sub_pos.mpr hmargin).trans_le H
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hN
  have Hx : (a ≤ x ∧ x < a+(m:ℤ)) ∧ ((1:ℕ) ∣ x.natAbs ∧ ∀ p ∈ ps, ¬ p ∣ x.natAbs) := by
    simpa only [actual, Finset.mem_filter, Finset.mem_Ico] using hx
  obtain ⟨⟨hlo,hhi⟩,_,hg⟩ := Hx
  refine ⟨(x-a).toNat,by omega,?_⟩
  rw [show a+((x-a).toNat:ℤ) = x by omega]
  by_contra hbad
  obtain ⟨q,hq,hqx,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  exact hg q ((heq q).mpr (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.ne'⟩)) hqx

end Erdos970.Rosser
