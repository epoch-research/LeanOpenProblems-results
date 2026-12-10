import Submission.R970.BoxComplete12

/-! # Converting p12's realized `Occurs` on the stopped flow
An initial physical seed pair may have been chosen before the regular root;
its primes are retained in the complete word, as are all the later steering pairs. -/
namespace MarkedBox12
open Finset Real Forced12 Flow6 LowerFlow12
open scoped Classical
noncomputable section

lemma flatten_append (w w' : List Pair) : Pairs.primes (w++w') = Pairs.primes w++Pairs.primes w' := by
  induction w with | nil => rfl | cons e w ih => obtain ⟨p,q⟩ := e; simp [Pairs.primes,ih]

/-- No regularity restriction on the first pair (e.g. before forming the tilted root). -/
theorem physical_order {Y t : ℝ} {w : List Pair} (hw : Physical Y t w) :
    (∀ p∈Pairs.primes w, p.Prime ∧ t<ell p) ∧ (Pairs.primes w).Pairwise (· < ·) := by
  induction w generalizing Y t with
  | nil => simp [Pairs.primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e; obtain ⟨he,hw⟩ := hw
    obtain ⟨hb,hc⟩ := mem_choices.mp he
    obtain ⟨hpp,hp,_⟩ := mem_band.mp hb; obtain ⟨hqq,hq,_⟩ := mem_band.mp hc
    obtain ⟨hprime,hsort⟩ := ih hw
    have lt' {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : ell p < ell q) : p<q := by
      exact_mod_cast (Real.log_lt_log_iff (Nat.cast_pos.mpr hp.pos) (Nat.cast_pos.mpr hq.pos)).mp h
    simp only [Pairs.primes,List.forall_mem_cons,List.pairwise_cons]; exact
      ⟨⟨⟨hpp,hp⟩,⟨hqq,hp.trans hq⟩,fun a ha => ⟨(hprime a ha).1,hp.trans (hq.trans (hprime a ha).2)⟩⟩,
       ⟨lt' hpp hqq hq,fun a ha => lt' hpp (hprime a ha).1 (hq.trans (hprime a ha).2)⟩,
       (fun a ha => lt' hqq (hprime a ha).1 (hprime a ha).2),hsort⟩

lemma last_bound {C : ℝ} (hC : 0≤C) (hM : MassError C) {x : Reg C} {w : List Pair}
    (hw : (primeFlow hC hM).Valid x w) : x.t ≤ ((primeFlow hC hM).last x w).t ∧
    ∀ p∈Pairs.primes w, p.Prime ∧ ell p ≤ ((primeFlow hC hM).last x w).t := by
  let D := primeFlow hC hM
  induction w generalizing x with
  | nil => simp [Flow.last,Pairs.primes]
  | cons e w ih =>
    obtain ⟨p,q⟩ := e; obtain ⟨he,hw⟩ := hw
    have he' : (p,q)∈choices x.Y x.t := he
    obtain ⟨hb,hc⟩ := mem_choices.mp he'; obtain ⟨hpp,hp,_⟩ := mem_band.mp hb; obtain ⟨hqq,hq,_⟩ := mem_band.mp hc
    obtain ⟨ht,hw'⟩ := ih hw
    change (next x (p,q)).t ≤ _ at ht; rw [next_t he'] at ht
    exact ⟨(hp.trans hq).le.trans ht,by simp only [Pairs.primes,List.forall_mem_cons]; exact ⟨⟨hpp,hq.le.trans ht⟩,⟨hqq,ht⟩,hw'⟩⟩

/-- A stopped-flow witness on a word before steering is sufficient. Neither the
original mark position nor any actual sampled prime is fed to the final reader. -/
theorem at_of_occurs {C : ℝ} (hC : 0≤C) (hM : MassError C) {x : Reg C} {w : List Pair} {s : ℕ} (hs : Odd s)
    {η lo hi : ℝ} (hη : 0<η) (ho : (primeFlow hC hM).Occurs (steps s) (mark s η) lo hi x w)
    (initial steer : List ℕ) (hinit : ∀p∈initial, p.Prime ∧ ell p ≤ x.t)
    (hsort : (initial++(Pairs.primes w++steer)).Pairwise (· < ·)) :
    ∃k, At s η lo hi (ids η (initial++(Pairs.primes w++steer))) k := by
  let D := primeFlow hC hM
  obtain ⟨a,b,c,rfl,ha,hlo,hhi,_,hb,_⟩ := ho
  let z := D.last x a
  have hz : 0<z.Y := D.Y_pos z
  obtain ⟨ht,hprev⟩ := last_bound hC hM ha
  have hprior : ∀p∈initial++Pairs.primes a, p.Prime ∧ 3*ell p ≤ z.Y := by
    intro p hp; have hbound : p.Prime ∧ ell p ≤ z.t := by
      rcases List.mem_append.mp hp with hp|hp
      · exact ⟨(hinit _ hp).1,(hinit _ hp).2.trans ht⟩
      · exact hprev _ hp
    exact ⟨hbound.1,by linarith only [hbound.2,z.regular]⟩
  have H := forced_at hs hη hz hlo hhi.le hb (initial++Pairs.primes a) (Pairs.primes c++steer) hprior
    (by simpa only [flatten_append,List.append_assoc] using hsort)
  exact ⟨_,by simpa only [flatten_append,List.append_assoc] using H⟩

/-- Ready-made constructor for seeded, marked, steered pair histories. Steering supplies
just an ordinary walk extension and the frozen-to-macroscopic separation inequality. -/
theorem seed_of_occurs (B : Config) {C : ℝ} (hC : 0≤C) (hM : MassError C) (hs : Odd B.s) {x : Reg C} {init w steer : List Pair}
    (hmark : (primeFlow hC hM).Occurs (steps B.s) (mark B.s B.η) B.lo B.hi x w)
    (hinit : ∀p∈Pairs.primes init, p.Prime ∧ ell p ≤ x.t) {t : ℝ}
    (hphysical : Physical B.Y₀ t (init++(w++steer)))
    (hsmall : ∀p∈Pairs.primes (init++(w++steer)), (p:ℝ)<(11/10)*(B.X/(Pairs.product (init++(w++steer))))) :
    B.Seed (Pairs.primes (init++(w++steer))) := by
  obtain ⟨hpr,horder⟩ := physical_order hphysical
  refine ⟨fun p hp => (hpr p hp).1,horder,pairs_even _,asc_of_physical hphysical,?_,hsmall⟩
  simpa only [flatten_append] using at_of_occurs hC hM hs B.hη hmark (Pairs.primes init) (Pairs.primes steer) hinit
    (by simpa only [flatten_append] using horder)

end
end MarkedBox12
