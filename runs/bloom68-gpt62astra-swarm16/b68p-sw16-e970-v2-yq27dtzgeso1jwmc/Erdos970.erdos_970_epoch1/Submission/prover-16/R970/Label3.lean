import Submission.R970.Marks3

/-!
# Residue-labelled annular sites, in natural and signed coordinates

`residueAnnular H Q r d` uses natural offsets `[0,H)` and arbitrary (not necessarily
reduced) natural residue labels `r p`. `residueAnnularAt u` allows `[u,u+H)`;
`u = 1` is `[1,H]`. No CRT choice is made. For coherent labels the coordinate map
`n ↦ a+n-u` is a bijection onto the *actual* signed `Marks3.annular a H Q d`.
Only the parent is required to be squarefree. No sign/size assumption on `a` or
nonzero-site assumption is needed.
-/
namespace Erdos970.Label3
open Finset Rosser
noncomputable section

/-- A genuine hit on a common residue word, with the same label at a prime in all tests. -/
abbrev Hit (r : ℕ → ℕ) (n p : ℕ) : Prop := n ≡ r p [MOD p]

/-- The inner cutoff is closed; the marking prime lies in a left-open, right-closed band. -/
def AnnularMask (Q : ℝ) (r : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → (p : ℝ) ≤ (2 * Q) ^ (1/3 : ℝ) → ¬ Hit r n p) ∧
  ∃ s : ℕ, s.Prime ∧ Q ^ (3/8 : ℝ) < s ∧ (s : ℝ) ≤ Q ^ (2/5 : ℝ) ∧ Hit r n s

/-- Natural marked sites on `[u,u+H)`; the parent condition is a hit at *every*
prime dividing `d`. The observable is a finset of sites, not of `(site,mark)` pairs. -/
def residueAnnularAt (u H : ℕ) (Q : ℝ) (r : ℕ → ℕ) (d : ℕ) : Finset ℕ := by
  classical
  exact (Ico u (u+H)).filter fun n =>
    (∀ p : ℕ, p.Prime → p ∣ d → Hit r n p) ∧ AnnularMask Q r n

/-- Zero-based version. On this interval the signed physical labels are `-a mod p`. -/
abbrev residueAnnular (H : ℕ) (Q : ℝ) (r : ℕ → ℕ) (d : ℕ) := residueAnnularAt 0 H Q r d

theorem mem_residueAnnularAt {u H n d : ℕ} {Q : ℝ} {r : ℕ → ℕ} :
    n ∈ residueAnnularAt u H Q r d ↔
      (u ≤ n ∧ n < u+H) ∧ (∀ p : ℕ, p.Prime → p ∣ d → Hit r n p) ∧
      AnnularMask Q r n := by classical simp [residueAnnularAt]

/-- A signed residue represented naturally. Only positive moduli are used below. -/
def residue (z : ℤ) (m : ℕ) : ℕ := (z % (m : ℤ)).toNat

/-- For a physical translate at `a`, the natural label at an offset counted from `u`
is `u-a mod p`. Congruence, not equality of chosen representatives, suffices. -/
def Coherent (u : ℕ) (a : ℤ) (r : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → r p ≡ residue ((u : ℤ)-a) p [MOD p]

theorem coherent_residue (u : ℕ) (a : ℤ) : Coherent u a (residue ((u : ℤ)-a)) :=
  fun _ _ => Nat.ModEq.rfl

/-- This congruence-to-divisibility conversion is valid for *any* positive modulus. -/
theorem modEq_residue_iff {m n : ℕ} (z : ℤ) (hm : 0 < m) :
    n ≡ residue z m [MOD m] ↔ m ∣ ((n : ℤ)-z).natAbs := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : (residue z m : ℤ) ≡ z [ZMOD m] := by
    rw [residue, Int.toNat_of_nonneg (Int.emod_nonneg _ hm')]
    exact Int.mod_modEq ..
  rw [← Int.natCast_modEq_iff, ← Int.natCast_dvd, ← Int.modEq_iff_dvd]
  exact ⟨fun h => hr.symm.trans h.symm, fun h => h.symm.trans hr.symm⟩

/-- The literal signed site reached from a natural interval offset. -/
abbrev physical (a : ℤ) (u n : ℕ) : ℤ := a + n - u

theorem hit_iff {a : ℤ} {u n p : ℕ} {r : ℕ → ℕ} (h : Coherent u a r) (hp : p.Prime) :
    Hit r n p ↔ p ∣ (physical a u n).natAbs := by
  have he : physical a u n = (n : ℤ) - ((u : ℤ) - a) := by unfold physical; abel
  rw [he, ← modEq_residue_iff _ hp.pos]
  exact ⟨fun hn => hn.trans (h p hp), fun hn => hn.trans (h p hp).symm⟩

/-- The `Sublist` of the genuine prime segment supplies distinctness and primality;
`Parent` need not carry an extra squarefreeness field. -/
theorem parent_squarefree {H d : ℕ} {ps : List ℕ} {Y : ℝ} (hs : PrimeSegment ps)
    (hp : Marks3.Parent H ps Y d) : Squarefree d := by
  obtain ⟨v,rfl,sub,_⟩ := hp
  have hv (p : ℕ) (hp : p ∈ v) := hs.prime p (sub.subset hp)
  apply (Nat.squarefree_iff_nodup_primeFactorsList (List.prod_pos (fun p hp => (hv p hp).pos)).ne').mpr
  exact (Nat.primeFactorsList_unique rfl hv).nodup (hs.descending.sublist sub).nodup

private theorem prime_tests_iff {d k : ℕ} (hd : Squarefree d) :
    (∀ p : ℕ, p.Prime → p ∣ d → p ∣ k) ↔ d ∣ k := by
  refine ⟨fun test => ?_, fun h _ _ hpd => hpd.trans h⟩
  by_cases hk : k = 0
  · simp [hk]
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hk]
  exact fun p hp => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, test p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp), hk⟩

/-- Pointwise equivalence in signed coordinates. This also covers crossing 0,
empty intervals, and multiple possible small marking primes. -/
theorem mem_iff_physical {u H d n : ℕ} {a : ℤ} {Q : ℝ} {r : ℕ → ℕ}
    (hd : Squarefree d) (hr : Coherent u a r) :
    n ∈ residueAnnularAt u H Q r d ↔ physical a u n ∈ Marks3.annular a H Q d := by
  classical
  have loc : (u ≤ n ∧ n < u+H) ↔ a ≤ physical a u n ∧ physical a u n < a+H := by
    unfold physical; omega
  have parent : (∀ p : ℕ, p.Prime → p ∣ d → Hit r n p) ↔ d ∣ (physical a u n).natAbs := by
    rw [← prime_tests_iff hd]
    exact ⟨fun h p hp hpd => (hit_iff hr hp).mp (h p hp hpd),
      fun h p hp hpd => (hit_iff hr hp).mpr (h p hp hpd)⟩
  rw [mem_residueAnnularAt, loc, parent]
  simp only [Marks3.annular, Rosser.actual, mem_filter, mem_Ico, List.not_mem_nil, false_implies,
    implies_true, and_true, AnnularMask]
  constructor
  · rintro ⟨hI,hdx,hn,s,hs,hl,hu,hh⟩
    exact ⟨⟨hI,hdx⟩,fun p hp hz h => hn p hp hz ((hit_iff hr hp).mpr h),
      s,hs,hl,hu,(hit_iff hr hs).mp hh⟩
  · rintro ⟨⟨hI,hdx⟩,hn,s,hs,hl,hu,hh⟩
    exact ⟨hI,hdx,fun p hp hz h => hn p hp hz ((hit_iff hr hp).mp h),
      s,hs,hl,hu,(hit_iff hr hs).mpr hh⟩

/-- Exact cardinal equality, with explicit inverse `x ↦ (x-a+u).toNat`. -/
theorem card_residueAnnularAt_eq {u H d : ℕ} {a : ℤ} {Q : ℝ} {r : ℕ → ℕ}
    (hd : Squarefree d) (hr : Coherent u a r) :
    (residueAnnularAt u H Q r d).card = (Marks3.annular a H Q d).card := by
  classical
  have inverse (x : ℤ) (hx : x ∈ Marks3.annular a H Q d) :
      physical a u (x-a+u).toNat = x := by
    have hn : a ≤ x := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    unfold physical
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  apply card_nbij' (physical a u) (fun x => (x-a+u).toNat)
  · exact fun _ hn => (mem_iff_physical hd hr).mp hn
  · intro x hx
    exact (mem_iff_physical hd hr).mpr ((inverse x hx).symm ▸ hx)
  · intro n _; change (a + (n : ℤ) - u - a + u).toNat = n
    rw [show a + (n : ℤ) - u - a + u = n by abel, Int.toNat_natCast]
  · exact fun x hx => inverse x hx

/-- Direct parent-facing form. No quantitative comparison between `Q,H,d` is
needed just to change coordinates. -/
theorem card_residueAnnularAt_parent {u H d : ℕ} {a : ℤ} {Q Y : ℝ} {r : ℕ → ℕ} {ps : List ℕ}
    (hs : PrimeSegment ps) (hp : Marks3.Parent H ps Y d) (hr : Coherent u a r) :
    (residueAnnularAt u H Q r d).card = (Marks3.annular a H Q d).card :=
  card_residueAnnularAt_eq (parent_squarefree hs hp) hr

theorem card_residueAnnular_eq {H d : ℕ} (a : ℤ) (Q : ℝ) {ps : List ℕ} {Y : ℝ}
    (hs : PrimeSegment ps) (hp : Marks3.Parent H ps Y d) :
    (residueAnnular H Q (residue (-a)) d).card = (Marks3.annular a H Q d).card := by
  apply card_residueAnnularAt_parent hs hp
  simpa using coherent_residue 0 a

theorem card_one_based_eq {H d : ℕ} (a : ℤ) (Q : ℝ) {ps : List ℕ} {Y : ℝ}
    (hs : PrimeSegment ps) (hp : Marks3.Parent H ps Y d) :
    (residueAnnularAt 1 H Q (residue (1-a)) d).card = (Marks3.annular a H Q d).card :=
  card_residueAnnularAt_parent hs hp (coherent_residue 1 a)

/-! ### Composite parent lanes (the form used by the physical column estimates) -/

/-- The literal double filter: one congruence modulo the parent, then the two
prime filters. The finite windows and filters are written out so this theorem
can also be used by reduction, without importing any sieve estimates. -/
def laneAnnularAt (u H : ℕ) (Q : ℝ) (rd : ℕ) (r : ℕ → ℕ) (d : ℕ) : Finset ℕ :=
  let primes (x : ℝ) := ⌊x⌋₊.primesLE
  let F := primes ((2*Q)^(1/3 : ℝ))
  let E := primes (Q^(2/5 : ℝ)) \ primes (Q^(3/8 : ℝ))
  ((Ico u (u+H)).filter (fun n => n ≡ rd [MOD d])).filter
    (fun n => (∀ p ∈ F, ¬ n ≡ r p [MOD p]) ∧ ∃ p ∈ E, n ≡ r p [MOD p])

private theorem mem_floor_primes {x : ℝ} {p : ℕ} :
    p ∈ ⌊x⌋₊.primesLE ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [Nat.mem_primesLE]
  exact ⟨fun ⟨hx,hp⟩ => ⟨hp,(Nat.le_floor_iff' hp.ne_zero).mp hx⟩,
    fun ⟨hp,hx⟩ => ⟨Nat.le_floor hx,hp⟩⟩

theorem mem_laneAnnularAt {u H d rd n : ℕ} {Q : ℝ} {r : ℕ → ℕ} :
    n ∈ laneAnnularAt u H Q rd r d ↔
      (u ≤ n ∧ n < u+H) ∧ n ≡ rd [MOD d] ∧ AnnularMask Q r n := by
  simp only [laneAnnularAt,mem_filter,mem_Ico,mem_sdiff,mem_floor_primes,AnnularMask,Hit]
  grind

/-- Factoring the composite lane into prime hits costs nothing on a squarefree
parent. This equivalence works for *arbitrary* labels and any compatible parent
representative, before assigning any signed translate to those labels. -/
theorem laneAnnularAt_eq {u H d rd : ℕ} {Q : ℝ} {r : ℕ → ℕ} (hd : Squarefree d)
    (fit : ∀ p : ℕ, p.Prime → p ∣ d → rd ≡ r p [MOD p]) :
    laneAnnularAt u H Q rd r d = residueAnnularAt u H Q r d := by
  ext n
  rw [mem_laneAnnularAt, mem_residueAnnularAt]
  apply and_congr_right fun _ => and_congr_left fun _ => ?_
  refine ⟨fun h p hp hpd => (h.of_dvd hpd).trans (fit p hp hpd), fun h => ?_⟩
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd, ← prime_tests_iff hd]
  intro p hp hpd
  exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp ((h p hp hpd).trans (fit p hp hpd).symm))

/-- A canonical label at a composite modulus projects to its canonical prime labels. -/
theorem residue_of_dvd {p d : ℕ} (z : ℤ) (hp : 0 < p) (hd : 0 < d) (hpd : p ∣ d) :
    residue z d ≡ residue z p [MOD p] :=
  (modEq_residue_iff z hp).mpr (hpd.trans ((modEq_residue_iff z hd).mp Nat.ModEq.rfl))

/-- The physical-column count in natural coordinates with the literal canonical
parent and prime labels. -/
theorem card_canonical_lane {u H d : ℕ} (a : ℤ) (Q : ℝ) {ps : List ℕ} {Y : ℝ}
    (hs : PrimeSegment ps) (hp : Marks3.Parent H ps Y d) :
    (laneAnnularAt u H Q (residue ((u : ℤ)-a) d) (residue ((u : ℤ)-a)) d).card =
      (Marks3.annular a H Q d).card := by
  have hd := parent_squarefree hs hp
  rw [laneAnnularAt_eq hd (fun _ hq => residue_of_dvd _ hq.pos hd.ne_zero.bot_lt)]
  exact card_residueAnnularAt_eq hd (coherent_residue u a)

end
end Erdos970.Label3
