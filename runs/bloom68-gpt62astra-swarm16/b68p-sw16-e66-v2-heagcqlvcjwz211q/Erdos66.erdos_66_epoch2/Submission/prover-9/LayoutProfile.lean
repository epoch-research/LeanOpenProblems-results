import Submission.ProfileEntropy

/-!
# Common cores and scalar ports for eligible raw eras

The operands need not use the same era, mask, or low and high cut. The core is
the intersection of all the windows eligible in a slab. It can be chosen without
any monotonicity assumptions on the cuts.
-/

namespace Erdos66.LayoutProfile
open Finset Window Layer TagPort DigitProfile NearProfile ProfileEntropy Carry
noncomputable section

/-- In a prime-square chunk, each old scalar digit supplies exactly one port. -/
def port (S : Layout) (D : ℕ → Family) (j : ℕ) : Port :=
  ⟨S.radix.period (j/2) * (D (j/2)).p^(j%2), (D (j/2)).p,
    Nat.mul_pos (S.radix.width_pos ..) (Nat.pow_pos (by have := (D (j/2)).hp; omega)),
    by have := (D (j/2)).hp; omega⟩

def oldTag (S : Layout) (D : ℕ → Family) (v : Raw) (j : ℕ) : Fin (D j).t :=
  (D j).tag ((v.low/(S.radix.period (j/2)*(D (j/2)).p^(j%2)))%(D (j/2)).p)

lemma tag_eq (S : Layout) (D : ℕ → Family) (v : Raw) (j : ℕ) :
    (port S D j).tag (D j).t v.low = oldTag S D v j := rfl

lemma port_dvd (S : Layout) (D : ℕ → Family) (hbase : ∀j, S.radix.base j=(D j).p^2) {i j : ℕ} (h : j / 2 < i) :
    (port S D j).place * (port S D j).rad ∣ S.radix.period i := by
  apply dvd_trans ?_ (S.radix.period_dvd (Nat.succ_le_of_lt h))
  rcases Nat.mod_two_eq_zero_or_one j with h|h
  · refine ⟨(D (j/2)).p,?_⟩
    simp [port,S.radix.period_succ,hbase,h,pow_two,Nat.mul_assoc]
  · simp [port,S.radix.period_succ,hbase,h,pow_two,Nat.mul_assoc]

def lower (S : Layout) (E : Finset ℕ) : ℕ := E.sup S.lo

def upper (S : Layout) (E : Finset ℕ) : ℕ :=
  if h : E.Nonempty then E.inf' h (fun i ↦ S.lo i+S.len i) else 0

lemma lo_le_lower (S : Layout) {E : Finset ℕ} {i : ℕ} (hi : i∈E) : S.lo i ≤ lower S E := le_sup hi

lemma upper_le_hi (S : Layout) {E : Finset ℕ} {i : ℕ} (hi : i∈E) : upper S E ≤ S.lo i+S.len i := by
  rw [upper,dif_pos ⟨i,hi⟩]; exact inf'_le _ hi

/-- Geometric and palette budgets can be checked on the original era windows.
Comparing *logarithms* of the cuts also proves they have nonnegative intersection. -/
lemma budget (S : Layout) (D : ℕ → Family) (E : Finset ℕ) (hE : E.Nonempty) (M : ℕ)
    (a β δ : ℝ) (hab : a ≤ 1-β) (hδ : 0≤δ) (htot : 0≤a+β+δ)
    (hvisible : ∀ i ∈ E, S.radix.period i ≤ M)
    (hlo : ∀ i ∈ E, Real.log (S.L i) ≤ a * Real.log M)
    (hhi : ∀ i ∈ E, (1-β)*Real.log M ≤ Real.log (S.U i))
    (hcharge : ∀ i ∈ E, ∀ j, S.lo i ≤ j → j<S.lo i+S.len i →
      64*((D j).t:ℝ)*Real.log (((D j).K:ℝ)^2+1) ≤ δ*Real.log (S.radix.base j)) :
    Budget S.radix D (lower S E) (upper S E) M a β δ := by
  obtain ⟨i,hi,he⟩ := E.exists_mem_eq_sup hE S.lo
  obtain ⟨i',hi',he'⟩ := exists_mem_eq_inf' hE (fun i ↦ S.lo i+S.len i)
  change lower S E = _ at he
  change E.inf' _ _ = S.lo i'+S.len i' at he'
  have hU : upper S E = S.lo i'+S.len i' := by simpa only [upper,dif_pos hE] using he'
  refine ⟨?_, ?_, hδ, htot, he ▸ hlo i hi, hU ▸ hhi i' hi', ?_⟩
  · rw [he,hU,← (S.radix.period_strictMono S.big).le_iff_le]
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr (S.radix.width_pos ..)) (Nat.cast_pos.mpr (S.radix.width_pos ..))).mp
    exact (hlo i hi).trans ((mul_le_mul_of_nonneg_right hab (Real.log_natCast_nonneg M)).trans (hhi i' hi'))
  · rw [hU]
    exact (S.radix.period_mono (S.ends_le i')).trans (hvisible i' hi')
  · exact fun j hj hj' ↦ hcharge i hi j ((lo_le_lower S hi).trans hj) (hj'.trans_le (upper_le_hi S hi))

/-- A valid colored table with arbitrary exterior, for an era eligible on the slab. -/
lemma fits (S : Layout) (D : ℕ → Family) (hbase : ∀j, S.radix.base j=(D j).p^2) (E : Finset ℕ) (J : ℕ)
    (v : Raw) (hv : S.valid v) (hev : v.era∈E) (hvJ : v.era ≤ J) (hage : J/2 < S.lo v.era)
    (T : Raw → Table S.radix) (hT : ∀ j, S.lo v.era ≤ j → j<S.lo v.era+S.len v.era →
       ∃ k, (T v).digits j = (D j).cell (oldTag S D v j) k) :
    Fits D (port S D) S.lo S.len T (lower S E) (upper S E) v := by
  refine ⟨hv.1,lo_le_lower S hev,upper_le_hi S hev,?_,?_⟩
  · intro j hj hj'
    apply port_dvd S D hbase
    have hle := (upper_le_hi S hev).trans ((S.ends_le v.era).trans hvJ)
    omega
  · exact fun j hj hj' ↦ hT j ((lo_le_lower S hev).trans hj) (hj'.trans_le (upper_le_hi S hev))

/-- Separate copies of the context allow the two operand palettes to differ even if
one wants to query a fake independent copy of a diagonal. -/
lemma two_sides {b : Radix} (D : ℕ → Family) (P : ℕ → Port) (lo len : ℕ → ℕ)
    (A B : Table b) (err rare : ℕ → ℝ) (v w : Raw) (L U M n m : ℕ)
    (hLU : L≤U) (hn : n≤M) (hm : m≤M) (hbase : ∀ j, L≤j → j<U → b.base j=(D j).p^2)
    (hg : ∀ j, L≤j → j<U → (D j).Good (err j) (rare j))
    (hv : Fits D P lo len (fun _ ↦ A) L U v) (hw : Fits D P lo len (fun _ ↦ B) L U w)
    (hc : signature b D P L U M n = signature b D P L U M m) :
    kernel 1 (A.fiber (lo v.era) (len v.era) v.low v.top) (B.fiber (lo w.era) (len w.era) w.low w.top) n 0 0 =
    kernel 1 (A.fiber (lo v.era) (len v.era) v.low v.top) (B.fiber (lo w.era) (len w.era) w.low w.top) m 0 0 := by
  -- Give two temporary endpoint labels to the two rows; the selected windows do not change.
  let v' : Raw := ⟨0,v.low,v.top⟩
  let w' : Raw := ⟨1,w.low,w.top⟩
  let lo' := fun i : ℕ ↦ if i=0 then lo v.era else lo w.era
  let len' := fun i : ℕ ↦ if i=0 then len v.era else len w.era
  let tab := fun s : Raw ↦ if s.era=0 then A else B
  have hv' : Fits D P lo' len' tab L U v' := ⟨hv.1,hv.2,hv.3,hv.4,hv.5⟩
  have hw' : Fits D P lo' len' tab L U w' := ⟨hw.1,hw.2,hw.3,hw.4,hw.5⟩
  exact weight_eq D P lo' len' tab err rare v' w' L U M n m hLU hn hm hbase hg hv' hw' hc

/-- A summary also preserves any complementary residue class at a smaller low cut. -/
lemma same_residue (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U M : ℕ) {n m i : ℕ} (hi : i ≤ L)
    (hn : n≤M) (hm : m≤M) (hc : signature b D P L U M n = signature b D P L U M m) :
    n%b.period i = m%b.period i := by
  have h := congrArg (fun x : ℕ ↦ x%b.period i) ((signature_iff b D P L U M hn hm).mp hc).1
  simpa only [Nat.mod_mod_of_dvd _ (b.period_dvd hi)] using h

end
end Erdos66.LayoutProfile
