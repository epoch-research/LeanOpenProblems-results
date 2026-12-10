import Submission.Wire

/-! # Mixing by reverse adjacent averages

A round trip of depth `n` from pair `j` visits pair `j+n` and returns to `j`.
If all densities are at most `M`, at least a fraction `4⁻ⁿ` of the deficit
`M - den L (j+n+1)` reaches wire `j`. Thus a reachable state near the
infimum of the density on wire `0` must already have small oscillation.
-/

namespace ErdosWire

private structure MixState (D : ℕ) (L : List ℕ) : Prop where
  path : Path L
  fits : Fits L D
  nonneg : ∀ i, 0 ≤ den L i
  anti : Antitone (den L)
  total : ∑ i ∈ Finset.range D, den L i = 1

private theorem mix_anti_step {L : List ℕ} (h : Antitone (den L)) (j : ℕ) :
    Antitone (den (j :: L)) := by
  intro a b hab
  rw [den_cons j L b, den_cons j L a]
  split <;> split
  · exact le_rfl
  · linarith [h (show a ≤ j by omega), h (Nat.le_succ j)]
  · linarith [h (show j+1 ≤ b by omega), h (Nat.le_succ j)]
  · exact h hab

private theorem mix_sum_step {L : List ℕ} {D j : ℕ} (hj : j+1 < D) :
    ∑ i ∈ Finset.range D, den (j :: L) i = ∑ i ∈ Finset.range D, den L i := by
  let d := (den L j - den L (j+1))/2
  have update (i : ℕ) : den (j :: L) i = den L i +
      ((if i = j+1 then d else 0) - (if i = j then d else 0)) := by
    by_cases h : i = j
    · subst i; simp [den_cons, d]; ring
    by_cases h' : i = j+1
    · subst i; simp [den_cons, d]; ring
    · simp [den_cons, h, h']
  simp_rw [update]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hj, show j < D by omega]

private theorem mix_step {D j k : ℕ} {T : List ℕ} (s : MixState D (k :: T))
    (hadj : Adj j k) (hj : j+1 < D) : MixState D (j :: k :: T) := by
  refine ⟨⟨hadj, s.path⟩, ?_, ?_, mix_anti_step s.anti j, (mix_sum_step hj).trans s.total⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hj
    · exact s.fits i hi
  · intro i
    rw [den_cons]; split
    · exact div_nonneg (add_nonneg (s.nonneg _) (s.nonneg _)) (by norm_num)
    · exact s.nonneg i

private theorem mix_upper_step {L : List ℕ} {M : ℝ} (hM : ∀ i, den L i ≤ M) (j i : ℕ) :
    den (j :: L) i ≤ M := by
  rw [den_cons]; split
  · linarith [hM j, hM (j+1)]
  · exact hM i

private theorem mix_pair (j : ℕ) (L : List ℕ) : den (j :: L) j = den (j :: L) (j+1) := by
  simp [den_cons]

/-- A step retains at least half of any given wire's deficit below `M`. -/
private theorem mix_deficit_step {L : List ℕ} {M : ℝ} (hM : ∀ i, den L i ≤ M) (j i : ℕ) :
    M - den L i ≤ 2 * (M - den (j :: L) i) := by
  rw [den_cons]; split
  · next h => rcases h with h | h <;> subst i <;> linarith [hM j, hM (j+1)]
  · linarith [hM i]

/-- Travel from pair `j` up to pair `j+n` and back. The nested round trip is
bracketed by one step out and one step back, each costing at most a factor 2
in the deficit estimate. -/
private theorem mix_trip (n j : ℕ) {D : ℕ} {T : List ℕ} {M : ℝ}
    (s : MixState D (j :: T)) (hM : ∀ i, den (j :: T) i ≤ M) (hfit : j+n+1 < D) :
    ∃ pre U : List ℕ, pre ++ (j :: T) = j :: U ∧ MixState D (j :: U) ∧
      (∀ i, den (j :: U) i ≤ M) ∧
      M - den (j :: T) (j+n+1) ≤ (4:ℝ)^n * (M - den (j :: U) j) := by
  induction n generalizing j T with
  | zero =>
    refine ⟨[], T, rfl, s, hM, ?_⟩
    simp [mix_pair j T]
  | succ n ih =>
    have sout := mix_step s (show Adj (j+1) j from Or.inr rfl) (by omega)
    obtain ⟨pre, U, heq, sin, hin, htrip⟩ :=
      ih (j+1) sout (mix_upper_step hM (j+1)) (by omega)
    have sback := mix_step sin (show Adj j (j+1) from Or.inl rfl) (by omega)
    refine ⟨j :: (pre ++ [j+1]), (j+1) :: U, ?_, sback, mix_upper_step hin j, ?_⟩
    · simp [List.append_assoc, heq]
    · have hfront := mix_deficit_step hM (j+1) (j+1+n+1)
      have hback := mix_deficit_step hin j (j+1)
      rw [← mix_pair j _] at hback
      rw [show j+(n+1)+1 = j+1+n+1 by omega, pow_succ]
      linarith only [hfront, htrip,
        mul_le_mul_of_nonneg_left hback (show 0 ≤ (4:ℝ)^n by positivity)]

/-- The mean lies between the two endpoints of a decreasing probability vector. -/
private theorem mix_of_span {D : ℕ} {L : List ℕ} {ε : ℝ} (hD : 0 < D) (s : MixState D L)
    (hspan : den L 0 - den L (D-1) < ε) : ∀ i < D, |den L i - 1/(D:ℝ)| < ε := by
  have hpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have hhi (i : ℕ) : den L i ≤ den L 0 := s.anti (Nat.zero_le i)
  have hlo (i : ℕ) (hi : i < D) : den L (D-1) ≤ den L i := s.anti (by omega)
  have hmax : 1/(D:ℝ) ≤ den L 0 := by
    apply (div_le_iff₀ hpos).mpr
    calc
      1 = ∑ i ∈ Finset.range D, den L i := s.total.symm
      _ ≤ ∑ _i ∈ Finset.range D, den L 0 := Finset.sum_le_sum fun i _ => hhi i
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  have hmin : den L (D-1) ≤ 1/(D:ℝ) := by
    apply (le_div_iff₀ hpos).mpr
    calc
      _ = ∑ _i ∈ Finset.range D, den L (D-1) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.range D, den L i := Finset.sum_le_sum fun i hi => hlo i (Finset.mem_range.mp hi)
      _ = 1 := s.total
  intro i hi
  rw [abs_lt]
  constructor <;> linarith [hhi i, hlo i hi]

/-- Extend a reverse averaging path by a finite prefix, returning to operation `0`
with all `D` wire densities within `ε` of the uniform density. -/
theorem mix {D : ℕ} (hD : 3 ≤ D) (T : List ℕ) (hp : Path (0::T)) (hf : Fits (0::T) D)
    (hn : ∀ i, 0 ≤ den (0::T) i) (ha : Antitone (den (0::T)))
    (hs : ∑ i ∈ Finset.range D, den (0::T) i = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ pre T' : List ℕ, pre ++ (0::T) = 0::T' ∧ Path (0::T') ∧ Fits (0::T') D ∧
      ∀ i < D, |den (0::T') i - 1/(D:ℝ)| < ε := by
  let S : Set ℝ := {x | ∃ pre U : List ℕ, pre ++ (0::T) = 0::U ∧
    MixState D (0::U) ∧ den (0::U) 0 = x}
  have hne : S.Nonempty := ⟨_, [], T, rfl, ⟨hp, hf, hn, ha, hs⟩, rfl⟩
  have hbb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨_, U, _, s, rfl⟩
    exact s.nonneg 0
  let n := D-2
  have hidx : 0+n+1 = D-1 := by dsimp [n]; omega
  have hc : 0 < (4:ℝ)^n := by positivity
  obtain ⟨_, ⟨pre, U, heq, s, rfl⟩, hx⟩ := Real.lt_sInf_add_pos hne (div_pos hε hc)
  have hM (i : ℕ) : den (0::U) i ≤ den (0::U) 0 := s.anti (Nat.zero_le i)
  obtain ⟨q, V, hq, sV, _, htrip⟩ := mix_trip n 0 s hM (by omega)
  have hmem : den (0::V) 0 ∈ S := by
    refine ⟨q ++ pre, V, ?_, sV, rfl⟩
    rw [List.append_assoc, heq, hq]
  have hdrop : den (0::U) 0 - den (0::V) 0 < ε / (4:ℝ)^n := by
    linarith only [hx, csInf_le hbb hmem]
  rw [hidx] at htrip
  have hspan := htrip.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hc).mp hdrop)
  exact ⟨pre, U, heq, s.path, s.fits, mix_of_span (by omega) s hspan⟩

end ErdosWire
