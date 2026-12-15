import Submission.Periodic

/-! # Strict divisor-interval crossings for Erdős 647

If the answer is negative then one can walk forever, at each step moving
strictly to the right by less than `τ(m) - 2`. Conversely such a walk
starting at or below 24 certifies that no witness exists. A walk with an
eventually periodic set of vertices is impossible.
-/

namespace Erdos647

/-- A strict obstruction at the cut `n`, supplied by the term at `m`. -/
def Crosses (m n : ℕ) : Prop :=
  0 < m ∧ m < n ∧ n + 2 < m + m.divisors.card

theorem not_fits_iff_crossing {n : ℕ} : ¬Fits n ↔ ∃ m, Crosses m n := by
  constructor
  · intro h
    unfold Fits at h
    push Not at h
    obtain ⟨k,hk,hkn,ht⟩ := h
    exact ⟨n-k, by unfold Crosses; omega⟩
  · rintro ⟨m,hm,hmn,ht⟩ h
    have hh := h (n-m) (by omega) (by omega)
    rw [Nat.sub_sub_self hmn.le] at hh
    omega

/-- An infinite path whose successive vertices strictly cross one another. -/
def CrossingPath (f : ℕ → ℕ) : Prop :=
  f 0 ≤ 24 ∧ ∀ i, Crosses (f i) (f (i+1))

namespace CrossingPath

variable {f : ℕ → ℕ}

theorem mono (h : CrossingPath f) : StrictMono f :=
  strictMono_nat_of_lt_succ fun i ↦ (h.2 i).2.1

theorem no_fit (h : CrossingPath f) {n : ℕ} (hn : 24 < n) : ¬Fits n := by
  have hex : ∃ j, n ≤ f j := ⟨n,h.mono.id_le n⟩
  have hu := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, f i < n :=
    fun _ hi ↦ lt_of_not_ge (Nat.find_min hex hi)
  cases hfind : Nat.find hex with
  | zero => rw [hfind] at hu; exact ((h.1.trans_lt hn).not_ge hu).elim
  | succ i =>
    have hi := hmin i (by omega)
    rw [hfind] at hu
    obtain ⟨hpos,_,ht⟩ := h.2 i
    exact not_fits_iff_crossing.mpr ⟨f i,hpos,hi,by omega⟩

private def Records (m : ℕ) : Prop :=
  26 < m + m.divisors.card ∧
  ∀ a, 0 < a → a ≤ m → a + a.divisors.card ≤ m + m.divisors.card

private theorem record_at (h : ∀ n > 24, ¬Fits n) (n : ℕ) (hn : 24 < n) :
    ∃ m, Records m ∧ Crosses m n := by
  obtain ⟨a,ha,han,hreach⟩ := not_fits_iff_crossing.mp (h n hn)
  have hmem : a ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨ha,han⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Ico 1 n)
    (fun x ↦ x + x.divisors.card) ⟨a,hmem⟩
  obtain ⟨hm1,hmn⟩ := Finset.mem_Ico.mp hm
  have ht := hreach.trans_le (hmax a hmem)
  refine ⟨m,⟨by omega,?_⟩,hm1,hmn,ht⟩
  exact fun x hx hxm ↦ hmax x (Finset.mem_Ico.mpr ⟨hx,hxm.trans_lt hmn⟩)

/-- Follow vertices with ever increasing record values of `m + τ(m)`. -/
theorem exists_of_failure (h : ∀ n > 24, ¬Fits n) : ∃ f, CrossingPath f := by
  have hs : ∀ x : {m // Records m}, ∃ y : {m // Records m}, Crosses x.val y.val := by
    rintro ⟨m,hm,hmax⟩
    obtain ⟨y,hy,hyp,hlt,hr⟩ := record_at h (m + m.divisors.card - 2) (by omega)
    have hmy : m < y := by
      by_contra! hle
      have ht := hmax y hyp hle
      omega
    have hpos : 0 < m := by
      by_contra! h0
      rw [show m = 0 by omega] at hm
      simp at hm
    exact ⟨⟨y,hy⟩,hpos,hmy,by dsimp; omega⟩
  choose step hstep using hs
  obtain ⟨m,hm,_,hlt,_⟩ := record_at h 25 (by decide)
  let g : ℕ → {m // Records m} := Nat.rec ⟨m,hm⟩ fun _ x ↦ step x
  exact ⟨fun i ↦ (g i).val,by change m ≤ 24; omega,fun i ↦ hstep (g i)⟩

open ArithmeticFunction.sigma

/-- Global equivalence with the negative answer, independent of either original proof. -/
theorem characterization :
    (¬∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔ ∃ f, CrossingPath f := by
  constructor
  · exact fun h ↦ exists_of_failure fun n hn hf ↦ h ⟨n,hn,(fits_iff (by omega)).mp hf⟩
  · rintro ⟨f,hf⟩ ⟨n,hn,h⟩
    exact hf.no_fit hn ((fits_iff (by omega : 0 < n)).mpr h)

/-- Eventual membership in the set of vertices depends only on a fixed residue. -/
def PeriodicRange (f : ℕ → ℕ) : Prop :=
  ∃ q > 0, ∃ N, ∀ a b : ℕ, N ≤ a → N ≤ b → a ≡ b [MOD q] →
    (a ∈ Set.range f ↔ b ∈ Set.range f)

/-- A periodic path would have a last occupied residue `-s` before a multiple
of its period. At a large prime `p ≡ -1` the vertex `s*p` cannot cross that gap. -/
theorem not_periodic (h : CrossingPath f) : ¬PeriodicRange f := by
  classical
  rintro ⟨q,hq,N,per⟩
  have hex : ∃ s, 0 < s ∧ ∃ i, N ≤ f i ∧ q ∣ f i + s := by
    refine ⟨(f N+1)*q-f N,?_,N,h.mono.id_le N,?_⟩
    · exact Nat.sub_pos_of_lt (by nlinarith)
    rw [Nat.add_sub_of_le (by nlinarith : f N ≤ (f N+1)*q)]
    exact dvd_mul_left _ _
  let s := Nat.find hex
  obtain ⟨hs,i,hi,hdiv⟩ : 0 < s ∧ ∃ i, N ≤ f i ∧ q ∣ f i + s := Nat.find_spec hex
  have hc : (q-1).Coprime q := (Nat.coprime_self_sub_left hq).mpr (by simp)
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (s+N) hq.ne' hc
  have hpq : q ∣ p+1 := (hmod.add_right 1).dvd_iff (dvd_refl _) |>.mpr (by
    rw [Nat.sub_add_cancel hq])
  have hd : q ∣ s*p+s := by
    rw [← mul_add_one]
    exact dvd_mul_of_dvd_right hpq _
  have he : f i ≡ s*p [MOD q] := Nat.ModEq.add_right_cancel' s
    ((Nat.modEq_zero_iff_dvd.mpr hdiv).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
  have hN : N ≤ s*p := by nlinarith
  obtain ⟨j,hj⟩ := (per (f i) (s*p) hi hN he).mp ⟨i,rfl⟩
  have hcross := h.2 j
  rw [hj] at hcross
  obtain ⟨_,hnext,hreach⟩ := hcross
  have hcop : s.Coprime p := (hpr.coprime_iff_not_dvd.mpr fun hdv ↦
    (show s < p by omega).not_ge (Nat.le_of_dvd hs hdv)).symm
  have ht : p.divisors.card = 2 := by
    simpa using congrArg Finset.card (Nat.divisors_prime_pow hpr 1)
  rw [hcop.card_divisors_mul,ht] at hreach
  have hbound := twice_tau_le hs
  have hlt : f (j+1) < s*p+s := by omega
  apply Nat.find_min hex (show s*p+s-f (j+1) < s by omega)
  refine ⟨by omega,j+1,by omega,?_⟩
  rwa [Nat.add_sub_of_le hlt.le]

end CrossingPath
end Erdos647
