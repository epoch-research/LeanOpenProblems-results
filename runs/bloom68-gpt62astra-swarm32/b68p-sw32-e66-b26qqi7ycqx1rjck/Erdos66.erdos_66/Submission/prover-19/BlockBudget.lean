import Submission.BlockMass12
import Submission.WindowBudget

/-! # Realizing entropy budgets on the dyadic block chart -/

namespace Erdos66.Roll.BlockBudget

open Finset Mass Budget

variable {g st b : ℕ → ℕ}

private lemma start_strict (s : Mass.Schedule g st b) : StrictMono st :=
  strictMono_nat_of_lt_succ fun i => s.st_succ i ▸ Nat.lt_add_of_pos_right (s.g_pos i)

/-- The interval-to-lookup axiom in the schedule implies the converse automatically. -/
theorem in_block (s : Mass.Schedule g st b) (j : ℕ) : st (b j) ≤ j ∧ j < st (b j+1) := by
  have hstrict := start_strict s
  induction j with
  | zero =>
    have hlo : st 0 ≤ 0 := s.st_zero.le
    have hhi : 0 < st (0+1) := by simpa only [s.st_zero] using hstrict (Nat.lt_succ_self 0)
    rw [s.block_eq hlo hhi]; exact ⟨hlo,hhi⟩
  | succ j hj =>
    by_cases h : j+1 < st (b j+1)
    · have hlo := hj.1.trans (Nat.le_succ j)
      rw [s.block_eq hlo h]; exact ⟨hlo,h⟩
    · have e : j+1 = st (b j+1) := by omega
      have hhi := hstrict (Nat.lt_succ_self (b j+1))
      have hlo := e.ge
      rw [s.block_eq hlo (e ▸ hhi : j+1 < st (b j+1+1))]
      exact ⟨hlo, e ▸ hhi⟩

theorem block_mono (s : Mass.Schedule g st b) : Monotone b := by
  intro i j hij
  by_contra! h
  exact ((in_block s j).2.not_ge <|
    ((start_strict s).monotone h).trans ((in_block s i).1.trans hij))

theorem level_step (s : Mass.Schedule g st b) (i : ℕ) : g (b (i+1)) ≤ g (b i)+1 := by
  have hbi : b (i+1) ≤ b i+1 := by
    by_contra! h
    have hu : i+1 < st (b (i+1)) := calc
      _ ≤ st (b i+1) := (in_block s i).2
      _ < _ := start_strict s h
    exact hu.not_ge (in_block s _).1
  exact (s.g_mono hbi).trans (s.g_step _)

private lemma gap (s : Mass.Schedule g st b) (u t : ℕ) (hu : u ≤ t) :
    st (t+1) ≤ st u + (t+1-u)*g t := by
  suffices h : ∀ d : ℕ, u+d ≤ t+1 → st (u+d) ≤ st u + d*g t by
    specialize h (t+1-u); simpa [Nat.add_sub_cancel' (hu.trans (Nat.le_succ t))] using h (by omega)
  intro d; induction d with
  | zero => simp
  | succ d ih =>
    intro hd
    have hp := ih (by omega)
    rw [← Nat.add_assoc, s.st_succ, Nat.succ_mul]
    have := s.g_mono (show u+d ≤ t by omega)
    omega

/-- Any family of slots from the `g_t`-block lookback through the current block
has order at most `(g_t+1)g_t`, without any length assumption at startup. -/
theorem card_span (s : Mass.Schedule g st b) (I : Finset ℕ) (i : ℕ)
    (hlo : ∀ j ∈ I, st (b i-g (b i)) ≤ j) (hhi : ∀ j ∈ I, j ≤ i) :
    I.card ≤ (g (b i)+1)*g (b i) := by
  let t := b i
  let u := t-g t
  have hsub : I ⊆ Ico (st u) (st (t+1)) := fun j hj => mem_Ico.mpr
    ⟨hlo j hj, (hhi j hj).trans_lt (in_block s i).2⟩
  have hc := card_le_card hsub
  simp only [Nat.card_Ico] at hc
  have hu : u≤t := Nat.sub_le ..
  have hg := gap s u t hu
  have hd : t+1-u ≤ g t+1 := by dsimp [u]; omega
  calc I.card ≤ st (t+1)-st u := hc
       _ ≤ (t+1-u)*g t := by omega
       _ ≤ _ := Nat.mul_le_mul_right _ hd

/-- Both stages `i=k-1,k` can be accessed at the same entropy scale. The
last slot of a preceding block only costs one extra unit of level drift. -/
theorem near_geometry (s : Mass.Schedule g st b) (slow : ∀ t, g t ≤ g (t-g t)+1)
    (I : Finset ℕ) {i k : ℕ} (hik : i ≤ k) (hki : k ≤ i+1)
    (hlo : ∀ j ∈ I, st (b i - g (b i)) ≤ j) (hhi : ∀ j ∈ I, j ≤ i) :
    I.card ≤ (g (b k)+1)*g (b k) ∧
    (∀ j ∈ I, g (b k) ≤ g (b j)+2) ∧ (∀ j ∈ I, b j ≤ b k) := by
  have bm := block_mono s
  have gbi := s.g_mono (bm hik)
  have gstep := (s.g_mono (bm hki)).trans (level_step s i)
  refine ⟨(card_span s I i hlo hhi).trans (by gcongr), ?_,
    fun j hj => bm ((hhi j hj).trans hik)⟩
  intro j hj
  have hlow : b i-g (b i) ≤ b j := by
    by_contra! hh
    have hlt := lt_of_lt_of_le (in_block s j).2 ((start_strict s).monotone hh)
    exact hlt.not_ge (hlo j hj)
  have := s.g_mono hlow
  have := slow (b i)
  omega

/-- The clamped cutoff `min (start of the delayed block) hi` works: when it
lies to the right of `hi`, the active window is just empty. -/
theorem active_lag_lower (c : Chart) {f : ℕ → ℕ} {i j : ℕ}
    (h : min (f i) (c.hi i) ≤ c.lo i) (hj : j ∈ c.active i) : f i ≤ j := by
  have hh := mem_Ico.mp hj
  omega

/-- Log budgets on every subfamily of an active window of an adjacent stage. -/
theorem active_sums (c : Chart) (s : Mass.Schedule g st b)
    (slow : ∀ t, g t ≤ g (t-g t)+1)
    {D Kcap guard : ℕ → ℕ} {err : ℕ → ℝ} {tile : ℕ → Tile} {A : ℝ}
    (hA : 0 ≤ A) (hD : Monotone D) (hd : ∀ r, (r+1)*r ≤ D r)
    (hsupply : ∀ j, SuppliedAt D Kcap guard err (g (b j)) (Mass.w A (b j)) (tile j))
    {i k : ℕ} (hik : i ≤ k) (hki : k ≤ i+1)
    (hlag : min (st (b i - g (b i))) (c.hi i) ≤ c.lo i)
    (I : Finset ℕ) (hI : I ⊆ c.active i) :
    (∑ j ∈ I, Real.log (tile j).labelCost) ≤ Mass.w A (b k)/2 ∧
    (∑ j ∈ I, Real.log (tile j).descriptorCost) ≤ Mass.w A (b k)/(2*((g (b k):ℝ)+1)) := by
  have G := near_geometry s slow I hik hki
    (fun j hj => active_lag_lower c (f := fun i => st (b i-g (b i))) hlag (hI hj))
    (fun j hj => (mem_Ico.mp (hI hj)).2.le.trans (c.hhi i))
  apply supplied_window I hD ?_ (G.1.trans (hd _)) G.2.1 _ (fun j _ => hsupply j)
  · unfold Mass.w; positivity
  · intro j hj; unfold Mass.w
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (G.2.2 j hj)) hA

/-- The maximal structural constant on *all* earlier slots, as used by the far
slab product. This never introduces the hash palette: `cost` is an arbitrary
fixed function of the current level. -/
theorem past_power_le_root {C D value : ℕ → ℕ} (s : Mass.Schedule g st b)
    {k : ℕ} {L : ℝ} (hc : ∀ j ≤ k, value j ≤ C (g (b j)))
    (hL : (structuralDelay D C (g (b k)) : ℝ) ≤ L) :
    ((max 1 ((range (k+1)).sup value) : ℕ) : ℝ)^(D (g (b k))) ≤ L^(((g (b k):ℝ)+1)⁻¹) := by
  let r := g (b k)
  have hv : max 1 ((range (k+1)).sup value) ≤ pastMax C r := by
    apply max_le (le_max_left ..)
    refine Finset.sup_le fun j hj => ?_
    have hj' : j ≤ k := by simpa [mem_range] using hj
    have hlev : g (b j) ≤ r := s.g_mono (block_mono s hj')
    exact (hc j hj').trans ((Finset.le_sup (f:=C) (mem_range.mpr (Nat.lt_succ_of_le hlev))).trans (le_max_right ..))
  have hpow := pow_le_pow_left' hv (D r*(r+1))
  have hL₀ : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) hL₀ (by positivity)).2
  change _^((r:ℝ)+1) ≤ L
  rw [← Nat.cast_add_one (R:=ℝ), Real.rpow_natCast, ← pow_mul]
  apply le_trans _ hL
  exact_mod_cast hpow

end Erdos66.Roll.BlockBudget
