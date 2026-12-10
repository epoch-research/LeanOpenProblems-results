import Submission.Proof.BufferReady
import Submission.Proof.BufferInterior
import Submission.Proof.BufferBoundarySum

/-! # The finite buffered comparison with true leaf income

The truncation `n` only limits which of the nonnegative leaf payments are
retained. The gap estimate itself has **no** truncation, since its proof is
by strong induction on the actual prime pool. All locations are inherited.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

def activeRows (T V : ℝ) (P : Finset ℕ) : Finset ℕ := P.filter (⌊T^(1/V)⌋₊ < ·)

def terminalPart (j : ℕ) (h T V s : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (activeRows T V P).filter (· ∈ lastRows T V s (radius j h))

def continuingPart (j : ℕ) (h T V s : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (activeRows T V P).filter (· ∉ lastRows T V s (radius j h))

/-- Income at terminal edges of depth at most `n`. Nothing is charged at a
short bottom. In particular neither bottoms nor high seeds create payments. -/
def harvest (j : ℕ) (h V Y : ℝ) : ℕ → ℝ → ℝ → ℝ → Finset ℕ → ℕ → ℤ → ℕ → ℝ
  | 0, _, _, _, _, _, _, _ => 0
  | n+1, σ, T, s, P, d, a, m =>
    if Y ≤ log T then
      (∑ p ∈ terminalPart j h T V s P, income (-σ) T p d a m) +
        ∑ p ∈ continuingPart j h T V s P,
          harvest j h V Y n (-σ) (T/p) (childParam T p) (Nat.primesBelow p) (d*p) a m
    else 0

theorem harvest_nonneg (j : ℕ) (h V Y : ℝ) (n : ℕ) : ∀ σ T s P d a m,
    0 ≤ harvest j h V Y n σ T s P d a m := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro σ T s P d a m
    rw [harvest]; split_ifs
    · exact add_nonneg (sum_nonneg fun _ _ => income_nonneg ..) (sum_nonneg fun _ _ => ih ..)
    · rfl

def descentConst (j : ℕ) : ℝ := 10000*(1+leafConst j)

theorem one_le_descentConst (j : ℕ) : 1 ≤ descentConst j := by
  unfold descentConst; linarith only [leafConst_pos j]

private theorem filter_strict_eq {z : ℝ} {P : Finset ℕ} (h : PrefixAt z P) {p : ℕ} (hp : p ∈ P) :
    P.filter (· < p) = Nat.primesBelow p := by
  have hpz := Nat.le_of_mem_primesLE (h.2 hp)
  ext q
  rw [mem_filter, Nat.mem_primesBelow]
  exact ⟨fun ⟨hq,hlt⟩ => ⟨hlt,Nat.prime_of_mem_primesLE (h.2 hq)⟩,
    fun ⟨hlt,hq⟩ => ⟨h.1 (Nat.mem_primesBelow.mpr ⟨hlt.trans_le hpz,hq⟩),hlt⟩⟩

private theorem sign_bound {σ x : ℝ} (h : σ = 1 ∨ σ = -1) : -σ*x ≤ |x| := by
  rcases h with rfl|rfl
  · simpa only [neg_one_mul] using neg_le_abs x
  · simpa only [neg_neg,one_mul] using le_abs_self x

/-- The error budget is independent of the root length, width, seed
parameter, and depth of the actual first-hit recursion. -/
theorem full_comparison {j : ℕ} {X V Y h : ℝ} (cert : Ready j X V Y h) (P : Finset ℕ) :
    ∀ {T s σ : ℝ}, 2 ≤ T → T ≤ X → Y/2 ≤ log T → 2 ≤ s → s ≤ V →
    buffered T s (radius j h) → PrefixAt (T^(1/s)) P → ∀ {d : ℕ}, 0 < d →
    (∀ q ∈ P, d.Coprime q) → ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T → σ = 1 ∨ σ = -1 → ∀ n : ℕ,
    -σ * gap j σ h T P d a m + harvest j h V Y n σ T s P d a m ≤ descentConst j * unit (log X) T s := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    intro T s σ hT hX hY hs hsV hb hP d hd hc a m hlen hσ n
    have habs : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hT₁ := one_lt_two.trans_le hT
    have hL := log_le_log (zero_lt_one.trans hT₁) hX
    have hhh := cert.width
    have hH : 0 ≤ radius j h := by unfold radius; positivity
    have hF : 0 ≤ secondaryUnit T := div_nonneg (zero_lt_one.trans hT₁).le (sq_nonneg _)
    have htilt := secondaryUnit_mul_wt_le_unit (s := s) hT₁ hL
    have hu := (mul_nonneg hF (wt_pos s).le).trans htilt
    have hC := one_le_descentConst j
    by_cases hw : Y ≤ log T
    · let r := ⌊T^(1/V)⌋₊
      let R := activeRows T V P
      let I := continuingPart j h T V s P
      let E := terminalPart j h T V s P
      let g := fun (p : ℕ) => -(-σ) * gap j (-σ) h (T/p) (Nat.primesBelow p) (d*p) a m
      let pay := fun (p : ℕ) => income (-σ) T p d a m
      let recPay := fun (p : ℕ) => harvest j h V Y n.pred (-σ) (T/p) (childParam T p) (Nat.primesBelow p) (d*p) a m
      have hpr (p) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE (hP.2 hp)
      have hsmall : P.filter (· ≤ r) ⊆ Nat.primesLE ⌊T^(1/V)⌋₊ := by
        intro q hq
        exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hq).2,hpr _ (mem_filter.mp hq).1⟩
      have hseed := cert.seed hT hX hs hsV hw hsmall hd (fun p hp => hc p (mem_filter.mp hp).1) a m hlen habs
      have hchild (p) (hp : p ∈ R) : p ∈ P := (mem_filter.mp hp).1
      have hR : R ⊆ edgeChildren T V s := by
        intro p hp
        exact mem_sdiff.mpr ⟨hP.2 (hchild p hp), fun he => ((mem_filter.mp hp).2 : r < p).not_ge
          (Nat.le_of_mem_primesLE he)⟩
      have hE : E ⊆ lastRows T V s (radius j h) := fun _ hp => (mem_filter.mp hp).2
      have geom (p) (hp : p ∈ I) := continuing_geometry hT₁ hs hsV hH (hR (mem_filter.mp hp).1) (mem_filter.mp hp).2
      have hI : I ⊆ interiorChildren T V s := fun p hp => (geom p hp).interior
      have hcop (p) (hp : p ∈ R) : ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q := by
        rw [← filter_strict_eq hP (hchild p hp)]
        exact Model.child_coprime hpr hc (hchild p hp)
      have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
      have hcpos := (zero_le_one : (0:ℝ) ≤ 1).trans hC
      have hiex : (∑ p ∈ I, (g p + recPay p)) ≤ descentConst j * ((9999/10000) * unit (log X) T s) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (interior_unit_contraction hT₁ hs hsV (cert.cutoff hT hX hw) hI ((log_pos hT₁).trans_le hL)) hcpos)
        rw [mul_sum]
        apply sum_le_sum; intro p hp
        have hpR := (mem_filter.mp hp).1
        have hpP := hchild p hpR
        have hSS : Nat.primesBelow p ⊂ P := by
          rw [← filter_strict_eq hP hpP]
          exact filter_ssubset.mpr ⟨p,hpP,lt_irrefl p⟩
        have z := geom p hp
        exact ih _ hSS z.two_le_length (z.length_le.trans hX) (z.half_log hw) z.two_le_param z.param_le
          z.buffer z.prefix (Nat.mul_pos hd z.prime.pos) (hcop p hpR) a m (Model.child_length hlen p) hσ' n.pred
      have heex : (∑ p ∈ E, (g p + pay p)) ≤ leafConst j * unit (log X) T s :=
        (last_sum_le j cert.width hT hs hsV hb (cert.room.trans hw) (cert.strip.trans hw) (hL.trans cert.order)
          hE hd (fun p hp => hcop p (mem_filter.mp hp).1) hlen hσ').trans
          (mul_le_mul_of_nonneg_left htilt (leafConst_pos j).le)
      have hid : -σ * gap j σ h T P d a m =
          -σ * gap j σ h T (P.filter (· ≤ r)) d a m + ∑ p ∈ R, g p := by
        rw [oriented_gap_buchstab j hpr hc r]
        congr 1
        exact sum_congr rfl fun p hp => by rw [filter_strict_eq hP (hchild p hp)]
      have hsplit : (∑ p ∈ E, g p) + ∑ p ∈ I, g p = ∑ p ∈ R, g p :=
        sum_filter_add_sum_filter_not R _ g
      have hharv : harvest j h V Y n σ T s P d a m ≤ (∑ p ∈ E, pay p) + ∑ p ∈ I, recPay p := by
        cases n with
        | zero => exact add_nonneg (sum_nonneg fun _ _ => income_nonneg ..) (sum_nonneg fun _ _ => harvest_nonneg ..)
        | succ n => simp only [harvest, if_pos hw]; rfl
      rw [sum_add_distrib] at heex hiex
      have cost : descentConst j * ((9999/10000) * unit (log X) T s) + leafConst j * unit (log X) T s +
          unit (log X) T s = descentConst j * unit (log X) T s := by unfold descentConst; ring
      linarith only [hid, hsplit, (sign_bound hσ).trans hseed, hiex, heex, hharv, cost]
    · have hzero : harvest j h V Y n σ T s P d a m = 0 := by cases n <;> simp [harvest,hw]
      rw [hzero,add_zero]
      have hroom : radius j h ≤ log T := by linarith only [cert.room, hY, hH]
      exact ((sign_bound hσ).trans (bottom_crude_gap j hd hlen hT habs cert.width hroom)).trans
        ((cert.bottom hT hX hs hsV (lt_of_not_ge hw).le).trans (le_mul_of_one_le_left hu hC))

end
end Erdos970.Research.Brun.Edge.Buffer
