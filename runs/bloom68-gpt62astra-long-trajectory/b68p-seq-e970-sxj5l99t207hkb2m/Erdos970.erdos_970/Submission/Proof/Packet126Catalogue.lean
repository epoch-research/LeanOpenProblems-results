import Submission.Proof.Packet126Lists
import Submission.Proof.Packet126Sample

/-! # A catalogue for one fixed, gridded group

A record is literally a grid index and `rk` pairs of bounded integers. The
first integer is the sampled numerical name, the second a fixed index digit
(zero can be used as a dummy). Neither an owner nor a coefficient function
is record data. `C` is ONE public rule; it only sees the grid index, target,
and the `r` selected name/digit pairs, never the trial or the owner. The
mandatory numerical mask is applied even to spurious records.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125
open scoped BigOperators
noncomputable section

abbrev Entry (V : ℕ) := Fin V × Fin V
abbrev Row (r V : ℕ) := Fin r → Entry V
abbrev Record (r k G V : ℕ) := Fin G × (Fin r × Fin k → Entry V)
abbrev Rule (r G V : ℕ) := Fin G → ℕ → Row r V → ℂ

def Record.names {r k G V : ℕ} (R : Record r k G V) : Names r k := fun z => (R.2 z).1.val

def Record.row {r k G V : ℕ} (R : Record r k G V) (t : Pick r k) : Row r V := fun i => R.2 (i,t i)

def product {r V : ℕ} (u : Row r V) : ℕ := ∏ i, (u i).1.val

def masked {r G V : ℕ} (C : Rule r G V) (m : ℕ) (b : Fin G) (q : ℕ) (u : Row r V) : ℂ :=
  if ¬ q ∣ m ∧ (∀ i, (u i).1.val.Prime) ∧ (product u : ZMod q) ≠ 0 then C b q u else 0

def Record.coeff {r k G V : ℕ} (R : Record r k G V) (C : Rule r G V) (m q : ℕ) (t : Pick r k) : ℂ :=
  masked C m R.1 q (R.row t)

def Record.score {r k G V : ℕ} (R : Record r k G V) (C : Rule r G V) (m : ℕ) (h : ℤ) : Score :=
  trial R.names h (R.coeff C m)

def Record.menu {r k G V : ℕ} (R : Record r k G V) (C : Rule r G V) (m : ℕ) (h : ℤ)
    (S : ℕ) (τ : ℝ) : Menu := truncate (candidates (R.score C m h) τ) S

/-- Only *separated* records are catalogued. Off-box, inconsistent or
noncanonical digits need not be excluded for an upper bound. -/
def catalogue (r k G V : ℕ) : Finset (Record r k G V) := by
  classical exact univ.filter fun R => Function.Injective R.names

theorem catalogue_card (r k G V : ℕ) : (catalogue r k G V).card ≤ G * (V*V)^(r*k) := by
  calc _ ≤ Fintype.card (Record r k G V) := card_le_univ _
       _ = _ := by simp [Record, Entry]

theorem catalogue_log (r k G V : ℕ) (hG : 0 < G) (hV : 0 < V) :
    Real.log (catalogue r k G V).card ≤ Real.log G + 2 * (r : ℝ) * k * Real.log V := by
  have bound := catalogue_card r k G V
  have nz : (V : ℝ) ≠ 0 := by positivity
  by_cases ne : (catalogue r k G V).card = 0
  · rw [ne, Nat.cast_zero, Real.log_zero]; positivity
  · calc _ ≤ Real.log ((G * (V*V)^(r*k) : ℕ) : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast bound)
         _ = _ := by push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul nz nz]; push_cast; ring

theorem masked_bound {r G V m q : ℕ} {C : Rule r G V} (b : Fin G) (u : Row r V)
    (hc : ‖C b q u‖ ≤ 1) : ‖masked C m b q u‖ ≤ 1 := by unfold masked; split_ifs <;> simp [hc]

theorem Record.coeff_eligible {r k G V m q : ℕ} (R : Record r k G V) (C : Rule r G V)
    (t : Pick r k) (he : R.coeff C m q t ≠ 0) :
    (∀ i, (R.names (i,t i)).Prime) ∧ (denom R.names t : ZMod q) ≠ 0 := by
  unfold coeff masked at he; split_ifs at he with H
  · exact H.2
  · contradiction

/-- If the target divides the common base, even a forged record offers no
symbol. Useful for `LinePack125.compatible_of_physical`. -/
theorem Record.menu_of_dvd {r k G V m q S : ℕ} (R : Record r k G V) (C : Rule r G V)
    (h : ℤ) {τ : ℝ} (ht : 0 < τ) (hd : q ∣ m) : R.menu C m h S τ q = ∅ := by
  have cz (t) : R.coeff C m q t = 0 := by simp [coeff, masked, hd]
  have sc (v) : R.score C m h q v = 0 := by simp [score, trial, cz]
  have emp : candidates (R.score C m h) τ q = ∅ := by
    by_cases hq : q = 0
    · simp [candidates, hq]
    · simp [candidates,hq,sc,ht.not_ge]
  simp [menu, truncate, emp]

theorem Record.moment {r k G V m j Y Qhi : ℕ} {h : ℤ} {B : Bank} {W : ℚ}
    (R : Record r k G V) (hR : R ∈ catalogue r k G V) (C : Rule r G V)
    (win : Window B Y W) (upper : ∀ q ∈ B.Q, q ≤ Qhi) (hk : 0 < k)
    (hh : ∀ q ∈ B.Q, (h : ZMod q) ≠ 0) (hc : ∀ b q, q ∈ B.Q → ∀ u, ‖C b q u‖ ≤ 1) :
    ∑ q ∈ B.Q, (B.weight q : ℝ) * alphabetMoment (R.score C m h) (2*j) q ≤
      momentBudget r k j Y (V^r) Qhi W := by
  classical
  refine trial_moment win upper hk R.names (mem_filter.mp hR).2 ?_ (R.coeff C m) hh ?_ ?_
  · intro t
    calc denom R.names t ≤ ∏ _ : Fin r, V := prod_le_prod' fun i _ => (R.2 (i,t i)).1.isLt.le
         _ = _ := by simp
  · exact fun q hq t => masked_bound _ _ (hc _ q hq _)
  · exact fun q _ t => R.coeff_eligible C t

theorem Record.erased_le {r k G V m j Y Qhi S : ℕ} {h : ℤ} {τ : ℝ} {B : Bank} {W : ℚ}
    (R : Record r k G V) (hR : R ∈ catalogue r k G V) (C : Rule r G V)
    (win : Window B Y W) (upper : ∀ q ∈ B.Q, q ≤ Qhi) (hk : 0 < k) (ht : 0 < τ)
    (hh : ∀ q ∈ B.Q, (h : ZMod q) ≠ 0) (hc : ∀ b q, q ∈ B.Q → ∀ u, ‖C b q u‖ ≤ 1) :
    erased B (candidates (R.score C m h) τ) S ≤ momentBudget r k j Y (V^r) Qhi W /
      ((S+1 : ℕ) * τ^(2*j)) := by
  apply (erased_bound B _ _ _ ht fun q _ v => div_nonneg (norm_nonneg _) (by positivity)).trans
  exact div_le_div_of_nonneg_right (R.moment hR C win upper hk hh hc) (by positivity)

/-- Honest encoder: each displayed digit is looked up at the actual sampled
numerical name in the installed table `w`. The decoder has no table argument. -/
def Slots.entries {r V : ℕ} (A : Slots r) (bound : ∀ i x, A.name i x < V)
    (w : ℕ → Fin V) (y : A.Seed) : Row r V := fun i => ⟨⟨A.name i (y i),bound i (y i)⟩,w (A.name i (y i))⟩

def Slots.encode {r k G V : ℕ} (A : Slots r) (bound : ∀ i x, A.name i x < V)
    (cap : ∀ i, k ≤ A.len i) (b : Fin G) (w : ℕ → Fin V) (x : A.Seed) : Record r k G V :=
  (b, fun z => (⟨A.draw cap x z, bound _ _⟩, w (A.draw cap x z)))

/-- The population integrand *after* recentering/gridding. Unused integers
are zero under the mask, including all target nonunits. -/
def Slots.integrand {r G V : ℕ} (A : Slots r) (bound : ∀ i x, A.name i x < V)
    (C : Rule r G V) (m : ℕ) (h : ℤ) (b : Fin G) (w : ℕ → Fin V) (g : (q : ℕ) → ZMod q)
    (q : ℕ) (y : A.Seed) : ℂ :=
  let u := A.entries bound w y
  masked C m b q u * phase q h (g q) (product u)

theorem Slots.honest_score {r k G V : ℕ} (A : Slots r) (bound : ∀ i x, A.name i x < V)
    (cap : ∀ i, k ≤ A.len i) (C : Rule r G V) (m : ℕ) (h : ℤ) (b : Fin G)
    (w : ℕ → Fin V) (g : (q : ℕ) → ZMod q) (q : ℕ) (x : A.Seed) :
    ‖A.empirical cap (A.integrand bound C m h b w g q) x‖ =
      (A.encode bound cap b w x).score C m h q (g q) := by
  rw [empirical, Fintype.expect_eq_sum_div_card, norm_div]
  simp only [Pick, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, norm_pow, Complex.norm_natCast]
  rfl

/-- Convenience for an installed literal residue table. It costs exactly
one bounded digit per sampled name. At zero or an out-of-alphabet name
(which an honest encoder never needs), use the dummy zero. -/
def residueDigits {V : ℕ} (hV : 0 < V) (w : (s : ℕ) → ZMod s) (s : ℕ) : Fin V :=
  if h : s ≠ 0 ∧ s < V then
    have : NeZero s := ⟨h.1⟩
    ⟨(w s).val,(w s).val_lt.trans h.2⟩
  else ⟨0,hV⟩

theorem residueDigits_spec {V s : ℕ} (hV : 0 < V) (w : (s : ℕ) → ZMod s) (hs : s ≠ 0) (h : s < V) :
    ((residueDigits hV w s).val : ZMod s) = w s := by
  let : NeZero s := ⟨hs⟩
  simp [residueDigits, hs, h]

end
end Erdos970.Research.Packet126
