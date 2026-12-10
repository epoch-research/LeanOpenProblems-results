import Submission.E773.Ensemble
/-! Quantitative targets for the transfer, stated with polynomial losses. -/
namespace E773

/-- A cost envelope, including log and divisor losses that are independent of the input. -/
def Budget (l K : ℕ) : Prop :=
  2 ≤ K ∧ Nat.log 2 (bigN l + 2)+1 ≤ K ∧
    ∀ n : ℕ, n ≤ 100*(bigN l)^10 → n.divisors.card ≤ K

lemma Budget.mono {l K J : ℕ} (h : Budget l K) (hle : K ≤ J) : Budget l J :=
  ⟨h.1.trans hle, h.2.1.trans hle, fun n hn => (h.2.2 n hn).trans hle⟩

lemma PrimeBand.enough_mono {l K J : ℕ} (B : PrimeBand l) (h : B.enough K) (hle : K ≤ J) :
    B.enough J := le_trans h (Nat.mul_le_mul_right _ hle)

/-- Powers in these interfaces may be increased. Work with the unbounded-in-sup version
of §5; the version assuming sup <= N^(1/4) would suffice as well. -/
def HybridLaw : Prop := ∃ E : ℕ, ∀ (l K : ℕ) (B : PrimeBand l),
  Budget l K → B.enough K → K^E ≤ l →
  ∀ f₁ f₂ f₃ f₄ : RF,
  supp (pos (bigN l)) f₁ → supp (pos (bigN l)) f₂ →
  supp (pos (bigN l)) f₃ → supp (pos (bigN l)) f₄ →
  l2sq (bigN l) f₁ ≤ 1 → l2sq (bigN l) f₂ ≤ 1 →
  (∀ n, |f₃ n| ≤ 1) → (∀ n, |f₄ n| ≤ 1) →
  (biasLE (bigN l) f₁ (((K^E:ℕ):ℝ)⁻¹) ∨ biasLE (bigN l) f₂ (((K^E:ℕ):ℝ)⁻¹)) →
  avg B.angles (fun a => |form (bigN l) a f₁ f₂ f₃ f₄|) ≤ (K:ℝ)⁻¹

/-- The Gram constant is not prescribed; a fixed positive one suffices. -/
def GramLaw : Prop := ∃ (E : ℕ) (c : ℝ), 0 < c ∧ ∀ (l K : ℕ) (B : PrimeBand l),
  Budget l K → B.enough K → K^E ≤ l →
  ∀ g h : RF, supp (pos (bigN l)) g → supp (pos (bigN l)) h →
  l2sq (bigN l) g ≤ 4 → l2sq (bigN l) h ≤ 4 →
  Cheap (bigN l) g K → Cheap (bigN l) h K →
  c * (mean (bigN l) g * mean (bigN l) h)^2 - (K:ℝ)⁻¹ ≤
    avg B.angles (fun a => form (bigN l) a g g h h)

def GreedyLaw : Prop := ∃ E : ℕ, ∀ (N J : ℕ), 1 ≤ N → 2 ≤ J → ∀ f : RF,
  supp (pos N) f → (∀ n, |f n| ≤ 1) → ∃ g : RF, supp (pos N) g ∧
  l2sq N g ≤ 4 ∧ l2sq N (fun n => f n - g n) ≤ 1 ∧
  (∀ n, |g n| ≤ (J^E : ℕ)) ∧ Cheap N g (J^E : ℕ) ∧
  biasLE N (fun n => f n - g n) ((J:ℝ)⁻¹) ∧ |mean N f - mean N g| ≤ (J:ℝ)⁻¹

/-- Colevels with enough angular primes and a subpower envelope for logs and divisors. -/
def SupplyLaw : Prop := ∀ E lmin Kmin : ℕ, ∃ l ≥ lmin, ∃ K ≥ Kmin, ∃ B : PrimeBand l,
  Budget l K ∧ B.enough K ∧ K^E ≤ l

end E773
