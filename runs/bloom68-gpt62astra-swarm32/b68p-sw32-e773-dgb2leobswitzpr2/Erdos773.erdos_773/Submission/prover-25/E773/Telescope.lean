import Submission.E773.Laws

/-! The two-scale analytic telescope. The first two slots have an L² normalization,
whereas the last two have a pointwise normalization. Swapping the two summation
variables allows the second approximation to reuse the first pair of slots. -/

namespace E773
noncomputable section
open scoped BigOperators

private lemma l2sq_of_bounded {N : ℕ} (hN : 1 ≤ N) {f : RF}
    (hs : supp (pos N) f) (hb : ∀ n, |f n| ≤ 1) : l2sq N f ≤ 1 := by
  have hsub : pos N ⊆ box N := by
    intro n hn
    simp only [pos, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
  unfold l2sq mean
  apply (div_le_one (by exact_mod_cast (show 0 < N by omega))).2
  calc
    ∑ n ∈ box N, (f n)^2 = ∑ n ∈ pos N, (f n)^2 :=
      (Finset.sum_subset hsub (fun n _ hn => by simp [hs n hn])).symm
    _ ≤ ∑ _n ∈ pos N, (1 : ℝ) := Finset.sum_le_sum fun n _ =>
      (sq_le_one_iff_abs_le_one _).2 (hb n)
    _ = (N : ℝ) := by simp [pos, Int.card_Icc]

private lemma l2sq_half {N : ℕ} {g : RF} (h : l2sq N g ≤ 4) :
    l2sq N (fun n => g n / 2) ≤ 1 := by
  have he : l2sq N (fun n => g n / 2) = l2sq N g / 4 := by
    unfold l2sq mean
    simp only [div_pow, ← Finset.sum_div]
    ring
  linarith [he]

private lemma form_pairs_swap (N : ℕ) (a : Ang) (f g h k : RF) :
    form N a f g h k = form N a h k f g := by
  unfold form
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  simp only [L₁, L₂, L₃, L₄, sub_eq_add_neg]
  ac_rfl

/-- The two successive slot errors, with the precise constants needed after scaling. -/
private lemma form_expand_pair (N : ℕ) (a : Ang) (f g v : RF) {t : ℝ} (ht : t ≠ 0) :
    form N a f f v v = form N a g g v v +
      t^2 * form N a (fun n => f n - g n) f (fun n => v n / t) (fun n => v n / t) +
      2 * t^2 * form N a (fun n => g n / 2) (fun n => f n - g n)
        (fun n => v n / t) (fun n => v n / t) := by
  simp only [form, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  field_simp [ht]
  ring

private lemma avg_neg_le_abs {ι : Type*} (S : Finset ι) (F : ι → ℝ) :
    -avg S F ≤ avg S (fun a => |F a|) := by
  unfold avg
  rw [← neg_div, ← Finset.sum_neg_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => neg_le_abs _) (by positivity)

private lemma avg_expand_pair (N : ℕ) (S : Finset Ang) (f g v : RF) {t : ℝ} (ht : t ≠ 0) :
    avg S (fun a => form N a f f v v) = avg S (fun a => form N a g g v v) +
      t^2 * avg S (fun a => form N a (fun n => f n - g n) f
        (fun n => v n / t) (fun n => v n / t)) +
      2 * t^2 * avg S (fun a => form N a (fun n => g n / 2) (fun n => f n - g n)
        (fun n => v n / t) (fun n => v n / t)) := by
  unfold avg
  simp_rw [form_expand_pair N _ f g v ht]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private def SlotBound (N : ℕ) (S : Finset Ang) (b ε : ℝ) : Prop :=
  ∀ f₁ f₂ f₃ f₄ : RF,
  supp (pos N) f₁ → supp (pos N) f₂ → supp (pos N) f₃ → supp (pos N) f₄ →
  l2sq N f₁ ≤ 1 → l2sq N f₂ ≤ 1 →
  (∀ n, |f₃ n| ≤ 1) → (∀ n, |f₄ n| ≤ 1) →
  (biasLE N f₁ b ∨ biasLE N f₂ b) → avg S (fun a => |form N a f₁ f₂ f₃ f₄|) ≤ ε

private lemma replace_pair {N : ℕ} {S : Finset Ang} {b ε t : ℝ} (hb : SlotBound N S b ε)
    (ht : 0 < t) {f g v : RF} (hf : supp (pos N) f) (hg : supp (pos N) g)
    (hv : supp (pos N) v) (hv' : ∀ n, |v n| ≤ t) (hf₂ : l2sq N f ≤ 1)
    (hg₂ : l2sq N g ≤ 4) (hr₂ : l2sq N (fun n => f n - g n) ≤ 1)
    (hbias : biasLE N (fun n => f n - g n) b) :
    avg S (fun a => form N a g g v v) ≤ avg S (fun a => form N a f f v v) + 3*t^2*ε := by
  let r : RF := fun n => f n - g n
  let z : RF := fun n => g n / 2
  let u : RF := fun n => v n / t
  have hr : supp (pos N) r := fun n hn => by simp [r, hf n hn, hg n hn]
  have hz : supp (pos N) z := fun n hn => by simp [z, hg n hn]
  have hu : supp (pos N) u := fun n hn => by simp [u, hv n hn]
  have hu' : ∀ n, |u n| ≤ 1 := fun n => by
    change |v n / t| ≤ 1
    rw [abs_div, abs_of_pos ht, div_le_one ht]
    exact hv' n
  have h₁ := (avg_neg_le_abs S (fun a => form N a r f u u)).trans
    (hb r f u u hr hf hu hu hr₂ hf₂ hu' hu' (Or.inl hbias))
  have h₂ := (avg_neg_le_abs S (fun a => form N a z r u u)).trans
    (hb z r u u hz hr hu hu (l2sq_half hg₂) hr₂ hu' hu' (Or.inr hbias))
  have he := avg_expand_pair N S f g v ht.ne'
  change _ = avg S (fun a => form N a g g v v) + t^2 * avg S (fun a => form N a r f u u) +
    2*t^2 * avg S (fun a => form N a z r u u) at he
  linarith only [he, mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*t^2 by positivity)]

private lemma nat_inv_anti {P Q : ℕ} (hP : 0 < P) (hPQ : P ≤ Q) :
    (Q : ℝ)⁻¹ ≤ (P : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hP) (by exact_mod_cast hPQ)

private lemma mean_after_approx {μ ν : ℝ} {K J : ℕ} (hK : 0 < K) (hJ : 2*K ≤ J)
    (hμ : (K : ℝ)⁻¹ ≤ μ) (hd : |μ - ν| ≤ (J : ℝ)⁻¹) : (K : ℝ)⁻¹ / 2 ≤ ν := by
  have h := nat_inv_anti (show 0 < 2*K by positivity) hJ
  simp only [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev] at h
  linarith [le_abs_self (μ - ν)]

private lemma telescope_margin {x c μ ν : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hc : 0 < c) (hcx : 128*x ≤ c) (hμ : x/2 ≤ μ) (hν : x/2 ≤ ν) :
    x^6 + 7*x^8 ≤ c*(μ*ν)^2 := by
  have hx₂ : x^2 ≤ x := by simpa using pow_le_pow_of_le_one hx hx' (by decide : 1 ≤ 2)
  have hcx₂ : 128*x^2 ≤ c := (mul_le_mul_of_nonneg_left hx₂ (by norm_num)).trans hcx
  have hμ₀ : 0 ≤ μ := by linarith
  have hprod : (x/2*(x/2))^2 ≤ (μ*ν)^2 := by gcongr
  calc
    _ ≤ 8*x^6 := by linarith [pow_le_pow_of_le_one hx hx' (by decide : 6 ≤ 8)]
    _ = (128*x^2)*(x/2*(x/2))^2 := by ring
    _ ≤ c*(μ*ν)^2 := mul_le_mul hcx₂ hprod (sq_nonneg _) hc.le

private lemma cheap_increase {N : ℕ} {f : RF} {u v : ℝ} (h : Cheap N f u) (huv : u ≤ v) :
    Cheap N f v := by
  obtain ⟨k, c, α, β, hcost, heq⟩ := h
  exact ⟨k, c, α, β, hcost.trans huv, heq⟩

private structure Model (N C : ℕ) (x : ℝ) (g : RF) : Prop where
  supported : supp (pos N) g
  energy : l2sq N g ≤ 4
  bounded : ∀ n, |g n| ≤ C
  cheap : Cheap N g C
  mass : x/2 ≤ mean N g

/-- Two applications of the hybrid estimate at different polynomial scales, followed
by the Gram lower bound. The threshold `Kmin` absorbs the positive Gram constant. -/
theorem telescope (hyb : HybridLaw) (gram : GramLaw) (greedy : GreedyLaw) :
    ∃ E Kmin : ℕ, ∀ (l K : ℕ) (B : PrimeBand l), Kmin ≤ K → Budget l K → B.enough K →
      K^E ≤ l → ∀ f : RF, supp (pos (bigN l)) f → (∀ n, |f n| ≤ 1) →
      (K : ℝ)⁻¹ ≤ mean (bigN l) f →
      ((K : ℝ)⁻¹)^6 ≤ avg B.angles (fun a => form (bigN l) a f f f f) := by
  obtain ⟨eh, hybrid⟩ := hyb
  obtain ⟨ed, c, hc, gramBound⟩ := gram
  obtain ⟨eg, greedyBound⟩ := greedy
  -- Exponents for the first model cost, second hybrid scale, second model cost,
  -- and the final common Gram budget, respectively.
  let a : ℕ := 8*(eh+1)*eg
  let b : ℕ := 8 + a*2
  let d : ℕ := b*(eh+1)*eg
  let q : ℕ := 8 + a + d
  let E : ℕ := 8*eh + b*eh + q*ed
  obtain ⟨Kmin, hmin⟩ := exists_nat_gt (128 / c)
  refine ⟨E, Kmin, ?_⟩
  intro l K B hlarge hbudget henough hl f hf hbound hmean
  let N := bigN l
  change supp (pos N) f at hf
  change (K : ℝ)⁻¹ ≤ mean N f at hmean
  change ((K : ℝ)⁻¹)^6 ≤ avg B.angles (fun a => form N a f f f f)
  have hK₂ := hbudget.1
  have hK : 0 < K := by omega
  have hlpos : 0 < l := (Nat.one_le_pow E K hK).trans hl
  have hN : 1 ≤ N := by
    dsimp only [N, bigN]
    apply Nat.one_le_pow
    exact hlpos
  have hf₂ := l2sq_of_bounded hN hf hbound
  let cost (m : ℕ) := (m^(eh+1))^eg
  -- A model at hybrid scale m uses greedy tolerance J⁻¹, J = m^(eh+1).
  -- The extra power also covers eh = 0 and preserves at least half the mean.
  have model (m : ℕ) (hm : 2*K ≤ m) (hmL : m^eh ≤ l) :
      ∃ g : RF, Model N (cost m) ((K : ℝ)⁻¹) g ∧
      ∀ (v : RF) (t : ℝ), 0 < t → supp (pos N) v → (∀ n, |v n| ≤ t) →
        avg B.angles (fun a => form N a g g v v) ≤
          avg B.angles (fun a => form N a f f v v) + 3*t^2*(m : ℝ)⁻¹ := by
    have hKm : K ≤ m := by omega
    have hmpos : 0 < m := by omega
    let J := m^(eh+1)
    have hmJ : m ≤ J := Nat.le_self_pow (by omega : eh+1 ≠ 0) m
    obtain ⟨g, hgs, hge, hre, hgb, hgc, hrb, hgm⟩ :=
      greedyBound N J hN (by omega) f hf hbound
    refine ⟨g, ⟨hgs, hge, hgb, hgc, mean_after_approx hK (hm.trans hmJ) hmean hgm⟩, ?_⟩
    intro v t ht hv hv'
    have H : SlotBound N B.angles (((m^eh : ℕ) : ℝ)⁻¹) ((m : ℝ)⁻¹) :=
      hybrid l m B (hbudget.mono hKm) (B.enough_mono henough hKm) hmL
    apply replace_pair H ht hf hgs hv hv' hf₂ hge hre
    intro α β
    exact (hrb α β).trans (nat_inv_anti (pow_pos hmpos eh)
      (Nat.pow_le_pow_right hmpos (Nat.le_succ eh)))
  let M := K^8
  let P := K^b
  let Q := K^q
  have powMono {i j : ℕ} (hij : i ≤ j) : K^i ≤ K^j := Nat.pow_le_pow_right hK hij
  have fits {i : ℕ} (hi : i ≤ E) : K^i ≤ l := (powMono hi).trans hl
  have hM : 2*K ≤ M := calc
    2*K ≤ K*K := Nat.mul_le_mul_right K hK₂
    _ = K^2 := (sq K).symm
    _ ≤ M := powMono (by decide : 2 ≤ 8)
  have hMP : M ≤ P := powMono (show 8 ≤ b by dsimp [b]; omega)
  have hMQ : M ≤ Q := powMono (show 8 ≤ q by dsimp [q]; omega)
  have hMpos : 0 < M := by omega
  have hKQ : K ≤ Q := by omega
  have cost₁ : cost M = K^a := by simp only [cost, M, a, ← pow_mul, mul_assoc]
  have cost₂ : cost P = K^d := by simp only [cost, P, d, ← pow_mul, mul_assoc]
  have hcQ₁ : cost M ≤ Q := cost₁ ▸ powMono (show a ≤ q by dsimp [q]; omega)
  have hcQ₂ : cost P ≤ Q := cost₂ ▸ powMono (show d ≤ q by dsimp [q]; omega)
  -- First replace the first two copies of f. For the second pass the spectators
  -- will be g, so the second hybrid scale P must pay for two powers of its cost.
  obtain ⟨g, hg, h₁⟩ := model M hM (by
    simpa only [M, ← pow_mul] using fits (show 8*eh ≤ E by dsimp [E]; omega))
  obtain ⟨h, hh, h₂⟩ := model P (hM.trans hMP) (by
    simpa only [P, ← pow_mul] using fits (show b*eh ≤ E by dsimp [E]; omega))
  specialize h₁ f 1 (by norm_num) hf hbound
  simp only [one_pow, mul_one] at h₁
  have hcpos : 0 < cost M := by rw [cost₁]; positivity
  specialize h₂ g (cost M) (by exact_mod_cast hcpos) hg.supported hg.bounded
  simp_rw [form_pairs_swap N _ f f g g] at h₂
  have hPval : P = M * (cost M)^2 := by rw [cost₁]; simp only [P, b, M, pow_add, pow_mul]
  have herr : 3*((cost M : ℕ) : ℝ)^2*(P : ℝ)⁻¹ = 3*(M : ℝ)⁻¹ := by
    rw [hPval, Nat.cast_mul, Nat.cast_pow (cost M) 2]
    field_simp
  rw [herr] at h₂
  have hG := gramBound l Q B (hbudget.mono hKQ) (B.enough_mono henough hKQ) (by
    simpa only [Q, ← pow_mul] using fits (show q*ed ≤ E by dsimp [E]; omega)) h g
    hh.supported hg.supported hh.energy hg.energy
    (cheap_increase hh.cheap (by exact_mod_cast hcQ₂)) (cheap_increase hg.cheap (by exact_mod_cast hcQ₁))
  have hscale : (M : ℝ)⁻¹ = ((K : ℝ)⁻¹)^8 := by simp only [M, Nat.cast_pow, inv_pow]
  have hQerr := nat_inv_anti hMpos hMQ
  have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
  have hx₁ : (K : ℝ)⁻¹ ≤ 1 := by
    simpa using inv_anti₀ (zero_lt_one' ℝ) (show (1 : ℝ) ≤ K by exact_mod_cast hK)
  have hcx : 128*(K : ℝ)⁻¹ ≤ c := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hKreal).2
    have h0 : 128 / c ≤ (K : ℝ) := hmin.le.trans (by exact_mod_cast hlarge)
    simpa only [mul_comm] using (div_le_iff₀ hc).1 h0
  have hmain := telescope_margin (inv_nonneg.mpr hKreal.le) hx₁ hc hcx hh.mass hg.mass
  change c*(mean N h * mean N g)^2 - (Q : ℝ)⁻¹ ≤ avg B.angles (fun a => form N a h h g g) at hG
  linarith only [hmain, h₁, h₂, hG, hQerr, hscale]

end
end E773
