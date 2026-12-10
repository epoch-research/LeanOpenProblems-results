import Submission.E773.BoxCS
import Submission.E773.WigCut

/-! # Two-frequency rectangles
Averaging the alternating cube over two independent integer coordinates
produces the product of two ordinary Dirichlet kernels. A common anchor
therefore works for both mixed differences and retains all four graph edges.
-/
noncomputable section
namespace E773.TwoFreq
open Finset Complex Erdos773.Dirichlet E773.BoxCS
open scoped BigOperators ComplexConjugate
variable {α β : Type*}

/-- Mixed difference on an anchored rectangle. -/
def diff (t : α → β → ℝ) (m m₀ : α) (n n₀ : β) := t m n - t m n₀ - t m₀ n + t m₀ n₀

/-- Full, unwindowed character kernel, with a single register-independent edge weight. -/
def kernel (w : α → β → ℂ) (tp tm : α → β → ℝ) (z : ℤ × ℤ) (m : α) (n : β) : ℂ :=
  w m n * Erdos773.Dirichlet.e (tp m n * (z.1 : ℝ)) * Erdos773.Dirichlet.e (tm m n * (z.2 : ℝ))

private lemma cube_mul (u v : α → β → ℂ) (m m' : α) (n n' : β) :
    cube (fun m n => u m n * v m n) m m' n n' = cube u m m' n n' * cube v m m' n n' := by
  simp only [cube, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma cube_phase (t : α → β → ℝ) (z : ℤ) (m m' : α) (n n' : β) :
    cube (fun m n => Erdos773.Dirichlet.e (t m n * (z:ℝ))) m m' n n' =
      Erdos773.Dirichlet.e (diff t m m' n n' * (z:ℝ)) := by
  dsimp only [cube, diff]
  rw [← e_box_mul]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring

/-- Spatial averaging factors exactly into independent geometric sums. -/
theorem mean_cube (w : α → β → ℂ) (tp tm : α → β → ℝ) (a L : ℤ)
    (m m₀ : α) (n n₀ : β) :
    (𝔼 z ∈ Ico a (a+L) ×ˢ Ico a (a+L), cube (kernel w tp tm z) m m₀ n n₀) =
      cube w m m₀ n n₀ * avg a L (diff tp m m₀ n n₀) * avg a L (diff tm m m₀ n n₀) := by
  have hpoint (z : ℤ × ℤ) : cube (kernel w tp tm z) m m₀ n n₀ =
      cube w m m₀ n n₀ * Erdos773.Dirichlet.e (diff tp m m₀ n n₀ * z.1) *
        Erdos773.Dirichlet.e (diff tm m m₀ n n₀ * z.2) := by
    unfold kernel
    rw [cube_mul, cube_mul, cube_phase, cube_phase]
  simp_rw [hpoint]
  rw [expect_product]
  simp only [avg, ← expect_mul, ← mul_expect]

/-- Threshold extraction for summands at most one. -/
private lemma superlevel {ι : Type*} {P : Finset ι} (hP : P.Nonempty) (f : ι → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (h : d ≤ 𝔼 p ∈ P, f p) (hf : ∀ p ∈ P, f p ≤ 1) :
    ∃ G : Finset ι, G ⊆ P ∧ d/2 * P.card ≤ G.card ∧ (∀ p∈G, d/2 ≤ f p) := by
  classical
  let G := P.filter (fun p => d/2 ≤ f p)
  have bound : (∑ p ∈ P, f p) ≤ (G.card:ℝ)+(P.card:ℝ)*(d/2) := calc
    _ ≤ ∑ p ∈ P, ((if p∈G then 1 else 0 : ℝ)+d/2) := sum_le_sum fun p hp => by
      by_cases h' : p∈G
      · simp only [if_pos h']; linarith [hf p hp]
      · simp only [G, mem_filter, hp, true_and, not_le] at h'
        simp [G, hp, not_le.mpr h', h'.le]
    _ = _ := by
      have hfilt : P.filter (fun p => p∈G) = G := by ext x; simp [G]
      simp only [sum_add_distrib, sum_boole, hfilt, sum_const, nsmul_eq_mul]
  refine ⟨G, filter_subset .., ?_, fun p hp => (mem_filter.mp hp).2⟩
  rw [expect_eq_sum_div_card] at h
  have H := (le_div_iff₀ (by exact_mod_cast hP.card_pos : (0:ℝ)<P.card)).mp h
  linarith

/-- All four graph edges, including both diagonal corners. -/
def corners (G : Finset (α×β)) (m m₀ : α) (n n₀ : β) : Prop :=
  (m,n)∈G ∧ (m,n₀)∈G ∧ (m₀,n)∈G ∧ (m₀,n₀)∈G

private lemma cube_edges (w : α → β → ℂ) (G : Finset (α×β))
    (hw : ∀ m n, (m,n)∉G → w m n=0) {m m₀ : α} {n n₀ : β}
    (h : cube w m m₀ n n₀ ≠ 0) : corners G m m₀ n n₀ := by
  unfold corners
  repeat' apply And.intro
  all_goals by_contra hn; exact h (by simp [cube, hw _ _ hn])

private lemma cube_norm_le (w : α → β → ℂ) (hw : ∀ m n, ‖w m n‖ ≤ 1)
    (m m₀ : α) (n n₀ : β) : ‖cube w m m₀ n n₀‖ ≤ 1 := by
  simp only [cube,norm_mul,norm_conj]
  exact mul_le_one₀ (mul_le_one₀ (hw ..) (norm_nonneg _) (hw ..)) (by positivity)
    (mul_le_one₀ (hw ..) (norm_nonneg _) (hw ..))

/-- Weighted cuts yield one anchored dense graph on which the two
four-term mixed differences are simultaneously small modulo integers. -/
theorem of_cut (M : Finset α) (S : Finset β) (G : Finset (α×β))
    (hM : M.Nonempty) (hS : S.Nonempty) {a L : ℤ} (hL : 0 < L)
    (w : α → β → ℂ) (u : ℤ×ℤ → α → ℂ) (v : ℤ×ℤ → β → ℂ) (tp tm : α → β → ℝ)
    (hoff : ∀ m n, (m,n)∉G → w m n=0) (hw : ∀ m n, ‖w m n‖≤1)
    (hu : ∀ z m, ‖u z m‖≤1) (hv : ∀ z n, ‖v z n‖≤1) {η : ℝ} (hη : 0<η)
    (hcut : η ≤ ‖𝔼 z ∈ Ico a (a+L) ×ˢ Ico a (a+L), 𝔼 m∈M, u z m *
      (𝔼 n∈S, v z n * kernel w tp tm z m n)‖) :
    ∃ m₀ ∈ M, ∃ n₀ ∈ S, ∃ E ⊆ M ×ˢ S, η^4/2 * (M.card:ℝ) * S.card ≤ E.card ∧
      ∀ m n, (m,n)∈E → corners G m m₀ n n₀ ∧
        distToInt (diff tp m m₀ n n₀) ≤ 1/((L:ℝ)*η^4) ∧
        distToInt (diff tm m m₀ n n₀) ≤ 1/((L:ℝ)*η^4) := by
  classical
  let D (t : α → β → ℝ) m m' n n' := avg a L (diff t m m' n n')
  let R m m' n n' := ‖cube w m m' n n' * D tp m m' n n' * D tm m m' n n'‖
  have H := (pow_le_pow_left₀ hη.le hcut 4).trans (spatial M S _ u v _
    (fun z _ m _ => hu z m) (fun z _ n _ => hv z n))
  simp_rw [mean_cube] at H
  change η^4 ≤ 𝔼 n∈S, 𝔼 n'∈S, 𝔼 m∈M, 𝔼 m'∈M, R m m' n n' at H
  rw [expect_comm S S] at H
  obtain ⟨n₀, hn₀, Hn⟩ := exists_le_of_le_expect hS H
  rw [expect_comm S M] at Hn
  have hswap (m : α) : (𝔼 n∈S, 𝔼 m'∈M, R m m' n n₀) = 𝔼 m'∈M, 𝔼 n∈S, R m m' n n₀ := expect_comm ..
  simp_rw [hswap] at Hn
  rw [expect_comm M M] at Hn
  obtain ⟨m₀, hm₀, Hm⟩ := exists_le_of_le_expect hM Hn
  have Hprod : η^4 ≤ 𝔼 p∈M ×ˢ S, R p.1 m₀ p.2 n₀ := by rwa [expect_product]
  have hR m n : R m m₀ n n₀ ≤ 1 := by
    simp only [R, norm_mul]; dsimp only [D]
    exact mul_le_one₀ (mul_le_one₀ (cube_norm_le _ hw ..) (norm_nonneg _) (norm_avg_le_one ..))
      (norm_nonneg _) (norm_avg_le_one ..)
  obtain ⟨E,hE,hcard,hlarge⟩ := superlevel (hM.product hS) _ (by positivity) Hprod
    (fun p _ => hR p.1 p.2)
  refine ⟨m₀,hm₀,n₀,hn₀,E,hE,?_,?_⟩
  · simpa only [card_product, Nat.cast_mul, mul_assoc] using hcard
  intro m n hmn
  have hb := hlarge (m,n) hmn
  dsimp only [R,D] at hb
  rw [norm_mul,norm_mul] at hb
  have ht : 0 < η^4/2 := by positivity
  have hc := cube_norm_le w hw m m₀ n n₀
  have hp := norm_avg_le_one a L (diff tp m m₀ n n₀)
  have hm := norm_avg_le_one a L (diff tm m m₀ n n₀)
  have hcz : cube w m m₀ n n₀ ≠ 0 := by rintro hc; simp only [hc,norm_zero,zero_mul] at hb; linarith
  have h₁ : η^4/2 ≤ ‖avg a L (diff tp m m₀ n n₀)‖ := hb.trans <|
    (mul_le_of_le_one_right (by positivity) hm).trans (mul_le_of_le_one_left (norm_nonneg _) hc)
  have h₂ : η^4/2 ≤ ‖avg a L (diff tm m m₀ n n₀)‖ := hb.trans <|
    mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ hc (norm_nonneg _) hp)
  refine ⟨cube_edges _ _ hoff hcz, ?_, ?_⟩
  · simpa only [show 2*(L:ℝ)*(η^4/2)=(L:ℝ)*η^4 by ring] using
      distToInt_le_of_le_norm_avg hL ht h₁
  · simpa only [show 2*(L:ℝ)*(η^4/2)=(L:ℝ)*η^4 by ring] using
      distToInt_le_of_le_norm_avg hL ht h₂

/-- Direct Wigner-to-rectangles theorem. Other Wigner peaks present on the original
edge graph may be inherited simply by its four `corners` memberships. -/
theorem of_W (M : Finset α) (S : Finset β) (G : Finset (α × β))
    (hM : M.Nonempty) (hS : S.Nonempty) (hG : G ⊆ M ×ˢ S)
    {Y B : ℕ} (hN : 0 < rootN Y) (fp fm : Wave)
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    (Hp Hm : α → ℤ) (Kp Km : β → ℤ)
    (hKp : ∀ n ∈ S, |Kp n| ≤ (B : ℤ)) (hKm : ∀ n ∈ S, |Km n| ≤ (B : ℤ))
    (tp tm : α → β → ℝ) {s η : ℝ} (hs : 0 ≤ s)
    (hp : ∀ m n, (m,n) ∈ G → s ≤ ‖WigCut.W Y fp (Hp m + Kp n) (tp m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → s ≤ ‖WigCut.W Y fm (Hm m + Km n) (tm m n)‖)
    (hη : 0 < η) (hη' : η ≤ (G.card : ℝ) / ((M.card : ℝ) * S.card) * s^2 *
      ((rootN Y : ℝ) / (WigCut.len Y B : ℝ))^2) :
    ∃ m₀ ∈ M, ∃ n₀ ∈ S, ∃ E ⊆ M ×ˢ S, η^4/2 * (M.card:ℝ) * S.card ≤ E.card ∧
      ∀ m n, (m,n)∈E → corners G m m₀ n n₀ ∧
        distToInt (diff tp m m₀ n n₀) ≤ 1/((WigCut.len Y B:ℝ)*η^4) ∧
        distToInt (diff tm m m₀ n n₀) ≤ 1/((WigCut.len Y B:ℝ)*η^4) := by
  obtain ⟨w,u,v,hoff,hw,hu,hv,hcut⟩ := WigCut.exists_cut M S G hM hS hG hN fp fm hfp hfm
    hup hum Hp Hm Kp Km hKp hKm tp tm hs hp hm hη'
  exact of_cut M S G hM hS (WigCut.len_pos Y B) w u v tp tm hoff hw hu hv hη hcut

/-- Approximation modulo one with an actual integer witness. -/
def near (ρ t : ℝ) := ∃ k : ℤ, |t-(k:ℝ)| ≤ ρ

lemma near_iff {ρ t : ℝ} : near ρ t ↔ distToInt t ≤ ρ :=
  ⟨fun ⟨k,hk⟩ => (distToInt_le_abs t k).trans hk, fun h => ⟨round t, h⟩⟩

lemma near.add {x y z w : ℝ} (hx : near z x) (hy : near w y) : near (z+w) (x+y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  refine ⟨a+b, ?_⟩; push_cast
  rw [show x+y-(a+b)=(x-a)+(y-b) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)

lemma near.sub {x y z w : ℝ} (hx : near z x) (hy : near w y) : near (z+w) (x-y) := by
  obtain ⟨a,ha⟩ := hx; obtain ⟨b,hb⟩ := hy
  refine ⟨a-b, ?_⟩; push_cast
  rw [show x-y-(a-b)=(x-a)-(y-b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

/-- Separating row and column phases after adding and subtracting the two
frequencies. For the chart, `tp,tm = (m² ± n²)*u/2`. No division in R/Z is used. -/
theorem separate {G E : Finset (α × β)} {tp tm : α → β → ℝ} {m₀ : α} {n₀ : β} {ρ : ℝ}
    (h : ∀ m n, (m,n)∈E → corners G m m₀ n n₀ ∧
      distToInt (diff tp m m₀ n n₀) ≤ ρ ∧ distToInt (diff tm m m₀ n n₀) ≤ ρ) :
    ∃ (A : α → ℝ) (B : β → ℝ) (C : α → ℝ) (D : β → ℝ), ∀ m n, (m,n)∈E →
      (m,n)∈G ∧ near (2*ρ) ((tp m n + tm m n) - A m - B n) ∧
      near (2*ρ) ((tp m n - tm m n) - C m - D n) := by
  let strip (t : α → β → ℝ) n := t m₀ n - t m₀ n₀
  refine ⟨fun m => tp m n₀+tm m n₀, fun n => strip tp n+strip tm n,
    fun m => tp m n₀-tm m n₀, fun n => strip tp n-strip tm n, ?_⟩
  intro m n he
  obtain ⟨hg,hp,hm⟩ := h m n he
  refine ⟨hg.1, ?_, ?_⟩
  · convert (near_iff.mpr hp).add (near_iff.mpr hm) using 1 <;> try dsimp only [diff,strip]
    all_goals ring
  · convert (near_iff.mpr hp).sub (near_iff.mpr hm) using 1 <;> try dsimp only [diff,strip]
    all_goals ring

end E773.TwoFreq

#print axioms E773.BoxCS.spatial
#print axioms E773.TwoFreq.mean_cube
#print axioms E773.TwoFreq.of_cut
#print axioms E773.TwoFreq.of_W
#print axioms E773.TwoFreq.separate
