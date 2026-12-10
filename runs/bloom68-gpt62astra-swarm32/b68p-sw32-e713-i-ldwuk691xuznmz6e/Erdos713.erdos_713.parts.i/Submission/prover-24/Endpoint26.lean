import Submission.Trim
import Submission.PowerBridge26

/-! Reduction of the original conjecture to a finite order certificate for near-extremal hosts. -/
open Filter SimpleGraph
open scoped Classical
namespace Erdos713.Endpoint
open PowerBridge

/-- The conjecture, as a proposition (not an assumption of any auxiliary theory). -/
abbrev UniversalLaw :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Trim.powLaw G α c

theorem law_of_fin (hall : UniversalLaw) {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hb : F.IsBipartite) (he : 2 ≤ F.edgeFinset.card) :
    ∃ a c : ℝ, 0 < c ∧ Trim.powLaw F a c := by
  classical
  let e := F.overFinIso rfl
  have hdest : (F.overFin rfl).IsBipartite := ⟨hb.some.comp e.symm.toHom⟩
  obtain ⟨a,c,_,hc,hpow⟩ := hall _ (F.overFin rfl) hdest ((e.card_edgeFinset_eq) ▸ he)
  refine ⟨a,c,hc,?_⟩
  simpa only [Trim.powLaw,extremalNumber_congr_right e] using hpow

/-- Relative loss `1/t` from the target coefficient `√t/2` suffices for the
`(t−1)`-fold construction and includes strict slack for degree regularization. -/
theorem strict_coeff {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (he : 1 ≤ ε * t) (he' : ε < 1) :
    (1-ε)*Real.sqrt t / 2 < Real.sqrt (t-1 : ℕ) / 2 := by
  have ht₀ : (0:ℝ)<t := by exact_mod_cast (show 0<t from by omega)
  have hp : (0:ℝ)<1-ε := sub_pos.mpr he'
  have hε : 0<ε := pos_of_mul_pos_left (zero_lt_one.trans_le he) ht₀.le
  have h₁ : 0 < (1-ε)*(Real.sqrt ↑t) := mul_pos hp (Real.sqrt_pos.2 ht₀)
  have h₂ : (1-ε)*(Real.sqrt (t:ℝ)) ^ 2 ≤ (t:ℝ)-1 := by
    rw [Real.sq_sqrt ht₀.le]; linarith
  have h : ((1-ε)*Real.sqrt ↑t)^2 < (Real.sqrt ↑(t-1))^2 := by
    have hl : (1-ε) * ((1-ε)*(Real.sqrt ↑t)^2) < (1-ε)*(Real.sqrt ↑t)^2 :=
      mul_lt_of_lt_one_left (by rw [Real.sq_sqrt ht₀.le]; positivity) (by linarith)
    rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_sub (show 1≤t by omega),Nat.cast_one]; nlinarith
  nlinarith [Real.sqrt_nonneg (t-1:ℕ)]

/-- Real-value conversion of the trimmed edge-count statement. -/
private theorem scale (t n : ℕ) (ε : ℝ) :
    2 * ((1-ε)*Real.sqrt t / 2 * (n:ℝ)^(3/2:ℝ)) = (1-ε)*n*Real.sqrt ((t:ℝ)*n) := by
  have hn : 0≤(n:ℝ) := by positivity
  have hpow : (n:ℝ)^(3/2:ℝ) = Real.sqrt (n:ℝ) * n := by
    rcases eq_or_lt_of_le hn with hn | hn
    · rw [← hn,Real.zero_rpow (by norm_num)]; simp
    · rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hn.ne', ← Real.sqrt_eq_rpow]
  rw [hpow,Real.sqrt_mul (Nat.cast_nonneg t)]; ring

/-- All-order, bounded-degree, almost optimal hosts at a target clan cardinality `t`,
from the conjecture and the construction on the lacunary `(t−1)`-clone orders. -/
theorem near_hosts (hall : UniversalLaw) {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hb : F.IsBipartite) (hedge : 2 ≤ F.edgeFinset.card) {t : ℕ} (ht : 2 ≤ t)
    (hpeak : Peak (fun n : ℕ => (extremalNumber n F:ℝ)) (3/2) (Real.sqrt (t-1:ℕ)/2))
    {ε : ℝ} (he : 1 ≤ ε*t) (he' : ε < 1) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), F.Free G ∧
      (∀ v, (G.degree v:ℝ) ≤ K*Real.sqrt n) ∧
      (1-ε)*n*Real.sqrt ((t:ℝ)*n) ≤ 2*(G.edgeFinset.card:ℝ) := by
  obtain ⟨a,c,hc,hf⟩ := law_of_fin hall hb hedge
  let A := (1-ε)*Real.sqrt t/2
  have ht₀ : 0<t := by omega
  have hA : 0 < A := by dsimp [A]; positivity
  have hstrict := strict_coeff ht he he'
  have ht' : 0 < ((t-1 : ℕ):ℝ) := by exact_mod_cast (show 0<t-1 by omega)
  have ⟨ha,hcoef⟩ := peak_constraints hc (by positivity) hf hpeak
  obtain ⟨K,hK,hhosts⟩ := Trim.bounded_degree_hosts ha hc hA (fun hx => hstrict.trans_le (hcoef hx)) hf
  refine ⟨K,hK,?_⟩; filter_upwards [hhosts] with n hn
  obtain ⟨G,hfree,hdeg,hsize⟩ := hn
  exact ⟨G,hfree,hdeg, (scale t n ε) ▸ (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ) ≤ 2))⟩

/-- The ratio-group size control is deliberately generous: a *linear* error of up to five
percent in the padded table side still excludes the chosen midpoint. -/
theorem dyadic_of_group {N : ℕ} {d b j : ℕ} (hN : 0 < N)
    (hlo : (95/100:ℝ)*Real.sqrt N ≤ d) (hhi : (d:ℝ) ≤ (105/100:ℝ)*Real.sqrt N)
    (hb : 100*b ≤ d) (h₁ : d-b ≤ 2^j) (h₂ : 2^j*(d-2*b) ≤ d^2) :
    (9/10:ℝ)*Real.sqrt N ≤ 2^j ∧ (2:ℝ)^j ≤ (11/10:ℝ)*Real.sqrt N := by
  have hD : 0 < (d:ℝ) := by nlinarith [Real.sqrt_pos.2 (by exact_mod_cast hN : 0<(N:ℝ))]
  have hb' : 100*(b:ℝ) ≤ d := by exact_mod_cast hb
  have h1 : (d:ℝ)-b ≤ (2:ℝ)^j := by
    rw [← Nat.cast_sub (show b≤d by omega)]; exact_mod_cast h₁
  have h2 : (2:ℝ)^j*((d:ℝ)-2*b) ≤ (d:ℝ)^2 := by
    rw [show (2:ℝ)*(b:ℝ) = ((2*b : ℕ):ℝ) by push_cast; rfl]
    rw [← Nat.cast_sub (show 2*b≤d by omega)]; exact_mod_cast h₂
  constructor
  · linarith
  · apply le_trans (b := (50/49:ℝ)*d) <;> try linarith
    apply le_of_mul_le_mul_right (a := (d:ℝ)) _ hD
    have hh := mul_le_mul_of_nonneg_left hb' (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)
    nlinarith

/-- A near-squared quotient and the rounded group certificate cannot exist at a midpoint. -/
theorem midpoint_impossible {t k N d b j : ℕ} (ht : 0<t) (hN : 0<N)
    (hl : (9/10:ℝ)*midOrder t k ≤ (t:ℝ)*N)
    (hr : (t:ℝ)*N ≤ (11/10:ℝ)*midOrder t k)
    (hd₁ : (95/100:ℝ)*Real.sqrt N ≤ d) (hd₂ : (d:ℝ) ≤ (105/100:ℝ)*Real.sqrt N)
    (hb : 100*b ≤ d) (h₁ : d-b ≤ 2^j) (h₂ : 2^j*(d-2*b) ≤ d^2) : False := by
  have ⟨h₁', h₂'⟩ := dyadic_of_group hN hd₁ hd₂ hb h₁ h₂
  apply no_dyadic_root ht (Real.sqrt_nonneg _) (Real.mul_self_sqrt (Nat.cast_nonneg N)) hl hr h₁' h₂'

/-- Numerical certificate provided by a large forbidden-graph-free host: a quotient whose
padded local Latin table has a correction group of power-of-two order. -/
structure OrderCertificate (n t : ℕ) where
  N : ℕ
  d : ℕ
  b : ℕ
  j : ℕ
  N_pos : 0 < N
  quotient_lo : (9/10:ℝ)*n ≤ (t:ℝ)*N
  quotient_hi : (t:ℝ)*N ≤ (11/10:ℝ)*n
  padded_lo : (95/100:ℝ)*Real.sqrt N ≤ d
  padded_hi : (d:ℝ) ≤ (105/100:ℝ)*Real.sqrt N
  small : 100*b ≤ d
  group_lo : d-b ≤ 2^j
  group_hi : 2^j*(d-2*b) ≤ d^2

theorem OrderCertificate.not_mid {t k : ℕ} (ht : 0<t) (C : OrderCertificate (midOrder t k) t) : False :=
  midpoint_impossible ht C.N_pos C.quotient_lo C.quotient_hi C.padded_lo C.padded_hi C.small
    C.group_lo C.group_hi

/-- A finite graph family need not be named in the final contradiction: *one* forbidden graph
with the stated construction and stability properties already contradicts the universal law. -/
theorem not_all_of_certificates {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hb : F.IsBipartite) (hedge : 2 ≤ F.edgeFinset.card) {t : ℕ} (ht : 2 ≤ t)
    (hpeak : Peak (fun n : ℕ => (extremalNumber n F:ℝ)) (3/2) (Real.sqrt (t-1:ℕ)/2))
    {ε : ℝ} (he : 1 ≤ ε*t) (he' : ε < 1)
    (hcert : ∀ K : ℝ, 0<K → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), F.Free G →
      (∀ v, (G.degree v:ℝ) ≤ K*Real.sqrt n) →
      (1-ε)*n*Real.sqrt ((t:ℝ)*n) ≤ 2*(G.edgeFinset.card:ℝ) → Nonempty (OrderCertificate n t)) :
    ¬ UniversalLaw := by
  intro hall
  obtain ⟨K,hK,hG⟩ := near_hosts hall hb hedge ht hpeak he he'
  have hmid := (tendsto_midOrder (t:=t) (by omega)).eventually (hG.and (hcert K hK))
  rcases hmid.exists with ⟨k, ⟨⟨G,hF,hD,heG⟩,h⟩⟩
  exact (h G hF hD heG).elim (OrderCertificate.not_mid (by omega))

end Erdos713.Endpoint
