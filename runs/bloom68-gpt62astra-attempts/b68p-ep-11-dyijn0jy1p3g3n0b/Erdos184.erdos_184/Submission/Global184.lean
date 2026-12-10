import Submission.Global184Potential
import Submission.Global184Local
import Submission.Posa184

/-! # Global weighted Pósa reduction

`EG184.sparse_linear_bound` is unconditional. `EG184.global_linear_bound_of_dense`
uses the dense partition input only for the current vertex type; its constant
is nevertheless uniform. `EG184.global_linear_bound_of_uniform_dense` states
the corollary when that input is available on every finite type.

We induct on the number of edges, on the original support throughout. A
vertex of degree `d` has budget `B * weight d`: the first summand reserves `B`
for its eventual retirement, while a cycle can draw on its last two summands.
No preservation of a minimum-degree or density condition is assumed.
-/

namespace EG184
namespace Global

variable {V : Type*} {E : Finset (Sym2 V)} {S U : Finset V} {B : ℝ}

open scoped Classical in
private def Payable (E : Finset (Sym2 V)) (U : Finset V) (B : ℝ) : Prop :=
  ∃ F : Finset (Sym2 V), F ⊆ E ∧ F.Nonempty ∧
    bound F (B * (potential E U - potential (E \ F) U))

private theorem payable_of_retirement (hE : proper E) (hU : supported E U) (hB : 0 ≤ B)
    (hS : S.Nonempty) (ha : ∀ v ∈ S, (adj E v).Nonempty) (hret : Retires E S B) :
    Payable E U B := by
  classical
  obtain ⟨R,F,hRS,hthird,hFE,hcost,hstars⟩ := hret
  have hdeg (v : V) := adj_sub hE (Finset.sdiff_subset (s := E) (t := F)) v
  have hclear (v : V) (hv : v ∈ R) : adj (E \ F) v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact (Finset.mem_sdiff.mp ((mem_adj_iff (proper_sub hE Finset.sdiff_subset)).mp hw)).2
      (hstars v hv w (hdeg v hw))
  have hsave : (R.card : ℝ) ≤ potential E U - potential (E \ F) U := by
    rw [← mul_one (R.card : ℝ)]
    apply potential_drop (fun v => Finset.card_le_card (hdeg v)) (fun v hv => active_mem hE hU (ha v (hRS hv)))
    intro v hv
    rw [hclear v hv, Finset.card_empty, weight_zero, sub_zero]
    exact weight_active (Finset.card_pos.mpr (ha _ (hRS hv)))
  have hRN : R.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hS; omega)
  obtain ⟨v,hv⟩ := hRN
  obtain ⟨w,hw⟩ := ha v (hRS hv)
  exact ⟨F,hFE,⟨_,hstars v hv w hw⟩,bound_mono hcost (mul_le_mul_of_nonneg_left hsave hB)⟩

/-- Find one nonempty payable batch: a leaf, a Pósa cycle, or a retirement. -/
private theorem payable_step [Fintype V] (hE : proper E) (hU : supported E U) (hne : E.Nonempty)
    (hB : 3 ≤ B) (rule : HighRule E B) : Payable E U B := by
  classical
  have hB₀ : 0 ≤ B := by linarith only [hB]
  by_cases hmin : ∀ v, (adj E v).Nonempty → 2 ≤ (adj E v).card
  · obtain ⟨S,hS,ha,hs,p,hp,hpE,hSp⟩ := posa_endpoint_rotation E hE hne hmin
    by_cases low : 2 * (high E S).card ≤ S.card
    · have hsave := cycle_saves hE hS (fun v hv => active_mem hE hU (ha v hv)) hs low hp hpE hSp
      have hcost : 1 ≤ B * (potential E U - potential (E \ (edges p).toFinset) U) := calc
        1 = 3 * (1/3 : ℝ) := by norm_num
        _ ≤ _ := mul_le_mul hB hsave (by norm_num) hB₀
      have hf : (edges p).toFinset.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sdiff_empty, sub_self] at hsave
        norm_num at hsave
      exact ⟨_,hpE,hf,bound_mono (cycle_batch hp) hcost⟩
    · exact payable_of_retirement hE hU hB₀ hS ha (rule S hS hs (le_of_not_ge low))
  · push Not at hmin
    obtain ⟨v,hv,hsmall⟩ := hmin
    have h1 : (adj E v).card = 1 := by have := Finset.card_pos.mpr hv; omega
    exact payable_of_retirement hE hU hB₀ (Finset.singleton_nonempty v)
      (fun _ hx => (Finset.mem_singleton.mp hx) ▸ hv) (leaf_retirement hE h1 (by linarith only [hB]))

/-- The amortized induction, factored over a hereditary class and its local rule. -/
theorem weighted_partition [Fintype V] (P : Finset (Sym2 V) → Prop)
    (hered : ∀ {E F : Finset (Sym2 V)}, F ⊆ E → P E → P F) (hB : 3 ≤ B)
    (rule : ∀ E, proper E → P E → HighRule E B) (hE : proper E) (hU : supported E U) (hP : P E) :
    bound E (B * potential E U) := by
  classical
  suffices ∀ n (G : Finset (Sym2 V)), G.card = n → proper G → supported G U → P G →
      bound G (B * potential G U) from this E.card E rfl hE hU hP
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hcard hp hs hclass
    by_cases hne : G.Nonempty
    · obtain ⟨F,hFG,hFne,hbatch⟩ := payable_step hp hs hne hB (rule G hp hclass)
      have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hFG hFne)
      have hr := ih (G \ F).card (hlt.trans_eq hcard) (G \ F) rfl
        (proper_sub hp Finset.sdiff_subset) (supported_sub hs Finset.sdiff_subset) (hered Finset.sdiff_subset hclass)
      apply bound_mono (bound_restore hFG hr hbatch)
      exact le_of_eq (by ring)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
      apply bound_mono (bound_singles _)
      rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith only [hB]) (Finset.sum_nonneg (fun v _ => weight_nonneg (adj ∅ v).card))

theorem linear_of_rule [Fintype V] (P : Finset (Sym2 V) → Prop)
    (hered : ∀ {E F : Finset (Sym2 V)}, F ⊆ E → P E → P F) (hB : 3 ≤ B)
    (rule : ∀ E, proper E → P E → HighRule E B) (hE : proper E) (hU : supported E U) (hP : P E) :
    bound E ((B * weightCap) * U.card) := by
  apply bound_mono (weighted_partition P hered hB rule hE hU hP)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (potential_le E U) (by linarith only [hB])

theorem sparse_sub {F : Finset (Sym2 V)} (hF : F ⊆ E) (hsp : sparse E) : sparse F := by
  classical
  intro W
  have hsub : inside F W ⊆ inside E W := fun _ he =>
    Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hsp W)

end Global

universe u

/-- Exact partitions into linearly many cycles and edges for hereditary sparse
graphs. The constant depends on neither the graph nor its finite vertex type. -/
theorem sparse_linear_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] (E : Finset (Sym2 V)) (U : Finset V),
      proper E → supported E U → sparse E → bound E (C * U.card) := by
  obtain ⟨B,hB,rule⟩ := Global.sparse_high_rule.{u}
  refine ⟨B * Global.weightCap,mul_pos (by linarith only [hB]) Global.cap_pos,?_⟩
  intro V _ E U hp hs hsp
  exact Global.linear_of_rule sparse (fun hF => Global.sparse_sub hF) hB rule hp hs hsp

/-- A uniform constant for the unrestricted graph bound, conditional only on
the dense partition input for the current type. -/
theorem global_linear_bound_of_dense (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V], DenseBound V K → ∀ (E : Finset (Sym2 V)) (U : Finset V),
      proper E → supported E U → bound E (C * U.card) := by
  obtain ⟨B,hB,rule⟩ := Global.dense_high_rule.{u} K hK
  refine ⟨B * Global.weightCap,mul_pos (by linarith only [hB]) Global.cap_pos,?_⟩
  intro V _ dense E U hp hs
  exact Global.linear_of_rule (fun _ => True) (fun _ _ => trivial) hB
    (fun G hg _ => rule G hg dense) hp hs trivial

/-- In particular, a uniform dense theorem implies a uniform global theorem. -/
theorem global_linear_bound_of_uniform_dense (K : ℝ) (hK : 0 ≤ K)
    (dense : ∀ (V : Type u) [Fintype V], DenseBound V K) : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] (E : Finset (Sym2 V)) (U : Finset V),
      proper E → supported E U → bound E (C * U.card) := by
  obtain ⟨C,hC,H⟩ := global_linear_bound_of_dense.{u} K hK
  exact ⟨C,hC,fun {V} _ => H (dense V)⟩

end EG184
