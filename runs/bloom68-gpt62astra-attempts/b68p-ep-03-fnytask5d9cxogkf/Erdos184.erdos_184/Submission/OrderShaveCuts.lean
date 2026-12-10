import Submission.OrderShaveLayers

/-! Recursively split sparse cuts. Charge the crossing edges to the smaller side; its
vertices gain at least one in the binary-logarithm potential. -/
namespace EG.OrderTools
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem log_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simp only [Nat.log2_eq_log_two]; exact Nat.log_monotone h

private theorem log_weight' {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    a + a*a.log2 + b*b.log2 ≤ (a+b)*(a+b).log2 := by
  have hx : a.log2+1 ≤ (a+b).log2 := by rw [← Nat.log2_two_mul ha.ne']; exact log_mono (by omega)
  have hy : b.log2 ≤ (a+b).log2 := log_mono (by omega)
  have hh := Nat.add_le_add (Nat.mul_le_mul_left a hx) (Nat.mul_le_mul_left b hy)
  nlinarith only [hh]

private theorem log_weight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    min a b + a*a.log2 + b*b.log2 ≤ (a+b)*(a+b).log2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact log_weight' ha h
  · rw [min_eq_right h]; have hh := log_weight' hb h; rw [Nat.add_comm b a] at hh; omega

/-- A uniform estimate on expanding pieces suffices. This version keeps the charge for
sparse cuts separate from the per-piece residue. -/
theorem split_cuts {n s k b : ℕ} (leaf : ∀ (S : Finset V) (E : Ed V), Simple E → On E S →
    S.card ≤ n → Expands E S s → ∃ G ⊆ E, Pay G (k*S.card) ∧ (E \ G).card ≤ b*S.card)
    (S : Finset V) (E : Ed V) (hs : Simple E) (hon : On E S) (hn : S.card ≤ n) :
    ∃ G ⊆ E, Pay G (k*S.card) ∧ (E \ G).card ≤ (b+s*S.card.log2)*S.card := by
  classical
  by_cases hex : Expands E S s
  · obtain ⟨G,hG,hpay,hc⟩ := leaf S E hs hon hn hex
    exact ⟨G,hG,hpay,hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · simp only [Expands,not_forall,not_le] at hex
    obtain ⟨X,hX,hcross⟩ := hex
    let Y := S \ X
    let E₁ := inside E X
    let E₂ := inside E Y
    have hY : Y ⊆ S := sdiff_subset
    have hsize : Y.card + X.card = S.card := card_sdiff_add_card_eq_card hX
    change cross E X Y < min X.card Y.card * s at hcross
    have hposX : 0 < X.card := by by_contra! h; simp [show X.card = 0 by omega] at hcross
    have hposY : 0 < Y.card := by by_contra! h; simp [show Y.card = 0 by omega] at hcross
    have hXlt : X.card < S.card := by omega
    have hYlt : Y.card < S.card := by omega
    have h₁ : E₁ ⊆ E := filter_subset ..
    have h₂ : E₂ ⊆ E := filter_subset ..
    obtain ⟨G₁,hG₁,p₁,l₁⟩ := split_cuts leaf X E₁ (fun v hv => hs v (h₁ hv)) (inside_on E X) (hXlt.le.trans hn)
    obtain ⟨G₂,hG₂,p₂,l₂⟩ := split_cuts leaf Y E₂ (fun v hv => hs v (h₂ hv)) (inside_on E Y) (hYlt.le.trans hn)
    have hsep : Disjoint E₁ E₂ := by
      apply Finset.disjoint_left.mpr; intro e he ho
      induction e using Sym2.ind with | h a v =>
        exact (mem_sdiff.mp (mem_inside.mp ho).2.1).2 (mem_inside.mp he).2.1
    refine ⟨G₁ ∪ G₂,union_subset (hG₁.trans h₁) (hG₂.trans h₂),
      (p₁.add p₂ (hsep.mono hG₁ hG₂)).mono (by rw [← Nat.mul_add, Nat.add_comm X.card, hsize]),?_⟩
    have hrem : E \ (G₁ ∪ G₂) ⊆ (E \ (E₁ ∪ E₂)) ∪ ((E₁ \ G₁) ∪ (E₂ \ G₂)) := by
      intro e; simp; tauto
    have hcut : (E \ (E₁ ∪ E₂)).card ≤ min X.card Y.card*s := (cut_bound hon).trans hcross.le
    have ham := Nat.mul_le_mul_left s (log_weight hposX hposY)
    refine (card_le_card hrem).trans ((card_union_le _ _).trans ?_)
    have hsum := Nat.add_le_add hcut ((card_union_le _ _).trans (Nat.add_le_add l₁ l₂))
    refine hsum.trans ?_
    rw [← hsize, Nat.add_comm Y.card X.card]
    nlinarith only [ham]
termination_by S.card

end EG.OrderTools
