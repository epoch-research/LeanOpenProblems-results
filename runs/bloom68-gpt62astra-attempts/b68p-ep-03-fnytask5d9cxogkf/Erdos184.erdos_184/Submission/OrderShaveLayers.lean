import Submission.OrderShaveEdges

/-! Robust threshold-growth layers inside a piece without a sparse cut. -/
namespace EG.OrderTools
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

def Expands (E : Ed V) (S : Finset V) (s : ℕ) : Prop := ∀ X ⊆ S,
  min X.card (S \ X).card * s ≤ cross E X (S \ X)

theorem min_nbr {E : Ed V} {S : Finset V} {s : ℕ} (he : Expands E S s)
    (hn : 2 ≤ S.card) {v : V} (hv : v ∈ S) : s ≤ (nbr E v ∩ S).card := by
  have hY : S \ S.erase v = {v} := by ext w; simp; grind
  have hX : 1 ≤ (S.erase v).card := by rw [card_erase_of_mem hv]; omega
  have h := he (S.erase v) (erase_subset ..)
  rw [hY,card_singleton,min_eq_right hX,one_mul] at h
  simp only [cross,sum_singleton] at h
  exact h.trans (card_le_card (inter_subset_inter_left (erase_subset ..)))

def rich (E : Ed V) (S X : Finset V) (t : ℕ) := (S \ X).filter (fun v => t ≤ (nbr E v ∩ X).card)

def layers (E : Ed V) (S : Finset V) (t : ℕ) (a : V) : ℕ → Finset V
  | 0 => nbr E a ∩ S
  | i+1 => layers E S t a i ∪ rich E S (layers E S t a i) t

theorem layers_step (E : Ed V) (S : Finset V) (t : ℕ) (a : V) (i : ℕ) :
    layers E S t a i ⊆ layers E S t a (i+1) := subset_union_left

theorem layers_sub (E : Ed V) (S : Finset V) (t : ℕ) (a : V) (i : ℕ) :
    layers E S t a i ⊆ S := by
  induction i with
  | zero => exact inter_subset_right
  | succ i ih => exact union_subset ih ((filter_subset ..).trans sdiff_subset)

private theorem growth {E : Ed V} {S X : Finset V} {s t : ℕ} (he : Expands E S s)
    (hn : 2 ≤ S.card) (hsub : X ⊆ S) (hx : s ≤ X.card)
    (ht : 2*t ≤ s) (hd : 4*(S.card*t) < s*s) (hproper : X ∪ rich E S X t ≠ S) :
    t ≤ (rich E S X t).card := by
  classical
  let Y := S \ X
  let P := rich E S X t
  have hPY : P ⊆ Y := filter_subset ..
  have hPS : P ⊆ S := hPY.trans sdiff_subset
  have hsub' : X ∪ P ⊆ S := union_subset hsub hPS
  obtain ⟨z,hzS,hz⟩ := Finset.ssubset_iff_of_subset hsub' |>.mp (hsub'.ssubset_of_ne hproper)
  obtain ⟨hzX,hzP⟩ := not_or.mp (fun h => hz (mem_union.mpr h))
  have hzY : z ∈ Y := mem_sdiff.mpr ⟨hzS,hzX⟩
  have hzdeg : ¬ t ≤ (nbr E z ∩ X).card := fun h => hzP (mem_filter.mpr ⟨hzY,h⟩)
  have hdeg := min_nbr he hn hzS
  have hbound : nbr E z ∩ S ⊆ (nbr E z ∩ X) ∪ Y := by intro w hw; simp only [Y,mem_inter,mem_union,mem_sdiff] at *; tauto
  have hc := (card_le_card hbound).trans (card_union_le _ _)
  have hmin : s ≤ 2 * min X.card Y.card := by omega
  have hy : Y.card ≤ S.card := card_le_card sdiff_subset
  let f := fun v => (nbr E v ∩ X).card
  have hlo : ∑ v ∈ Y \ P, f v ≤ (Y \ P).card*t := by
    apply (Finset.sum_le_sum (g := fun _ => t) ?_).trans_eq (by simp)
    intro v hv; obtain ⟨hvy,hvp⟩ := mem_sdiff.mp hv
    exact le_of_lt (lt_of_not_ge (fun h => hvp (mem_filter.mpr ⟨hvy,h⟩)))
  have hhi : ∑ v ∈ P, f v ≤ P.card*S.card := by
    apply (Finset.sum_le_sum (g := fun _ => S.card) ?_).trans_eq (by simp)
    intro v _; exact card_le_card (inter_subset_right.trans hsub)
  have hcr : cross E X Y ≤ S.card*t + P.card*S.card := by
    change (∑ v ∈ Y, f v) ≤ _
    rw [← sum_sdiff hPY]; exact Nat.add_le_add
      (hlo.trans (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hy))) hhi
  by_contra! h
  change P.card < t at h
  have hlow := he X hsub
  change min X.card Y.card * s ≤ cross E X Y at hlow
  have htop : cross E X Y ≤ 2*(S.card*t) := by
    have h' := Nat.mul_le_mul_right S.card h.le
    rw [Nat.mul_comm t] at h'
    omega
  have hmult := Nat.mul_le_mul_right s hmin
  rw [Nat.mul_assoc] at hmult
  omega

/-- Each nonterminal layer gains `t` vertices, so the quantified stopping time is finite. -/
theorem layers_full {E : Ed V} {S : Finset V} {s t L : ℕ} (he : Expands E S s)
    (hn : 2 ≤ S.card) (ht : 2*t ≤ s) (hd : 4*(S.card*t) < s*s)
    (hL : S.card < L*t) {a : V} (ha : a ∈ S) : layers E S t a L = S := by
  let B := layers E S t a
  have hh (i : ℕ) : s ≤ (B i).card := by
    induction i with
    | zero => exact min_nbr he hn ha
    | succ i ih => exact ih.trans (card_le_card (layers_step ..))
  have hh' (i : ℕ) : B i ≠ S → i*t ≤ (B i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro h
      have hprev : B i ≠ S := fun heq => h (Subset.antisymm (layers_sub ..) (heq ▸ layers_step E S t a i))
      have hg := growth he hn (layers_sub E S t a i) (hh i) ht hd h
      have hdis : Disjoint (B i) (rich E S (B i) t) := disjoint_sdiff.mono_right (filter_subset ..)
      change (i+1)*t ≤ ((B i) ∪ rich E S (B i) t).card
      rw [card_union_of_disjoint hdis,Nat.succ_mul]
      exact Nat.add_le_add (ih hprev) hg
  by_contra h
  exact (not_le_of_gt hL) ((hh' L h).trans (card_le_card (layers_sub ..)))

end EG.OrderTools
