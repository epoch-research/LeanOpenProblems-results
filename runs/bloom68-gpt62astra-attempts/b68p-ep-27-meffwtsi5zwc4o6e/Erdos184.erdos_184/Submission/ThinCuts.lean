import Submission.ThinRouter

/-! Recursing on sparse cuts: a crossing edge charged to the smaller side
pays at most once per binary order scale at either endpoint. -/
namespace EG.Thin
open SimpleGraph

lemma omitted_cross {S A : VS} {E : ES} (h : Valid S E) :
    (E \ (onV E A ∪ onV E (S \ A))).card ≤ cross E A (S \ A) := by
  let B := S \ A
  let star := fun y : ℕ ↦ (nb E y A).image (fun z ↦ s(y,z))
  have inc : E \ (onV E A ∪ onV E B) ⊆ B.biUnion star := by
    intro e; induction e using Sym2.inductionOn with | hf x y =>
      intro he
      obtain ⟨he, nh⟩ := Finset.mem_sdiff.mp he
      have hxy := ends h he
      have mem (y z : ℕ) (hy : y ∈ B) (hz : z ∈ A) (he : s(y,z) ∈ E) : s(y,z) ∈ B.biUnion star :=
        Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, he⟩, rfl⟩⟩
      simp only [onV, Finset.mem_union, Finset.mem_filter, he, true_and, Sym2.toFinset_mk_eq,
        Finset.insert_subset_iff, Finset.singleton_subset_iff, not_or] at nh
      have hx : x ∈ S := hxy (by simp)
      have hy : y ∈ S := hxy (by simp)
      by_cases hxa : x ∈ A
      · rw [Sym2.eq_swap]; exact mem y x (Finset.mem_sdiff.mpr ⟨hy, fun h ↦ nh.1 ⟨hxa,h⟩⟩) hxa (Sym2.eq_swap ▸ he)
      · have hxb : x ∈ B := Finset.mem_sdiff.mpr ⟨hx, hxa⟩
        exact mem x y hxb (by by_contra hya; exact nh.2 ⟨hxb, Finset.mem_sdiff.mpr ⟨hy, hya⟩⟩) he
  exact (Finset.card_le_card inc).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))

private lemma splitLog (a c k : ℕ) (ha : 0 < a) (hc : 0 < c) :
    min a c*k + a*k*Nat.log 2 a + c*k*Nat.log 2 c ≤ (a+c)*k*Nat.log 2 (a+c) := by
  wlog h : a ≤ c generalizing a c
  · simpa [min_comm, add_comm, add_left_comm, add_assoc] using this c a hc ha (by omega)
  have h₁ := Nat.log_mono_right (b := 2) (by omega : a*2 ≤ a+c)
  rw [Nat.log_mul_base (by decide) ha.ne'] at h₁
  have h₂ := Nat.log_mono_right (b := 2) (by omega : c ≤ a+c)
  rw [min_eq_left h]
  calc _ = a*k*(Nat.log 2 a+1) + c*k*Nat.log 2 c := by ring
       _ ≤ a*k*Nat.log 2 (a+c) + c*k*Nat.log 2 (a+c) := Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
       _ = _ := by ring

private lemma cutAux (k b : ℕ) (loc : ∀ (S : VS) (E : ES), Valid S E → S.card ≤ b^100 → Expands b S E →
    ∃ J ⊆ E, cost (E \ J) ≤ 4*S.card ∧ J.card ≤ S.card*k)
    (S : VS) (E : ES) (hv : Valid S E) (hn : S.card ≤ b^100) :
    ∃ J ⊆ E, cost (E \ J) ≤ 4*S.card ∧ J.card ≤ S.card*k + S.card*b^96*Nat.log 2 S.card := by
  by_cases h : Expands b S E
  · obtain ⟨J, hj, hc, hr⟩ := loc S E hv hn h; exact ⟨J, hj, hc, by omega⟩
  unfold Expands at h; push Not at h; obtain ⟨A, ha, hcut⟩ := h
  let B := S \ A; let F := onV E A; let G := onV E B
  have hb : B ⊆ S := Finset.sdiff_subset
  have hs : B.card + A.card = S.card := Finset.card_sdiff_add_card_eq_card ha
  change cross E A B < min A.card B.card * b^96 at hcut
  have hmin : 0 < min A.card B.card := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hcut)
  have ha' : A.card < S.card := by omega
  have hb' : B.card < S.card := by omega
  obtain ⟨J, hj, hcj, hrj⟩ := cutAux k b loc A F (onV_valid hv A) (ha'.le.trans hn)
  obtain ⟨L, hl, hcl, hrl⟩ := cutAux k b loc B G (onV_valid hv B) (hb'.le.trans hn)
  let P := (F \ J) ∪ (G \ L)
  have hd : Disjoint F G := by
    apply Finset.disjoint_left.mpr; intro e he hg
    induction e using Sym2.inductionOn with | hf x y =>
      have h₁ := (Finset.mem_filter.mp he).2 (show x ∈ s(x,y).toFinset by simp)
      have h₂ := (Finset.mem_filter.mp hg).2 (show x ∈ s(x,y).toFinset by simp)
      exact (Finset.mem_sdiff.mp h₂).2 h₁
  have hP : P ⊆ E := Finset.union_subset (Finset.sdiff_subset.trans (onV_sub ..)) (Finset.sdiff_subset.trans (onV_sub ..))
  have eqn : E \ (E \ P) = P := by ext e; simp; exact fun h ↦ hP h
  refine ⟨E \ P, Finset.sdiff_subset, ?_, ?_⟩
  · rw [eqn]; exact (cost_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)).trans (by omega)
  · have inc : E \ P ⊆ (E \ (F ∪ G)) ∪ J ∪ L := by intro e; simp [P]; tauto
    have h₁ := Finset.card_le_card inc
    have h₂ := Finset.card_union_le ((E \ (F ∪ G)) ∪ J) L
    have h₃ := Finset.card_union_le (E \ (F ∪ G)) J
    have h₄ : (E \ (F ∪ G)).card ≤ cross E A B := omitted_cross hv
    have hl := splitLog A.card B.card (b^96) (by omega) (by omega)
    rw [Nat.add_comm A.card B.card, hs] at hl
    have hk := congrArg (· * k) hs; simp only [Nat.add_mul] at hk; omega
termination_by S.card

lemma cutReduce {b : ℕ} (hb : 2000 ≤ b) (loc : ∀ (S : VS) (E : ES), Valid S E → S.card ≤ b^100 → Expands b S E →
    ∃ J ⊆ E, cost (E \ J) ≤ 4*S.card ∧ J.card ≤ S.card*(2*b^99))
    (S : VS) (E : ES) (hv : Valid S E) (hn : S.card ≤ b^100) :
    ∃ J ⊆ E, cost (E \ J) ≤ 4*S.card ∧ J.card ≤ S.card*(3*b^99) := by
  obtain ⟨J, hJ, hc, hr⟩ := cutAux _ b loc S E hv hn
  have hb' : 1 ≤ b := by omega
  have hlog : Nat.log 2 S.card ≤ 100*b := by
    apply (Nat.log_mono_right hn).trans
    apply Nat.le_of_lt_succ
    apply Nat.log_lt_of_lt_pow (pow_ne_zero _ (by omega))
    have hh : b^100 ≤ (2^b)^100 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    rw [← pow_mul, Nat.mul_comm b] at hh
    exact hh.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hbill : b^96*Nat.log 2 S.card ≤ b^99 := calc
    _ ≤ b^96*(100*b) := Nat.mul_le_mul_left _ hlog
    _ = 100*b^97 := by ring
    _ ≤ _ := coeff_pow hb' (by omega) (by decide)
  refine ⟨J, hJ, hc, hr.trans ?_⟩
  rw [Nat.mul_assoc S.card]; nlinarith only [Nat.mul_le_mul_left S.card hbill]

end EG.Thin
