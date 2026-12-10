import Submission.Rich

/-! Deterministic multihitting of a finite test family. The phase proof charges a
fixed amount of progress per greedy point until the number of missed tests is halved. -/

namespace EG184.Pools
open Finset

variable {V : Type*} [DecidableEq V]

/-- Tests still missed after choosing `H`. -/
private def missed (F : Finset (Finset V)) (H : Finset V) :=
  F.filter fun T => Disjoint T H

/-- The most popular available point hits at least a `1/b` fraction of the family. -/
private theorem popular (F : Finset (Finset V)) (A : Finset V) {m b : ℕ}
    (hm : 0 < m) (hA : A.card ≤ b*m) (hF : F.Nonempty)
    (ht : ∀ T ∈ F, m ≤ (A ∩ T).card) :
    ∃ v ∈ A, F.card ≤ b * (F.filter (fun T => v ∈ T)).card := by
  obtain ⟨T,hT⟩ := hF
  have hne : A.Nonempty := (card_pos.mp (hm.trans_le (ht T hT))).mono inter_subset_left
  let hits (v : V) := (F.filter (fun T => v ∈ T)).card
  obtain ⟨v,hv,hmax⟩ := exists_max_image A hits hne
  have dc : F.card * m ≤ A.card * hits v := by
    apply card_mul_le_card_mul (fun (T : Finset V) w => w ∈ T) _ hmax
    intro T hT
    simpa only [bipartiteAbove, ← filter_mem_eq_inter] using ht T hT
  refine ⟨v,hv,Nat.le_of_mul_le_mul_right (c := m) ?_ hm⟩
  exact dc.trans ((Nat.mul_le_mul_right _ hA).trans_eq (by dsimp [hits]; ring))

/-- With `k` steps left, the excess over the target is charged at `a` per step,
in units scaled by `b`. No probabilistic hitting lemma or logarithm is needed. -/
private theorem greedyPhase (A : Finset V) {m b a : ℕ} (hm : 0 < m)
    (ha : 0 < a) (hA : A.card ≤ b*m) (k : ℕ) (F : Finset (Finset V))
    (ht : ∀ T ∈ F, m ≤ (A ∩ T).card) (hbudget : b*F.card < b*a + k*a) :
    ∃ H ⊆ A, H.card ≤ k ∧ (missed F H).card < a := by
  induction k generalizing F with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    simpa [missed] using (Nat.lt_of_mul_lt_mul_left (by simpa using hbudget : b*F.card < b*a))
  | succ k ih =>
    by_cases done : F.card < a
    · exact ⟨∅,empty_subset _,by simp,by simpa [missed] using done⟩
    have hFa : a ≤ F.card := Nat.le_of_not_gt done
    obtain ⟨v,hv,hpop⟩ := popular F A hm hA (card_pos.mp (ha.trans_le hFa)) ht
    let F' := F.filter (fun T => v ∉ T)
    have hc : (F.filter (fun T => v ∈ T)).card + F'.card = F.card :=
      card_filter_add_card_filter_not ..
    have hsum := congrArg (b * ·) hc
    rw [Nat.mul_add] at hsum
    have hstep := hFa.trans hpop
    rw [Nat.succ_mul] at hbudget
    obtain ⟨H,hHA,hH,hmiss⟩ := ih F' (fun T hT => ht T (filter_subset _ _ hT)) (by omega)
    refine ⟨insert v H,insert_subset hv hHA,(card_insert_le ..).trans (by omega),?_⟩
    have he : missed F (insert v H) = missed F' H := by
      ext T
      simp only [missed,F',mem_filter,disjoint_insert_right,and_assoc]
    rwa [he]

/-- One greedy hitting set in `A`. `b` bounds the ratio of available order to
minimum available test size; `ell` is any strict dyadic bound on the family size. -/
theorem single_hit (A : Finset V) {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hA : A.card ≤ b*m) (ell : ℕ) (F : Finset (Finset V))
    (ht : ∀ T ∈ F, m ≤ (A ∩ T).card) (hF : F.card < 2^ell) :
    ∃ H ⊆ A, H.card ≤ b*ell ∧ ∀ T ∈ F, (T ∩ H).Nonempty := by
  induction ell generalizing F with
  | zero =>
    have he : F = ∅ := card_eq_zero.mp (by simpa using hF)
    subst F
    exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ ell ih =>
    have budget : b*F.card < b*2^ell + b*2^ell := calc
      _ < b*2^(ell+1) := Nat.mul_lt_mul_of_pos_left hF hb
      _ = _ := by rw [pow_succ]; ring
    obtain ⟨H,hHA,hH,hmiss⟩ := greedyPhase A hm (show 0 < 2^ell by positivity) hA b F ht budget
    obtain ⟨K,hKA,hK,hhit⟩ := ih (missed F H)
      (fun T hT => ht T (filter_subset _ _ hT)) hmiss
    refine ⟨H ∪ K,union_subset hHA hKA,(card_union_le ..).trans ?_,?_⟩
    · rw [Nat.mul_succ]; omega
    intro T hT
    by_cases h : Disjoint T H
    · exact (hhit T (mem_filter.mpr ⟨hT,h⟩)).mono (inter_subset_inter_left subset_union_right)
    · exact (not_disjoint_iff_nonempty_inter.mp h).mono (inter_subset_inter_left subset_union_left)

/-- Repeat the single-hit construction, paying for the previously occupied set
`D` and all rounds out of half of each test. -/
theorem multi_hit [Fintype V] (F : Finset (Finset V)) (D : Finset V) {m b ell : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hn : Fintype.card V ≤ b*m) (hF : F.card < 2^ell)
    (hsize : ∀ T ∈ F, 2*m ≤ T.card) (q : ℕ) (hroom : D.card + q*(b*ell) ≤ m) :
    ∃ U : Finset V, Disjoint D U ∧ U.card ≤ q*(b*ell) ∧ ∀ T ∈ F, q ≤ (T ∩ U).card := by
  induction q with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ q ih =>
    rw [Nat.succ_mul] at hroom ⊢
    obtain ⟨U,hDU,hU,hcov⟩ := ih (by omega)
    let A := (D ∪ U)ᶜ
    have hused : (D ∪ U).card ≤ m := (card_union_le ..).trans (by omega)
    have havail (T) (hT : T ∈ F) : m ≤ (A ∩ T).card := by
      have he : A ∩ T = T \ (D ∪ U) := by ext v; simp only [A,mem_inter,mem_compl,mem_sdiff]; tauto
      rw [he]
      have h : T.card ≤ (T \ (D ∪ U)).card + (D ∪ U).card := card_le_card_sdiff_add_card
      have := hsize T hT
      omega
    obtain ⟨H,hHA,hH,hHit⟩ := single_hit A hm hb ((card_le_univ A).trans hn) ell F havail hF
    have hdis : Disjoint (D ∪ U) H := disjoint_compl_right.mono_right hHA
    have hUH := hdis.mono_left (subset_union_right (s₁ := D) (s₂ := U))
    refine ⟨U ∪ H, disjoint_union_right.mpr ⟨hDU,hdis.mono_left subset_union_left⟩,
      (card_union_le ..).trans (by omega),?_⟩
    intro T hT
    rw [inter_union_distrib_left,card_union_of_disjoint (hUH.mono inter_subset_right inter_subset_right)]
    have := card_pos.mpr (hHit T hT)
    have := hcov T hT
    omega

/-- Two disjoint `q`-fold hitters of the same family, with a joint size budget. -/
theorem two_multihits [Fintype V] (F : Finset (Finset V)) {m b ell q : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hn : Fintype.card V ≤ b*m) (hF : F.card < 2^ell)
    (ht : ∀ T ∈ F, 2*m ≤ T.card) (hroom : 2*(q*(b*ell)) ≤ m) :
    ∃ U₁ U₂ : Finset V, Disjoint U₁ U₂ ∧ U₁.card + U₂.card ≤ 2*(q*(b*ell)) ∧
      (∀ T ∈ F, q ≤ (T ∩ U₁).card) ∧ ∀ T ∈ F, q ≤ (T ∩ U₂).card := by
  obtain ⟨U,_,hU,hitU⟩ := multi_hit F ∅ hm hb hn hF ht q (by simp; omega)
  obtain ⟨W,hUW,hW,hitW⟩ := multi_hit F U hm hb hn hF ht q (by omega)
  exact ⟨U,W,hUW,by omega,hitU,hitW⟩

end EG184.Pools
