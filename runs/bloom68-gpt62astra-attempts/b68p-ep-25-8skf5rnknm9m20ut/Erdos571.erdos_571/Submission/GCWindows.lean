import Submission.GCPaths

/-! Counting paths containing a specified set of words at a specified offset. -/
namespace E571.GC
open SimpleGraph Finset Function
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Paths whose window at `(i,j)` belongs to `W`. -/
noncomputable def hits {n : ℕ} (i j : ℕ) (h : i+j ≤ n) (W : Finset (Seq V j)) :=
  open Classical in (paths G n).filter fun p ↦ win p i j h ∈ W

@[simp] theorem mem_hits {n i j : ℕ} {h : i+j ≤ n} {W : Finset (Seq V j)} {p : Seq V n} :
    p ∈ hits G i j h W ↔ Path G p ∧ win p i j h ∈ W := by
  classical
  simp [hits]

variable [DecidableRel G.Adj]

/-- Forgetting an endpoint costs at most the maximum degree: in each fiber we
record the omitted vertex in the neighbor finset of its retained anchor. -/
private theorem forget_endpoint {α β : Type*} {S : Finset α} {T : Finset β} {b : ℕ}
    (hb : ∀ v, G.degree v ≤ b) (f : α → β) (v : α → V) (anchor : β → V)
    (hf : (S : Set α).MapsTo f T) (ha : ∀ p ∈ S, G.Adj (anchor (f p)) (v p))
    (hu : ∀ p q, f p = f q → v p = v q → p = q) : S.card ≤ T.card*b := by
  classical
  have bound (q : β) : (S.filter fun p ↦ f p = q).card ≤ b := by
    apply le_trans ?_ (hb (anchor q))
    change _ ≤ (G.neighborFinset (anchor q)).card
    apply card_le_card_of_injOn v
    · intro p hp
      obtain ⟨hpS, he⟩ := mem_filter.mp hp
      rw [← he]
      exact (G.mem_neighborFinset ..).mpr (ha p hpS)
    · intro p hp p' hp' he
      exact hu p p' ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) he
  calc S.card = ∑ q ∈ T, (S.filter fun p ↦ f p = q).card := card_eq_sum_card_fiberwise hf
       _ ≤ ∑ _ ∈ T, b := sum_le_sum fun q _ ↦ bound q
       _ = _ := by simp

/-- Both the steps to the left and the steps to the right of the window
have at most `b` choices each. In particular this applies to a singleton `W`. -/
theorem hits_bound {b : ℕ} (hb : ∀ v, G.degree v ≤ b) {j : ℕ} (W : Finset (Seq V j))
    (n i : ℕ) (h : i+j ≤ n) : (hits G i j h W).card ≤ W.card * b^(n-j) := by
  classical
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases he : n = j
    · subst n
      obtain rfl : i = 0 := by omega
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact card_le_card fun p hp ↦ by simpa only [win_all] using ((mem_hits G).mp hp).2
    · obtain ⟨t, rfl⟩ : ∃ t, n = t+1 := ⟨n-1, by omega⟩
      have hj : j ≤ t := by omega
      have step (a : ℕ) (h' : a+j ≤ t)
          (hle : (hits G i j h W).card ≤ (hits G a j h' W).card * b) :
          (hits G i j h W).card ≤ W.card * b^(t+1-j) := calc
        _ ≤ (hits G a j h' W).card * b := hle
        _ ≤ (W.card * b^(t-j))*b := Nat.mul_le_mul_right _ (ih t (by omega) a h')
        _ = _ := by rw [show t+1-j = (t-j)+1 by omega, pow_succ, mul_assoc]
      cases i with
      | zero =>
        apply step 0 (by omega)
        let f (p : Seq V (t+1)) := win p 0 t (by omega)
        apply forget_endpoint G hb f (fun p ↦ p (.last (t+1))) (fun q ↦ q (.last t))
        · intro p hp
          obtain ⟨hp, hw⟩ := (mem_hits G).mp hp
          apply (mem_hits G).mpr
          exact ⟨path_win hp .., by simpa only [f, win_win, Nat.zero_add] using hw⟩
        · intro p hp
          have eq : f p (.last t) = p (Fin.last t).castSucc :=
            congrArg p (Fin.ext (Nat.zero_add t))
          rw [eq]
          exact ((mem_hits G).mp hp).1.2 (.last t)
        · intro p q he hv
          exact HE.init_ext hv he
      | succ a =>
        apply step a (by omega)
        let f (p : Seq V (t+1)) := win p 1 t (by omega)
        apply forget_endpoint G hb f (fun p ↦ p 0) (fun q ↦ q 0)
        · intro p hp
          obtain ⟨hp, hw⟩ := (mem_hits G).mp hp
          apply (mem_hits G).mpr
          refine ⟨path_win hp .., ?_⟩
          have eq : win (f p) a j (by omega) = win p (a+1) j h := by
            funext u; exact congrArg p (Fin.ext (by change 1+(a+u.val) = a+1+u.val; omega))
          rwa [eq]
        · intro p hp
          exact (((mem_hits G).mp hp).1.2 0).symm
        · intro p q he hv
          exact HE.tail_ext hv he

end E571.GC
