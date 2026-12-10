import Submission.PowerGraph
import Submission.Ultra

/-! Transport rooted powers and polynomial graph embeddings through increasing finite fields. -/

open Filter SimpleGraph Function

namespace Erdos571.Lower
noncomputable section

private lemma constBool (x : ℕ → Bool) : ∃ b, ∀ᶠ i in lf, x i = b := by
  rcases uf.em (fun i => x i = false) with h | h
  · exact ⟨_, h⟩
  · exact ⟨true, h.mono fun _ => Bool.eq_true_of_not_eq_false⟩

def vLift {A C : Type} (m : ℕ → ℕ) (x : (i : ℕ) → HV A C (FF (m i))) : HV A C UK :=
  (Classical.choose (constBool fun i => (x i).1), fun d => liftHom m fun i => (x i).2 d)

private lemma vLift_fst {A C : Type} (m : ℕ → ℕ) (x : (i : ℕ) → HV A C (FF (m i))) :
    ∀ᶠ i in lf, (x i).1 = (vLift m x).1  := Classical.choose_spec (constBool (fun i => (x i).1))

lemma eventually_vert_of_eq {A C : Type} [Finite A] [Finite C] {m : ℕ → ℕ}
    {x y : (n : ℕ) → HV A C (FF (m n))} (h : vLift m x = vLift m y) :
    ∀ᶠ n in lf, x n = y n := by
  have eqs (d : Cds A C) : ∀ᶠ n in lf, (x n).2 d = (y n).2 d :=
    (liftHom_eq_iff _).mp (congrFun (congrArg Prod.snd h) d)
  filter_upwards [vLift_fst m x, vLift_fst m y, eventually_all.mpr eqs] with n hx hy hn
  exact Prod.ext (hx.trans ((congrArg Prod.fst h).trans hy.symm)) (funext hn)

private lemma site_vLift {A C : Type} {m : ℕ → ℕ} (x y : (n : ℕ) → HV A C (FF (m n))) :
    site (vLift m x) (vLift m y) = fun d => liftHom m (fun n => site (x n) (y n) d) := by
  funext d; cases d <;> rfl

lemma lift_oriented {A C L : Type} [Fintype A] [Fintype C] [Fintype L] [DecidableEq L]
    {m : ℕ → ℕ} (c : A × (L → Option (Pts A C)) → (i : ℕ) → FF (m i))
    (x y : (n : ℕ) → HV A C (FF (m n)))
    (h : ∀ᶠ n in lf, oriented (wordEval (fun i => c i n)) (x n) (y n)) :
    oriented (wordEval ((liftHom m) ∘ c)) (vLift m x) (vLift m y) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨n, hn, ht⟩ := (h.and (vLift_fst m x)).exists
    exact ht.symm.trans hn.1
  · obtain ⟨n, hn, ht⟩ := (h.and (vLift_fst m y)).exists
    exact ht.symm.trans hn.2.1
  · intro i
    rw [site_vLift]
    let s : Pts A C → (n : ℕ) → FF (m n) := fun d n => site (x n) (y n) d
    change wordEval ((liftHom m) ∘ c) ((liftHom m) ∘ s) i = liftHom m _
    rw [← map_wordEval, liftHom_eq_iff]
    filter_upwards [h] with n hn
    exact (map_wordEval (Pi.evalRingHom (fun i => FF (m i)) n) c s i).trans (hn.2.2 i)

lemma lift_adj {A C L : Type} [Fintype A] [Fintype C] [Fintype L] [DecidableEq L]
    {m : ℕ → ℕ} (c : A × (L → Option (Pts A C)) → (i : ℕ) → FF (m i))
    {x y : (n : ℕ) → HV A C (FF (m n))}
    (h : ∀ᶠ n in lf, (graphOf (wordEval (fun i => c i n))).Adj (x n) (y n)) :
    (graphOf (wordEval ((liftHom m) ∘ c))).Adj (vLift m x) (vLift m y) := by
  rcases Ultrafilter.eventually_or.mp h with h|h
  · exact .inl (lift_oriented _ _ _ h)
  · exact .inr (lift_oriented _ _ _ h)

def bud {R U : Type} (v : PowerV R U Branch) (n : ℕ) : PowerV R U (Prefix n) :=
  Sum.map id (Prod.map (fun j => projBranch j n) id) v

lemma bud_tag {R U : Type} (j : Branch) (v : R ⊕ U) (n : ℕ) :
    bud (tag j v) n = tag (projBranch j n) v := by cases v <;> rfl

lemma bud_eq {R U : Type} {v w : PowerV R U Branch} (h : ∀ᶠ n in lf, bud v n = bud w n) : v = w := by
  rcases v with v | ⟨i,v⟩ <;> rcases w with w | ⟨j,w⟩
  · obtain ⟨n, hn⟩ := h.exists; simpa [bud] using hn
  · obtain ⟨n, hn⟩ := h.exists; simp [bud] at hn
  · obtain ⟨n, hn⟩ := h.exists; simp [bud] at hn
  · have h' : ∀ᶠ n in lf, projBranch i n = projBranch j n ∧ v = w := by simpa [bud] using h
    exact congrArg Sum.inr (Prod.ext (eq_branch_of_eventually (h'.mono fun _ => And.left))
      h'.exists.choose_spec.2)

lemma bud_adj {R U : Type} {H : SimpleGraph (R ⊕ U)} {v w} (h : (power H Branch).Adj v w)
    (n : ℕ) : (power H (Prefix n)).Adj (bud v n) (bud w n) := by
  obtain ⟨j,x,y,ha, rfl,rfl⟩ := (power_adj_iff _ _).mp h
  simpa only [bud_tag] using tag_adj ha (projBranch j n)

lemma lift_power {A C L R U : Type} [Fintype A] [Fintype C] [Fintype L] [DecidableEq L]
    {m : ℕ → ℕ} (c : A × (L → Option (Pts A C)) → (i : ℕ) → FF (m i))
    (H : SimpleGraph (R ⊕ U))
    (hc : ∀ n, power H (Prefix n) ⊑ graphOf (wordEval fun i => c i n)) :
    power H Branch ⊑ graphOf (wordEval ((liftHom m) ∘ c)) := by
  let f n := (hc n).some
  let v (x : PowerV R U Branch) (n : ℕ) := f n (bud x n)
  refine ⟨⟨⟨fun x => vLift m (v x), fun {x y} h => lift_adj c (.of_forall fun n =>
      (f n).toHom.map_adj (bud_adj h n))⟩, ?_⟩⟩
  intro x y he
  exact bud_eq ((eventually_vert_of_eq he).mono fun n hn => (f n).injective hn)

open scoped Classical in
lemma dense_powers {A C L R U : Type} [Fintype A] [Fintype C] [Fintype L] [DecidableEq L]
    (H : SimpleGraph (R ⊕ U))
    (hobs : ∀ c : A × (L → Option (Pts A C)) → UK, AlgebraicIndependent F2 c →
      (power H Branch).Free (graphOf (wordEval c))) :
    ∃ p, ∀ᶠ m : ℕ in atTop, (2^m)^(Fintype.card A + Fintype.card C + Fintype.card C) ≤
      extremalNumber (2*(2^m)^(Fintype.card A + Fintype.card C)) (power H (Prefix p)) := by
  classical
  by_contra! h
  have hex (j : ℕ) : ∃ m, j+1 ≤ m ∧ extremalNumber (2*(2^m)^(Fintype.card A + Fintype.card C))
      (power H (Prefix j)) < (2^m)^(Fintype.card A + Fintype.card C + Fintype.card C) :=
    ((frequently_atTop.mp (h j)) (j+1))
  choose m hge hm using hex
  obtain ⟨c, hc⟩ := generic_coeffs m hge (A × (L → Option (Pts A C)))
  apply hobs _ hc
  apply lift_power c H
  intro j
  letI : Fintype (FF (m j)) := Fintype.ofFinite _
  have hq : Fintype.card (FF (m j)) = 2^(m j) := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 _ (by have := hge j; omega)]
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  apply lt_of_lt_of_le _ (card_graphOf_edges _)
  simpa only [card_HV, hq] using hm j

end
end Erdos571.Lower
