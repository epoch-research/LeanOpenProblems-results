import FormalConjecturesUtil

/-! Encoding bounded degree tuple walks by initial vertex and free outgoing choices. -/

namespace Erdos713.BoolNet

open SimpleGraph Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V]

/-- The tuple is a walk of length `L`. -/
def tWalk (G : SimpleGraph V) {L : ℕ} (p : Fin (L+1) → V) : Prop :=
  ∀ k : Fin L, G.Adj (p k.castSucc) (p k.succ)

private noncomputable def nbCode (G : SimpleGraph V) {D : ℕ} (hD : ∀ x, G.degree x ≤ D)
    (x : V) : G.neighborSet x ↪ Fin D :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ((G.card_neighborSet_eq_degree x).trans_le (hD x)))

private lemma next_eq_of_code_eq {G : SimpleGraph V} {D : ℕ} {hD : ∀ x, G.degree x ≤ D}
    {x x' y y' : V} {h : G.Adj x y} {h' : G.Adj x' y'} (hx : x = x')
    (hc : nbCode G hD x ⟨y,h⟩ = nbCode G hD x' ⟨y',h'⟩) : y = y' := by
  subst x'
  exact congrArg Subtype.val ((nbCode G hD x).injective hc)

/-- If some steps can be recovered from earlier vertices, their choices need not be encoded. -/
theorem tuple_card_le_of_forced (G : SimpleGraph V) {D L : ℕ} (hD : ∀ x, G.degree x ≤ D)
    (S : Finset (Fin L)) (P : (Fin (L+1) → V) → Prop) (hw : ∀ p, P p → tWalk G p)
    (forced : ∀ p q, P p → P q → ∀ k : Fin L, k ∉ S →
      (∀ a, a < k.succ → p a = q a) → p k.succ = q k.succ) :
    (univ.filter P).card ≤ Fintype.card V * D ^ S.card := by
  classical
  let enc (p : {p // P p}) : V × (S → Fin D) :=
    (p.val 0, fun k ↦ nbCode G hD (p.val k.val.castSucc) ⟨p.val k.val.succ, hw _ p.property k⟩)
  suffices hinj : Function.Injective enc by
    have := Fintype.card_le_of_injective enc hinj
    simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_of_subtype _ (by intro x; simp : ∀ x, x ∈ univ.filter P ↔ P x)] using this
  intro p q he
  apply Subtype.ext
  funext a
  induction a using Fin.strong_induction_on with
  | h a ih =>
    obtain rfl | h0 := eq_or_ne a 0
    · exact congrArg Prod.fst he
    obtain ⟨k,rfl⟩ := Fin.eq_succ_of_ne_zero h0
    by_cases hk : k ∈ S
    · have hc := congrFun (congrArg Prod.snd he) (⟨k,hk⟩ : S)
      exact next_eq_of_code_eq (ih k.castSucc Fin.castSucc_lt_succ) hc
    · exact forced _ _ p.property q.property k hk ih

/-- Number of all bounded-degree length-`L` walks. -/
theorem tWalk_card_le (G : SimpleGraph V) {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (L : ℕ) :
    (univ.filter fun p : Fin (L+1) → V ↦ tWalk G p).card ≤ Fintype.card V * D ^ L := by
  simpa using tuple_card_le_of_forced G hD univ (tWalk G (L := L)) (fun _ h ↦ h)
    (by simp)

/-- Prescribing one repeat eliminates at least one free outgoing choice. -/
theorem tWalk_repeat_card_le (G : SimpleGraph V) {D L : ℕ} (hD : ∀ x, G.degree x ≤ D)
    {i j : Fin (L+1)} (hij : i < j) :
    (univ.filter fun p : Fin (L+1) → V ↦ tWalk G p ∧ p j = p i).card ≤
      Fintype.card V * D ^ (L-1) := by
  classical
  obtain ⟨u,rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
  let P (p : Fin (L+1) → V) := tWalk G p ∧ p u.succ = p i
  have h := tuple_card_le_of_forced G hD (univ.erase u) P (fun _ h ↦ h.1) (by
    intro p q hp hq k hk ih
    have he : k = u := by simpa using hk
    subst k
    exact hp.2.trans ((ih i hij).trans hq.2.symm))
  simpa [P] using h

/-- Bound all noninjective walks by summing over their possible repeated site pairs. -/
theorem tWalk_noninj_card_le (G : SimpleGraph V) {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (L : ℕ) :
    (univ.filter fun p : Fin (L+1) → V ↦ tWalk G p ∧ ¬ Function.Injective p).card ≤
      (L+1)^2 * Fintype.card V * D ^ (L-1) := by
  classical
  let pairs := univ.filter (fun ij : Fin (L+1) × Fin (L+1) ↦ ij.1 < ij.2)
  let B (ij : Fin (L+1) × Fin (L+1)) :=
    univ.filter (fun p : Fin (L+1) → V ↦ tWalk G p ∧ p ij.2 = p ij.1)
  calc
    _ ≤ #(pairs.biUnion B) := by
      apply card_le_card
      intro p hp
      obtain ⟨hw,hr⟩ := (mem_filter.mp hp).2
      obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hr
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mem_biUnion.mpr ⟨(i,j), by simpa [pairs] using hlt, by simpa [B,hw] using he.symm⟩
      · exact mem_biUnion.mpr ⟨(j,i), by simpa [pairs] using hgt, by simpa [B,hw] using he⟩
    _ ≤ ∑ ij ∈ pairs, #(B ij) := card_biUnion_le
    _ ≤ ∑ _ij ∈ pairs, Fintype.card V * D ^ (L-1) := sum_le_sum fun ij hij ↦
      tWalk_repeat_card_le G hD ((mem_filter.mp hij).2)
    _ ≤ (L+1)^2 * (Fintype.card V * D ^ (L-1)) := by
      simp only [sum_const, smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact le_trans (card_filter_le ..) (by simp [sq])
    _ = _ := by ring

end Erdos713.BoolNet
