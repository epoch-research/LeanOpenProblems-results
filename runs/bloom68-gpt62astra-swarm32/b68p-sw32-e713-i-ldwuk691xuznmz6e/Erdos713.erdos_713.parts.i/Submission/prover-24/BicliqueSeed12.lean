import Submission.Biclique12

/-! Canonical active-port selection on dense supported bicliques, avoiding all root/port aliases
and a low-load set of same-anchor conflicts. Every bad event has a small one-coordinate fiber. -/
namespace Erdos713.Biclique12
noncomputable section
open Finset Function
open scoped Classical
set_option maxHeartbeats 1000000
variable {P T V : Type*} [Fintype P] [Fintype T] [Fintype V]

private abbrev Idx (P T : Type*) := ((P ⊕ T) × (P ⊕ T)) ⊕ ((P × T) × (P × T)) ⊕
  ((P ⊕ T) × (P × T)) ⊕ (P × T × T)

/-- The canonical internal label assigned to a root pair in a tuple. -/
def mid (w : V → V → V) (f : P ⊕ T → V) (e : P × T) : V := w (f (.inl e.1)) (f (.inr e.2))

private def bad (R : V → V → Prop) (w : V → V → V) (bl : P → V → V → Finset V) :
    Idx P T → (P ⊕ T → V) → Prop
  | .inl (i,j), f => i ≠ j ∧ f i = f j
  | .inr (.inl (e,e')), f => f ∈ roots P T R ∧ e ≠ e' ∧ mid w f e = mid w f e'
  | .inr (.inr (.inl (i,e))), f => f ∈ roots P T R ∧ f i = mid w f e
  | .inr (.inr (.inr (p,t,u))), f => f ∈ roots P T R ∧ t ≠ u ∧
      mid w f (p,t) ∈ bl p (f (.inl p)) (mid w f (p,u))

private def cost (D μ : ℕ) : Idx P T → ℕ
  | .inl _ => 1
  | .inr (.inl _) => D
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => D*μ

private lemma slice' {I : Type*} [Fintype I] [DecidableEq I] (E : (I → V) → Prop) (i : I) (U : (I → V) → Finset V)
    (u : ℕ) (hh : ∀ f, (U f).card ≤ u) (h : ∀ f z, E (update f i z) → z ∈ U f) :
    (univ.filter E).card * Fintype.card V ≤ u * Fintype.card (I → V) := by
  apply slice _ i
  intro f
  apply (card_le_card (fun z hz => ?_ : univ.filter (fun z => update f i z ∈ univ.filter E) ⊆ U f)).trans (hh f)
  exact h f z (mem_filter.1 (mem_filter.1 hz).2).2

private lemma valid {R : V → V → Prop} {f : P⊕T → V} (hf : f∈roots P T R) (p : P) (t : T) :
    R (f (.inl p)) (f (.inr t)) := (mem_filter.1 hf).2 p t

private lemma bound_bad (U N : V → Finset V) (D μ : ℕ) (bl : P → V → V → Finset V)
    (R : V → V → Prop) (w : V → V → V) (hw : ∀ a b, R a b → w a b ∈ U a ∧ w a b ∈ U b)
    (hN : ∀ a x, x ∈ U a → a ∈ N x) (hd : ∀ x, (N x).card ≤ D) (hirr : ∀ a, a ∉ U a)
    (hb : ∀ p a x, (bl p a x).card ≤ μ)
    (j : Idx P T) :
    (univ.filter (bad R w bl j)).card * Fintype.card V ≤ cost D μ j * Fintype.card (P⊕T → V) := by
  rcases j with ⟨i,j⟩|e
  · refine slice' (bad R w bl (.inl (i,j))) i (fun f => {f j}) 1 (fun _ => by simp) ?_
    intro f z hh
    rcases hh with ⟨hij,hef⟩
    simpa [hij.symm] using hef
  rcases e with ⟨⟨p,t⟩,⟨p',t'⟩⟩|e
  · by_cases ht : t' = t
    · subst t'
      refine slice' (bad R w bl (.inr (.inl ((p,t),(p',t))))) (.inl p) (fun f => N (mid w f (p',t))) D (fun _ => hd _) ?_
      rintro f z ⟨hf,hne,hm⟩
      have hp : p' ≠ p := fun he => hne (by rw [he])
      have hu := (hw _ _ (valid hf p t)).1
      change w _ _ = w _ _ at hm
      simp [mid,hp] at hm hu ⊢
      exact hN _ _ (hm ▸ hu)
    · refine slice' (bad R w bl (.inr (.inl ((p,t),(p',t'))))) (.inr t) (fun f => N (mid w f (p',t'))) D (fun _ => hd _) ?_
      rintro f z ⟨hf,_,hm⟩
      have hu := (hw _ _ (valid hf p t)).2
      change w _ _ = w _ _ at hm
      simp [mid,ht] at hm hu ⊢
      exact hN _ _ (hm ▸ hu)
  rcases e with ⟨i,⟨p,t⟩⟩|⟨p,t,u⟩
  · refine slice' (bad R w bl (.inr (.inr (.inl (i,(p,t)))))) i (fun f => {mid w f (p,t)}) 1 (fun _ => by simp) ?_
    rintro f z ⟨hf,hm⟩
    have hu := hw _ _ (valid hf p t)
    by_cases hp : Sum.inl p = i
    · subst i
      simp [mid] at hm hu
      exact (hirr z (Eq.mp (congrArg (fun x : V => x ∈ U z) hm.symm) hu.1)).elim
    by_cases ht : Sum.inr t = i
    · subst i
      simp [mid] at hm hu
      exact (hirr z (Eq.mp (congrArg (fun x : V => x ∈ U z) hm.symm) hu.2)).elim
    simpa [mid,hp,ht] using hm
  · refine slice' (bad R w bl (.inr (.inr (.inr (p,t,u))))) (.inr t) (fun f => (bl p (f (.inl p)) (mid w f (p,u))).biUnion N) (D*μ) ?_ ?_
    · intro f
      refine card_biUnion_le.trans ((sum_le_sum (fun x _ => hd x)).trans ?_)
      simpa [cost,mul_comm] using Nat.mul_le_mul_right D (hb p (f (.inl p)) (mid w f (p,u)))
    · rintro f z ⟨hf,htu,hm⟩
      have hu := (hw _ _ (valid hf p t)).2
      simp [mid,htu.symm] at hm hu ⊢
      exact ⟨_,hm,hN _ _ hu⟩

/-- All roots and all designated pair witnesses are distinct, with no same-anchor blocked pair. -/
structure Seed (P T : Type*) (U : V → Finset V) (bl : P → V → V → Finset V) where
  root : P ⊕ T ↪ V
  port : P × T ↪ V
  left (e) : port e ∈ U (root (.inl e.1))
  right (e) : port e ∈ U (root (.inr e.2))
  apart (i) (e) : root i ≠ port e
  clean {p : P} {t u : T} : t ≠ u → port (p,t) ∉ bl p (root (.inl p)) (port (p,u))

/-- Arbitrary ordered coefficient for forbidden tuples, independent of support density. -/
def seedCost (p t D μ : ℕ) := (p+t)^2 + (p*t)^2 * D + (p+t)*(p*t) + p*t^2*(D*μ)

private lemma sum_cost (D μ : ℕ) : ∑ j : Idx P T, cost D μ j = seedCost (Fintype.card P) (Fintype.card T) D μ := by
  simp [Idx, Fintype.sum_sum_type, cost, seedCost]
  ring

/-- An explicit finite quantitative selection theorem. A bounded-degree transpose neighbor list N
need only contain actual roots of each active port. -/
theorem dense_seed [Nonempty V] (U N : V → Finset V) {D μ : ℕ} (bl : P → V → V → Finset V)
    (hN : ∀ a x, x ∈ U a → a ∈ N x) (hd : ∀ x, (N x).card ≤ D) (hirr : ∀ a, a ∉ U a)
    (hb : ∀ p a x, (bl p a x).card ≤ μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : δ * (Fintype.card V : ℝ)^2 ≤ edges (fun a b => (U a ∩ U b).Nonempty))
    (hsmall : (seedCost (Fintype.card P) (Fintype.card T) D μ : ℝ) <
      δ^(Fintype.card P * Fintype.card T) * Fintype.card V) : Nonempty (Seed P T U bl) := by
  let R := fun a b => (U a ∩ U b).Nonempty
  let w : V → V → V := fun a b => if h : R a b then h.choose else Classical.ofNonempty
  have hw (a b) (hab : R a b) : w a b ∈ U a ∧ w a b ∈ U b := by
    simpa [w,hab] using mem_inter.mp hab.choose_spec
  have hc := of_roots P T R hδ hR
  have hn : (0 : ℝ) < Fintype.card ((P⊕T) → V) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨f,hf,hf'⟩ := exists_avoiding (roots P T R) (bad R w bl) (cost D μ) (bound_bad U N D μ bl R w hw hN hd hirr hb) (by
    rw [sum_cost]
    exact_mod_cast (calc
      (seedCost (Fintype.card P) (Fintype.card T) D μ : ℝ) * Fintype.card ((P⊕T)→V) < _ :=
        mul_lt_mul_of_pos_right hsmall hn
      _ = (δ^(Fintype.card P * Fintype.card T) * Fintype.card ((P⊕T)→V)) * Fintype.card V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
  have hmid (e : P × T) : mid w f e ∈ U (f (.inl e.1)) ∧ mid w f e ∈ U (f (.inr e.2)) := hw _ _ (valid hf e.1 e.2)
  refine ⟨{root := ⟨f,?_⟩,port := ⟨mid w f,?_⟩, left := fun e => (hmid e).1, right := fun e => (hmid e).2,
           apart := ?_, clean := ?_ }⟩
  · intro i j hij
    by_contra! hn
    exact hf' (.inl (i,j)) ⟨hn,hij⟩
  · intro e e' he
    by_contra! hn
    exact hf' (.inr (.inl (e,e'))) ⟨hf,hn,he⟩
  · intro i e h
    exact hf' (.inr (.inr (.inl (i,e)))) ⟨hf,h⟩
  · intro p t u htu h
    exact hf' (.inr (.inr (.inr (p,t,u)))) ⟨hf,htu,h⟩

end
end Erdos713.Biclique12
#print axioms Erdos713.Biclique12.dense_seed
