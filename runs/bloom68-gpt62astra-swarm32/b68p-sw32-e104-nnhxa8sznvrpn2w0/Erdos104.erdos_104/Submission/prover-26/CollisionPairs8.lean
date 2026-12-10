import Mathlib

/-! # Collision witnesses for a three-role, bounded-codegree incidence table

Every collision below is an actual ordered pair of marks in the same `c` fiber;
no projection removes witnesses or replaces one of their labels. -/

namespace Erdos104.CollisionPairs8
open Finset
noncomputable section

variable {E α β γ K : Type*}

/-- The ordered pairs of true marks sharing their third endpoint. -/
def hits (S : Finset E) (c : E → γ) : Finset (E × E) :=
  @Finset.filter _ (fun p : E × E => c p.1 = c p.2) (fun _ => Classical.propDecidable _) (S ×ˢ S)

@[simp] theorem mem_hits {S : Finset E} {c : E → γ} {p : E × E} :
    p ∈ hits S c ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ c p.1 = c p.2 := by
  simp [hits, and_assoc]

theorem card_hits [DecidableEq γ] (S : Finset E) (c : E → γ) :
    (hits S c).card = ∑ y ∈ S.image c, (S.filter fun e => c e = y).card ^ 2 := by
  classical
  rw [card_eq_sum_card_fiberwise (t := S.image c) (f := fun e : E × E => c e.1)
    (fun _ he => mem_image_of_mem c (mem_hits.mp he).1)]
  apply sum_congr rfl
  intro y _
  rw [sq, ← card_product]
  apply congrArg card
  ext p
  simp only [mem_filter, mem_product, mem_hits]
  constructor
  · rintro ⟨⟨h1,h2,hc⟩, hy⟩
    exact ⟨⟨h1,hy⟩,h2,hc.symm.trans hy⟩
  · rintro ⟨⟨h1,hy1⟩,h2,hy2⟩
    exact ⟨⟨h1,h2,hy1.trans hy2.symm⟩,hy1⟩

/-- Finite Cauchy–Schwarz, with the full multiplicity of the original marks. -/
theorem energy [DecidableEq γ] (S : Finset E) (c : E → γ) :
    S.card^2 ≤ (S.image c).card * (hits S c).card := by
  classical
  rw [card_hits]
  conv_lhs => rw [card_eq_sum_card_fiberwise (t := S.image c) (f := c)
    (fun _ h => mem_image_of_mem c h)]
  exact sq_sum_le_card_mul_sum_sq

theorem cubic [DecidableEq γ] {S : Finset E} {c : E → γ} {n d : ℕ}
    (h : n^2 ≤ d*S.card) (hc : (S.image c).card ≤ n) :
    n^3 ≤ d^2 * (hits S c).card := by
  by_cases hn : n = 0
  · simp [hn]
  apply Nat.le_of_mul_le_mul_left (c := n) _ (Nat.pos_of_ne_zero hn)
  calc
    n*n^3 = (n^2)^2 := by ring
    _ ≤ (d*S.card)^2 := Nat.pow_le_pow_left h 2
    _ = d^2*S.card^2 := by ring
    _ ≤ d^2*(n*(hits S c).card) := by
      apply Nat.mul_le_mul_left
      exact (energy S c).trans (Nat.mul_le_mul_right _ hc)
    _ = n*(d^2*(hits S c).card) := by ring

def pairFiber (S : Finset E) (a : E → α) (b : E → β) (x : α) (y : β) : Finset E := by
  classical exact S.filter (fun e => a e = x ∧ b e = y)

@[simp] theorem mem_pairFiber {S : Finset E} {a : E → α} {b : E → β}
    {x : α} {y : β} {e : E} : e ∈ pairFiber S a b x y ↔ e ∈ S ∧ a e = x ∧ b e = y := by
  classical
  simp [pairFiber]

/-- Uniform fiber cap for a pair of labels, possibly attained among many witnesses. -/
def PairCap (S : Finset E) (a : E → α) (b : E → β) (L : ℕ) : Prop :=
  ∀ x y, (pairFiber S a b x y).card ≤ L

theorem PairCap.symm {S : Finset E} {a : E → α} {b : E → β} {L : ℕ}
    (h : PairCap S a b L) : PairCap S b a L := by
  classical
  intro y x
  exact (card_le_card (fun e he => mem_pairFiber.mpr ⟨(mem_pairFiber.mp he).1,
    (mem_pairFiber.mp he).2.2, (mem_pairFiber.mp he).2.1⟩)).trans (h x y)

/-- A coordinate change injective on the finite ranges preserves a true pair cap. -/
theorem PairCap.comp_of_injOn {S : Finset E} {a : E → α} {b : E → β} {L : ℕ}
    [DecidableEq α] [DecidableEq β] (h : PairCap S a b L)
    {K' : Type*} (f : α → K) (g : β → K')
    (hf : Set.InjOn f (S.image a : Set α)) (hg : Set.InjOn g (S.image b : Set β)) :
    PairCap S (f ∘ a) (g ∘ b) L := by
  classical
  intro x y
  by_cases he : ∃ p ∈ S, f (a p) = x ∧ g (b p) = y
  · obtain ⟨p,hp,rfl,rfl⟩ := he
    apply le_trans _ (h (a p) (b p))
    apply card_le_card
    intro e he
    obtain ⟨hes, h1, h2⟩ := mem_pairFiber.mp he
    exact mem_pairFiber.mpr ⟨hes, hf (mem_image_of_mem _ hes) (mem_image_of_mem _ hp) h1,
      hg (mem_image_of_mem _ hes) (mem_image_of_mem _ hp) h2⟩
  · have E0 : pairFiber S (f ∘ a) (g ∘ b) x y = ∅ :=
      eq_empty_of_forall_notMem fun e hmem => he ⟨e, mem_pairFiber.mp hmem⟩
    rw [E0,card_empty]
    exact Nat.zero_le _

private theorem fiber3_helper {δ : Type*} {S : Finset E} {c : E → γ}
    (adj : E × E → Prop) [DecidablePred adj] (f : E → α) (g : E → β) (j : E → δ)
    (x : α) (y : β) (z : δ) (A B : ℕ) (hf : PairCap S f g A) (hj : PairCap S j c B)
    (swap : Bool)
    (hgood : ∀ p ∈ hits S c, adj p →
      let q := if swap then p.swap else p
      f q.1 = x ∧ g q.1 = y ∧ j q.2 = z) :
    ((hits S c).filter adj).card ≤ B*A := by
  classical
  let π (p : E × E) := if swap then p.2 else p.1
  let ρ (p : E × E) := if swap then p.1 else p.2
  have proj (p : E × E) (hp : p ∈ (hits S c).filter adj) :
      π p ∈ S ∧ ρ p ∈ S ∧ c (π p) = c (ρ p) ∧
      f (π p) = x ∧ g (π p) = y ∧ j (ρ p) = z := by
    obtain ⟨hps, hpa⟩ := mem_filter.mp hp
    have h := hgood p hps hpa
    obtain ⟨hp1, hp2, hc⟩ := mem_hits.mp hps
    cases swap <;> simp_all [π, ρ]
  have hcount := card_le_mul_card_image_of_maps_to (s := (hits S c).filter adj)
    (t := pairFiber S f g x y) (f := π)
    (fun p hp => mem_pairFiber.mpr ⟨(proj p hp).1, (proj p hp).2.2.2.1,
      (proj p hp).2.2.2.2.1⟩) B
  apply (hcount ?_).trans (Nat.mul_le_mul_left B (hf _ _))
  intro e _
  apply le_trans _ (hj z (c e))
  apply card_le_card_of_injOn ρ
  · intro p hp
    obtain ⟨hps, hpe⟩ := mem_filter.mp hp
    obtain ⟨_, hρ, hc, _, _, hjz⟩ := proj p hps
    exact mem_pairFiber.mpr ⟨hρ, hjz, hc.symm.trans (congrArg c hpe)⟩
  · intro p hp q hq hρ
    have hπ : π p = π q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    cases swap <;> simp_all [π, ρ, Prod.ext_iff]

/-- The tuple of the four advertised scalar coordinates, ordered `(x,y,x',y')`. -/
def tuple (a b : E → K) (p : E × E) : Fin 4 → K := ![a p.1,b p.1,a p.2,b p.2]

/-- Projection omitting any one scalar (`Fin.succAbove i` gives the increasing complement)
has fibers of size at most the square of the primary pair cap. -/
theorem triad_cap {S : Finset E} {a b : E → K} {c : E → γ} {L : ℕ}
    (hAB : PairCap S a b L) (hAC : PairCap S a c L) (hBC : PairCap S b c L)
    (i : Fin 4) (v : Fin 3 → K) [DecidableEq K] :
    ((hits S c).filter (fun p => (tuple a b p) ∘ i.succAbove = v)).card ≤ L*L := by
  classical
  fin_cases i
  · apply fiber3_helper _ a b b (v 1) (v 2) (v 0) L L hAB hBC true
    intro p _ h
    exact ⟨congrFun h 1, congrFun h 2, congrFun h 0⟩
  · apply fiber3_helper _ a b a (v 1) (v 2) (v 0) L L hAB hAC true
    intro p _ h
    exact ⟨congrFun h 1, congrFun h 2, congrFun h 0⟩
  · apply fiber3_helper _ a b b (v 0) (v 1) (v 2) L L hAB hBC false
    intro p _ h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · apply fiber3_helper _ a b a (v 0) (v 1) (v 2) L L hAB hAC false
    intro p _ h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

end
end Erdos104.CollisionPairs8
