import Mathlib

/-! Finite orientation states for a simple bipartite palette. Edges in `S`
are oriented toward the right. Each state has the same baseline indegrees
plus one chip at its active vertex. -/
namespace ChipStates
open Finset
set_option linter.unusedSectionVars false
variable {L R E : Type*} [DecidableEq L] [DecidableEq R] [DecidableEq E] [Fintype E]

def head (l : E → L) (r : E → R) (S : Finset E) (e : E) : L ⊕ R :=
  if e ∈ S then .inr (r e) else .inl (l e)

def tail (l : E → L) (r : E → R) (S : Finset E) (e : E) : L ⊕ R :=
  if e ∈ S then .inl (l e) else .inr (r e)

def incoming (l : E → L) (r : E → R) (S : Finset E) (v : L ⊕ R) : Finset E :=
  univ.filter fun e => head l r S e = v

def toggle (S : Finset E) (e : E) : Finset E := if e ∈ S then S.erase e else insert e S

variable (l : E → L) (r : E → R) (b : L ⊕ R → ℕ)

abbrev State := { p : Finset E × (L ⊕ R) //
  ∀ v, (incoming l r p.1 v).card = b v + (if v = p.2 then 1 else 0) }

namespace State
variable {l r b}
abbrev votes (p : State l r b) : Finset E := p.val.1
abbrev active (p : State l r b) : L ⊕ R := p.val.2
end State

@[simp] theorem mem_incoming {S : Finset E} {v : L ⊕ R} {e : E} :
    e ∈ incoming l r S v ↔ head l r S e = v := by simp [incoming]

@[simp] theorem head_ne_tail (S : Finset E) (e : E) : head l r S e ≠ tail l r S e := by
  by_cases h : e ∈ S <;> simp [head,tail,h]

@[simp] theorem head_toggle (S : Finset E) (e : E) : head l r (toggle S e) e = tail l r S e := by
  by_cases h : e ∈ S <;> simp [toggle,head,tail,h]

theorem head_toggle_ne (S : Finset E) {e j : E} (hj : j ≠ e) :
    head l r (toggle S e) j = head l r S j := by
  by_cases h : e ∈ S <;> simp [toggle,head,h,hj]

theorem erase_incoming_toggle (S : Finset E) (e : E) (v : L ⊕ R) :
    (incoming l r (toggle S e) v).erase e = (incoming l r S v).erase e := by
  ext j; by_cases hj : j = e
  · subst j; simp
  · simp [hj,head_toggle_ne l r S hj]

private theorem card_erase_split (T : Finset E) (e : E) :
    (T.erase e).card + (if e ∈ T then 1 else 0) = T.card := by
  by_cases h : e ∈ T
  · simpa [h] using Finset.card_erase_add_one h
  · simp [h]

/-- Flipping an edge into the active vertex moves the unique extra chip
rather than changing the baseline. -/
theorem flip_degree (p : State l r b) (e : E) (he : head l r p.votes e = p.active)
    (v : L ⊕ R) : (incoming l r (toggle p.votes e) v).card = b v +
      (if v = tail l r p.votes e then 1 else 0) := by
  have h₁ := card_erase_split (incoming l r (toggle p.votes e) v) e
  have h₂ := card_erase_split (incoming l r p.votes v) e
  rw [erase_incoming_toggle l r] at h₁
  rw [show (incoming l r p.votes v).card = _ from p.property v] at h₂
  simp only [mem_incoming,head_toggle,he] at h₁ h₂
  by_cases h : v = p.active <;> by_cases k : v = tail l r p.votes e <;>
    simp_all [eq_comm]

def flip (p : State l r b) (e : E) (he : head l r p.votes e = p.active) : State l r b :=
  ⟨(toggle p.votes e,tail l r p.votes e),flip_degree l r b p e he⟩

theorem tail_inj (hsimple : Function.Injective fun e => (l e,r e))
    (S : Finset E) {i j : E} (h : head l r S i = head l r S j)
    (t : tail l r S i = tail l r S j) : i=j := by
  apply hsimple
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp_all [head,tail]

/-- One flipped vote changes the sum of edge angles by ± its own angle. -/
theorem sum_toggle (a : E → ℝ) (S : Finset E) (e : E) :
    ((∑ i ∈ toggle S e, a i) - ∑ i ∈ S, a i = a e) ∨
    ((∑ i ∈ toggle S e, a i) - ∑ i ∈ S, a i = -a e) := by
  by_cases h : e ∈ S
  · rw [toggle,if_pos h]
    have ha := Finset.sum_erase_add S a h
    have hb : (∑ i ∈ S.erase e, a i) - ∑ i ∈ S, a i = -a e := by linarith
    exact Or.inr hb
  · simp [toggle,h,Finset.sum_insert]

/-- Package the four or more distinct neighbors for the radial realization.
For each neighbor we return an edge, its two endpoints (in either order),
and the edgewise sum difference, for every edge weight simultaneously. -/
theorem witnesses (hsimple : Function.Injective fun e => (l e,r e)) (hb : ∀v, 3 ≤ b v)
    (p : State l r b) : ∃ W : Finset (State l r b), 4 ≤ W.card ∧
      Set.InjOn State.active (↑W : Set (State l r b)) ∧
      ∀ q ∈ W, ∃ e, ((p.active = .inl (l e) ∧ q.active = .inr (r e)) ∨
        (p.active = .inr (r e) ∧ q.active = .inl (l e))) ∧
        (∀ a : E → ℝ, (∑ i ∈ q.votes, a i) - ∑ i ∈ p.votes, a i = a e ∨
          (∑ i ∈ q.votes, a i) - ∑ i ∈ p.votes, a i = -a e) := by
  classical
  let D := incoming l r p.votes p.active
  let f (i : {e // e ∈ D}) : State l r b := flip l r b p i.val ((mem_incoming l r).mp i.property)
  have fa (i : {e // e ∈ D}) : (f i).active = tail l r p.votes i.val := rfl
  have fh (i : {e // e ∈ D}) : head l r p.votes i.val = p.active := (mem_incoming l r).mp i.property
  have finj : Function.Injective (fun i => (f i).active) := by
    intro i j hij
    exact Subtype.ext (tail_inj l r hsimple p.votes ((fh i).trans (fh j).symm) hij)
  have finj' : Function.Injective f := fun _ _ hij => finj (congrArg State.active hij)
  refine ⟨D.attach.image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ finj',Finset.card_attach]
    have hD : D.card = b p.active + 1 := by simpa [D] using p.property p.active
    have := hb p.active
    omega
  · intro i hi j hj hij
    obtain ⟨ei,-,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨ej,-,rfl⟩ := Finset.mem_image.mp hj
    exact congrArg f (finj hij)
  · intro q hq
    obtain ⟨e,-,rfl⟩ := Finset.mem_image.mp hq
    refine ⟨e.val, ?_, fun a => sum_toggle a p.votes e.val⟩
    rw [fa,←fh e]
    by_cases h : e.val ∈ p.votes <;> simp [head,tail,h]

/-- Initial state from any concrete orientation with ≥3 incoming at every
vertex and ≥4 at a preferred active vertex. -/
def baseline (S₀ : Finset E) (v₀ : L ⊕ R) (v : L ⊕ R) : ℕ :=
  (incoming l r S₀ v).card - (if v = v₀ then 1 else 0)

theorem baseline_ge_three (S₀ : Finset E) (v₀ : L ⊕ R)
    (h₀ : 4 ≤ (incoming l r S₀ v₀).card) (h : ∀ v, 3 ≤ (incoming l r S₀ v).card) :
    ∀ v, 3 ≤ baseline l r S₀ v₀ v := by
  intro v
  by_cases hv : v = v₀
  · subst v; simp [baseline]; omega
  · simpa [baseline,hv] using h v

def initial (S₀ : Finset E) (v₀ : L ⊕ R) (h₀ : 1 ≤ (incoming l r S₀ v₀).card) :
    State l r (baseline l r S₀ v₀) :=
  ⟨(S₀,v₀), by
    intro v; change _ = baseline l r S₀ v₀ v + (if v = v₀ then 1 else 0)
    by_cases hv : v = v₀
    · subst v; simp [baseline]; omega
    · simp [baseline,hv]⟩

end ChipStates
#print axioms ChipStates.witnesses
#print axioms ChipStates.initial
