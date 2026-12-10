import FormalConjecturesUtil

/-! Directed disjoint unions of finite chains, represented by a partial injection. -/

namespace Erdos184.PathTools

structure TraceSystem (E : Type*) where
  next : E → Option E
  prev : E → Option E
  inv_iff {x y : E} : next x = some y ↔ prev y = some x
  weight : E → ℕ
  drop {x y : E} : next x = some y → weight y < weight x

namespace TraceSystem

variable {E : Type*} (S : TraceSystem E)

/-- Sequence of edges from `x` to its (unique) terminal edge. -/
def trace (x : E) : List E := x :: (match _h : S.next x with
    | none => []
    | some y => trace y)
termination_by S.weight x
decreasing_by exact S.drop _h

@[simp] theorem trace_eq_singleton {x : E} (hx : S.next x = none) : S.trace x = [x] := by
  rw [trace]; split <;> simp_all

theorem trace_eq_cons {x y : E} (hx : S.next x = some y) : S.trace x = x :: S.trace y := by
  rw [trace]; split <;> simp_all

@[simp] theorem trace_ne_nil (x : E) : S.trace x ≠ [] := by
  rw [trace]; simp

@[simp] theorem head_trace (x : E) : (S.trace x).head (S.trace_ne_nil x) = x := by
  unfold trace; rfl

@[simp] theorem self_mem_trace (x : E) : x ∈ S.trace x := by
  rw [trace]; simp

theorem forall_mem_trace {p : E → Prop} (hp : ∀ x y, p x → S.next x = some y → p y) :
    ∀ x, p x → ∀ y ∈ S.trace x, p y := by
  intro x
  induction h : S.weight x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rintro hx y hy
    cases hnx : S.next x with
    | none => obtain rfl : y = x := by simpa [S.trace_eq_singleton hnx] using hy
              exact hx
    | some z =>
      rw [S.trace_eq_cons hnx, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact ih _ (h ▸ S.drop hnx) z rfl (hp x z hx hnx) y hy

@[simp] theorem trace_isChain (x : E) : (S.trace x).IsChain (fun a b => S.next a = some b) := by
  induction h : S.weight x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hnx : S.next x with
    | none => simp [S.trace_eq_singleton hnx]
    | some y =>
      obtain ⟨z,l,hy⟩ := List.exists_cons_of_ne_nil (S.trace_ne_nil y)
      have hzy : z = y := by simpa [hy] using S.head_trace y
      subst z
      rw [S.trace_eq_cons hnx, hy, List.isChain_cons_cons]
      exact ⟨hnx,hy ▸ ih _ (h ▸ S.drop hnx) y rfl⟩

/-- The element just before a non-initial element of a chain also belongs to the chain. -/
theorem prev_mem_trace {x y : E} (h : y ∈ S.trace x) (hne : y ≠ x) :
    ∃ z ∈ S.trace x, S.prev y = some z := by
  induction he : S.weight x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hnx : S.next x with
    | none => simp [S.trace_eq_singleton hnx, hne] at h
    | some u =>
      rw [S.trace_eq_cons hnx] at h ⊢
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · contradiction
      · by_cases hy : y = u
        · subst y; exact ⟨x, .inl rfl, S.inv_iff.mp hnx⟩
        · obtain ⟨z,hz,hp⟩ := ih _ (he ▸ S.drop hnx) (x:=u) h hy rfl
          exact ⟨z, .inr hz, hp⟩

/-- Following a step from the trace stays in that trace. -/
theorem next_mem_trace {x y z : E} (h : y ∈ S.trace x) (hn : S.next y = some z) : z ∈ S.trace x := by
  induction he : S.weight x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hnx : S.next x with
    | none => have : y = x := by simpa [S.trace_eq_singleton hnx] using h
              simp_all
    | some u =>
      rw [S.trace_eq_cons hnx, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · have : u = z := Option.some.inj (hnx.symm.trans hn)
        exact .inr (this ▸ S.self_mem_trace u)
      · exact .inr (ih _ (he ▸ S.drop hnx) (x:=u) h rfl)

/-- Every element has a unique chain origin, without extracting orbits of a permutation. -/
theorem existsUnique_initial [Fintype E] (y : E) : ∃! x, S.prev x = none ∧ y ∈ S.trace x := by
  classical
  let B := Finset.sup Finset.univ S.weight
  have hB (e : E) : S.weight e ≤ B := Finset.le_sup (Finset.mem_univ e)
  induction h : B - S.weight y using Nat.strong_induction_on generalizing y with
  | h n ih =>
    cases hp : S.prev y with
    | none =>
      refine ⟨y, ⟨hp,S.self_mem_trace y⟩, ?_⟩
      rintro z ⟨hz,hm⟩
      by_contra hne
      obtain ⟨w,_,hw⟩ := S.prev_mem_trace hm (Ne.symm hne)
      simp [hp] at hw
    | some w =>
      have hn := S.inv_iff.mpr hp
      have hdrop := S.drop hn
      have hb := hB w
      obtain ⟨x,hx,hx'⟩ := ih (B-S.weight w) (by omega) w rfl
      refine ⟨x, ⟨hx.1,S.next_mem_trace hx.2 hn⟩, ?_⟩
      rintro z ⟨hz,hm⟩
      have hzy : y ≠ z := fun e => by simp [e,hz] at hp
      obtain ⟨v,hv,hv'⟩ := S.prev_mem_trace hm hzy
      obtain rfl : w = v := Option.some.inj (hp.symm.trans hv')
      exact hx' z ⟨hz,hv⟩

@[simp] theorem next_last_trace (x : E) : S.next ((S.trace x).getLast (S.trace_ne_nil x)) = none := by
  induction h : S.weight x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hnx : S.next x with
    | none => simp [hnx]
    | some u =>
      simpa [S.trace_eq_cons hnx,S.trace_ne_nil] using (ih _ (h ▸ S.drop hnx) u rfl)

/-- Different initial edges lead to different terminal edges. -/
theorem last_of_initial_injective [Fintype E] : Function.Injective
    (fun (z : {x // S.prev x = none}) => (S.trace z.1).getLast (S.trace_ne_nil z.1)) := by
  intro x y h
  let u := (S.trace y.1).getLast (S.trace_ne_nil y.1)
  have hu₁ : u ∈ S.trace x.1 := by
    change (S.trace y.1).getLast _ ∈ _
    rw [← show (S.trace x.1).getLast _ = (S.trace y.1).getLast _ from h]
    exact List.getLast_mem _
  have hu₂ : u ∈ S.trace y.1 := List.getLast_mem _
  exact Subtype.ext <| (S.existsUnique_initial u).unique ⟨x.2,hu₁⟩ ⟨y.2,hu₂⟩

end TraceSystem
end Erdos184.PathTools
