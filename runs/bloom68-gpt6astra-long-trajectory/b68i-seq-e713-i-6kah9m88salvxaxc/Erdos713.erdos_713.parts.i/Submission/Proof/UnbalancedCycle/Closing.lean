import Submission.Proof.UnbalancedCycle.Paths

/-! Exact length 8, with every interior vertex distinct, in all three BFS closing cases. -/
set_option autoImplicit false
set_option maxHeartbeats 0
open SimpleGraph
namespace UnbalancedCycle
universe u
variable {V : Type u} {G : SimpleGraph V}

lemma path_end_ne {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hlen : 0 < p.length) :
    x ≠ y := by
  intro hxy
  have hn := hp.nil_iff_eq.mpr hxy
  have : p.length = 0 := Walk.length_eq_zero_iff.mpr hn
  omega

lemma close_six {x y a : V} (d : V → ℕ) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length = 6)
    (hx : d x = i) (hy : d y = i) (ha : d a < i)
    (hlevel : ∀ v ∈ p.support, i ≤ d v)
    (hxa : G.Adj x a) (hya : G.Adj y a) :
    Nonempty (Copy (cycleGraph 8) G) := by
  have hxy : x ≠ y := path_end_ne hp (by omega)
  let q : G.Walk y x := .cons hya (.cons hxa.symm .nil)
  have hq : q.IsPath := by
    simp only [Walk.isPath_def, q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true]
    grind (splits := 40)
  apply copy8_of_paths p q hp hq
  · apply tails_disjoint_of_levels d i p q hp hlevel
    intro v hv
    simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inr ha
    · exact Or.inl rfl
  · simp [q, hlen]

lemma close_four {x y a b c : V} (d : V → ℕ) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length = 4)
    (hx : d x = i) (hy : d y = i) (ha : d a + 1 = i) (hb : d b + 1 = i)
    (hc : d c + 2 = i) (hab : a ≠ b)
    (hlevel : ∀ v ∈ p.support, i ≤ d v)
    (hxa : G.Adj x a) (hyb : G.Adj y b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    Nonempty (Copy (cycleGraph 8) G) := by
  have hxy : x ≠ y := path_end_ne hp (by omega)
  let q : G.Walk y x := .cons hyb (.cons hbc (.cons hac.symm (.cons hxa.symm .nil)))
  have hq : q.IsPath := by
    simp only [Walk.isPath_def, q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true]
    grind (splits := 40)
  apply copy8_of_paths p q hp hq
  · apply tails_disjoint_of_levels d i p q hp hlevel
    intro v hv
    simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  · simp [q, hlen]

lemma close_two {x y a₁ a₂ b₁ b₂ c : V} (d : V → ℕ) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length = 2)
    (hx : d x = i) (hy : d y = i)
    (ha₁ : d a₁ + 1 = i) (hb₁ : d b₁ + 1 = i)
    (ha₂ : d a₂ + 2 = i) (hb₂ : d b₂ + 2 = i) (hc : d c + 3 = i)
    (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hlevel : ∀ v ∈ p.support, i ≤ d v)
    (hxa : G.Adj x a₁) (hyb : G.Adj y b₁)
    (haa : G.Adj a₁ a₂) (hbb : G.Adj b₁ b₂) (hac : G.Adj a₂ c) (hbc : G.Adj b₂ c) :
    Nonempty (Copy (cycleGraph 8) G) := by
  have hxy : x ≠ y := path_end_ne hp (by omega)
  let q : G.Walk y x := .cons hyb (.cons hbb (.cons hbc
      (.cons hac.symm (.cons haa.symm (.cons hxa.symm .nil)))))
  have hq : q.IsPath := by
    simp only [Walk.isPath_def, q, Walk.support_cons, Walk.support_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, not_false_eq_true]
    grind (splits := 40)
  apply copy8_of_paths p q hp hq
  · apply tails_disjoint_of_levels d i p q hp hlevel
    intro v hv
    simp only [q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  · simp [q, hlen]

end UnbalancedCycle
