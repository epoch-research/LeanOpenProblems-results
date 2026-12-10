import Submission.Rooted.Basic

/-! # Internally disjoint finite-chain subdivisions

`I.subdivide m` replaces every edge by a path with `m` fresh internal vertices,
so the path length is `m+1`.  The fresh vertices and the path edges are explicitly
indexed by the old edge.  This also provides a path-copy API independent of roots.
-/

namespace Erdos571.Rooted.Incidence

open Function

variable {V E : Type*} (I : Incidence V E) (m : ℕ)

abbrev SubVertex := V ⊕ (E × Fin m)
abbrev SubEdge := E × Fin (m + 1)

/-- Left endpoint of the `i`th edge on a subdivided old edge. -/
def chainLeft (e : E) (i : Fin (m + 1)) : SubVertex (V := V) (E := E) m :=
  if h : i.val = 0 then .inl (I.left e)
  else .inr (e, ⟨i.val - 1, by omega⟩)

/-- Right endpoint of the `i`th edge on a subdivided old edge. -/
def chainRight (e : E) (i : Fin (m + 1)) : SubVertex (V := V) (E := E) m :=
  if h : i.val = m then .inl (I.right e)
  else .inr (e, ⟨i.val, by omega⟩)

private theorem chain_ne (e : E) (i : Fin (m + 1)) :
    I.chainLeft m e i ≠ I.chainRight m e i := by
  simp only [chainLeft, chainRight]
  split_ifs with h₁ h₂ h₂
  · exact fun h => I.ne e (Sum.inl.inj h)
  · simp
  · simp
  · intro h
    have hh := congrArg (fun x : E × Fin m => x.2.val) (Sum.inr.inj h)
    simp only at hh
    omega

private theorem chain_unique (e f : E) (i j : Fin (m + 1))
    (h : (I.chainLeft m e i = I.chainLeft m f j ∧
      I.chainRight m e i = I.chainRight m f j) ∨
      (I.chainLeft m e i = I.chainRight m f j ∧
      I.chainRight m e i = I.chainLeft m f j)) : (e, i) = (f, j) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      subst j
      by_cases hm : m = 0
      · have he : e = f := I.unique e f (Or.inl ⟨by simpa [chainLeft, hi] using h₁,
            by simpa [chainRight, hm, hi] using h₂⟩)
        simp [he]
      · have he : e = f := by simpa [chainRight, hi, hm, Ne.symm hm] using h₂
        simp [he]
    · simp [chainLeft, hi, hj] at h₁
    · simp [chainLeft, hi, hj] at h₁
    · have hh : e = f ∧ i.val - 1 = j.val - 1 := by
        simpa [chainLeft, hi, hj, Prod.mk.injEq, Fin.mk.injEq] using h₁
      have hij : i = j := Fin.ext (by omega)
      simp [hh.1, hij]
  · by_cases hm : m = 0
    · have hi : i.val = 0 := by omega
      have hj : j.val = 0 := by omega
      have he : e = f := I.unique e f (Or.inr ⟨by simpa [chainLeft, chainRight, hm, hi, hj] using h₁,
        by simpa [chainLeft, chainRight, hm, hi, hj] using h₂⟩)
      have hij : i = j := Fin.ext (hi.trans hj.symm)
      simp [he, hij]
    · by_cases hi₀ : i.val = 0 <;> by_cases hjm : j.val = m
      · have hef : e = f := by
          have hh : e = f ∧ 0 = m - 1 := by
            simpa [chainRight, chainLeft, hi₀, hjm, hm, Ne.symm hm] using h₂
          exact hh.1
        subst f
        exact (I.ne e (by simpa [chainLeft, chainRight, hi₀, hjm] using h₁)).elim
      · simp [chainLeft, chainRight, hi₀, hjm] at h₁
      · simp [chainLeft, chainRight, hi₀, hjm] at h₁
      · have hh : e = f ∧ i.val - 1 = j.val := by
          simpa [chainLeft, chainRight, hi₀, hjm, Fin.mk.injEq] using h₁
        obtain ⟨rfl, hij⟩ := hh
        by_cases him : i.val = m <;> by_cases hj₀ : j.val = 0
        · exact (I.ne e (by simpa [chainLeft, chainRight, him, hj₀] using h₂.symm)).elim
        · simp [chainLeft, chainRight, him, hj₀] at h₂
        · simp [chainLeft, chainRight, him, hj₀] at h₂
        · have hji : i.val = j.val - 1 := by
            simpa [chainLeft, chainRight, him, hj₀, Fin.mk.injEq] using h₂
          omega

/-- Every old edge has its own disjoint internal chain. -/
def subdivide : Incidence (SubVertex (V := V) (E := E) m) (SubEdge (E := E) m) where
  left p := I.chainLeft m p.1 p.2
  right p := I.chainRight m p.1 p.2
  ne p := I.chain_ne m p.1 p.2
  unique p q := I.chain_unique m p.1 q.1 p.2 q.2

/-- Vertex number `j` on an old edge, including both endpoints. -/
def chainVertex (e : E) (j : Fin (m + 2)) : SubVertex (V := V) (E := E) m :=
  if h₀ : j.val = 0 then .inl (I.left e)
  else if h₁ : j.val = m + 1 then .inl (I.right e)
  else .inr (e, ⟨j.val - 1, by omega⟩)

@[simp] theorem chainVertex_zero (e : E) :
    I.chainVertex m e 0 = .inl (I.left e) := by simp [chainVertex]

@[simp] theorem chainVertex_last (e : E) :
    I.chainVertex m e (Fin.last (m + 1)) = .inl (I.right e) := by simp [chainVertex]

@[simp] theorem chainVertex_internal (e : E) (i : Fin m) :
    I.chainVertex m e ⟨i.val + 1, by omega⟩ = .inr (e, i) := by
  simp [chainVertex, show i.val ≠ m by omega]

@[simp] theorem chainVertex_castSucc (e : E) (i : Fin (m + 1)) :
    I.chainVertex m e i.castSucc = I.chainLeft m e i := by
  simp [chainVertex, chainLeft, show i.val ≠ m + 1 by omega]

@[simp] theorem chainVertex_succ (e : E) (i : Fin (m + 1)) :
    I.chainVertex m e i.succ = I.chainRight m e i := by
  simp [chainVertex, chainRight]

/-- The indexed chain is a simple path, rather than a walk that can repeat vertices. -/
theorem chainVertex_injective (e : E) : Function.Injective (I.chainVertex m e) := by
  intro i j h
  apply Fin.ext
  simp only [chainVertex] at h
  split_ifs at h <;>
    simp_all only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
  all_goals first | omega | exact (I.ne e h).elim | exact (I.ne e h.symm).elim

/-- Different old edges have disjoint sets of internal chain vertices. -/
theorem internal_chain_eq_iff (e f : E) (i j : Fin m) :
    I.chainVertex m e ⟨i.val + 1, by omega⟩ =
      I.chainVertex m f ⟨j.val + 1, by omega⟩ ↔ e = f ∧ i = j := by
  simp

/-- No fresh internal vertex is an original vertex. -/
theorem internal_chain_ne_old (e : E) (i : Fin m) (v : V) :
    I.chainVertex m e ⟨i.val + 1, by omega⟩ ≠ .inl v := by simp

/-- Consecutive chain vertices are adjacent.  Their distinctness follows as well. -/
theorem chain_adj (e : E) (i : Fin (m + 1)) :
    (I.subdivide m).graph.Adj (I.chainVertex m e i.castSucc) (I.chainVertex m e i.succ) := by
  simpa [subdivide] using (I.subdivide m).left_adj_right (e, i)

/-- The chain realizes an ordinary path graph on `m+2` vertices, hence of length
`m+1`, with no repeated vertices. -/
def chainCopy (e : E) : (SimpleGraph.pathGraph (m + 2)).Copy (I.subdivide m).graph where
  toHom := {
    toFun := I.chainVertex m e
    map_rel' := by
      have step (u v : Fin (m + 2)) (h : u.val + 1 = v.val) :
          (I.subdivide m).graph.Adj (I.chainVertex m e u) (I.chainVertex m e v) := by
        let i : Fin (m + 1) := ⟨u.val, by omega⟩
        have hu : i.castSucc = u := Fin.ext rfl
        have hv : i.succ = v := Fin.ext h
        simpa only [hu, hv] using I.chain_adj m e i
      intro u v h
      rcases SimpleGraph.pathGraph_adj.mp h with h | h
      · exact step u v h
      · exact (step v u h).symm }
  injective' := I.chainVertex_injective m e

/-- Reachability along any initial segment of the explicitly indexed chain. -/
theorem chain_reachable (e : E) (j : Fin (m + 2)) :
    (I.subdivide m).graph.Reachable (.inl (I.left e)) (I.chainVertex m e j) := by
  induction j using Fin.induction with
  | zero => simp only [chainVertex_zero]; exact .rfl
  | succ i ih => exact ih.trans (I.chain_adj m e i).reachable

/-- The endpoints of every old edge remain reachable after subdivision. -/
theorem endpoints_reachable (e : E) :
    (I.subdivide m).graph.Reachable (.inl (I.left e)) (.inl (I.right e)) := by
  simpa using I.chain_reachable m e (Fin.last (m + 1))

theorem old_reachable {u v : V} (h : I.graph.Reachable u v) :
    (I.subdivide m).graph.Reachable (.inl u) (.inl v) :=
  I.reachable_map Sum.inl (I.endpoints_reachable m) h

/-- Subdivision preserves connectedness, including the zero-subdivision case. -/
theorem subdivide_connected (h : I.graph.Connected) : (I.subdivide m).graph.Connected := by
  obtain ⟨v⟩ := h.nonempty
  have reach (w : SubVertex (V := V) (E := E) m) :
      (I.subdivide m).graph.Reachable (.inl v) w := by
    cases w with
    | inl w => exact I.old_reachable m (h v w)
    | inr p =>
      apply (I.old_reachable m (h v (I.left p.1))).trans
      simpa using I.chain_reachable m p.1 ⟨p.2.val + 1, by omega⟩
  exact { preconnected := fun u w => (reach u).symm.trans (reach w)
          nonempty := ⟨.inl v⟩ }

/-! ## Explicit bipartitions and parity -/

/-- Alternation on a chain, starting from the given Boolean colour. -/
def alternate (b : Bool) (j : ℕ) : Bool := if j % 2 = 0 then b else !b

@[simp] theorem alternate_zero (b : Bool) : alternate b 0 = b := by simp [alternate]

theorem alternate_succ (b : Bool) (j : ℕ) : alternate b (j + 1) = !(alternate b j) := by
  have hj := Nat.mod_lt j (by decide : 0 < 2)
  have hj' := Nat.mod_lt (j + 1) (by decide : 0 < 2)
  by_cases h : j % 2 = 0
  · have h' : (j + 1) % 2 ≠ 0 := by omega
    simp [alternate, h, h']
  · have h' : (j + 1) % 2 = 0 := by omega
    simp [alternate, h, h']

theorem alternate_ne_succ (b : Bool) (j : ℕ) : alternate b j ≠ alternate b (j + 1) := by
  rw [alternate_succ]
  cases alternate b j <;> decide

/-- Odd-length chains keep the original sides; even-length chains put all old
vertices on the same side. -/
def oldColor (c : V → Bool) (v : V) : Bool := if m % 2 = 0 then c v else false

def subColor (c : V → Bool) : SubVertex (V := V) (E := E) m → Bool
  | .inl v => oldColor m c v
  | .inr (e, i) => alternate (oldColor m c (I.left e)) (i.val + 1)

theorem color_end (c : V → Bool) (hc : ∀ e, c (I.left e) ≠ c (I.right e)) (e : E) :
    oldColor m c (I.right e) = alternate (oldColor m c (I.left e)) (m + 1) := by
  have hm := Nat.mod_lt m (by decide : 0 < 2)
  by_cases h : m % 2 = 0
  · have h' : (m + 1) % 2 ≠ 0 := by omega
    have he := hc e
    cases hl : c (I.left e) <;> cases hr : c (I.right e) <;>
      simp_all [oldColor, alternate]
  · have h' : (m + 1) % 2 = 0 := by omega
    simp [oldColor, alternate, h, h']

theorem subColor_chainVertex (c : V → Bool)
    (hc : ∀ e, c (I.left e) ≠ c (I.right e)) (e : E) (j : Fin (m + 2)) :
    I.subColor m c (I.chainVertex m e j) = alternate (oldColor m c (I.left e)) j.val := by
  by_cases h₀ : j.val = 0
  · simp [chainVertex, h₀, subColor]
  · by_cases h₁ : j.val = m + 1
    · simpa [chainVertex, h₀, h₁, subColor] using I.color_end m c hc e
    · have hj : j.val - 1 + 1 = j.val := by omega
      simp [chainVertex, h₀, h₁, subColor, hj]

theorem subColor_proper (c : V → Bool) (hc : ∀ e, c (I.left e) ≠ c (I.right e))
    (p : SubEdge (E := E) m) :
    I.subColor m c ((I.subdivide m).left p) ≠ I.subColor m c ((I.subdivide m).right p) := by
  change I.subColor m c (I.chainLeft m p.1 p.2) ≠ I.subColor m c (I.chainRight m p.1 p.2)
  rw [← chainVertex_castSucc, ← chainVertex_succ, subColor_chainVertex _ _ _ hc,
    subColor_chainVertex _ _ _ hc]
  exact alternate_ne_succ _ _

theorem subdivide_bipartite (c : V → Bool) (hc : ∀ e, c (I.left e) ≠ c (I.right e)) :
    (I.subdivide m).graph.IsBipartite :=
  (I.subdivide m).bipartite (I.subColor m c) (I.subColor_proper m c hc)

end Erdos571.Rooted.Incidence
