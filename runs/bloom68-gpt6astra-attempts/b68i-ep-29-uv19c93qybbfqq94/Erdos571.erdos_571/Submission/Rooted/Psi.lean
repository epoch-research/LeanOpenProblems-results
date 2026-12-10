import Submission.Rooted.Subdivision
import Submission.Rooted.Power

/-!
# The rooted subdivision–apex operation

`F.psi c m` is Ψ_(m+1)(F): subdivide each core edge into a path of length
`m+1`, keep the old roots, and add one new root adjacent to every old nonroot
in each used original side.  Unused apices are omitted.  In particular `m=0`
is densification, not an exceptional or degenerate construction.
-/

namespace Erdos571.Rooted.Graph

open Function Finset

variable (F : Graph) (c : F.Bicoloring) (m : ℕ)

/-- Exactly the original bipartition classes containing a nonroot. -/
def UsedSide := {s : Bool // ∃ n : F.Nonroot, c.side (.inr n) = s}

noncomputable instance usedSideFintype : Fintype (F.UsedSide c) := by
  classical
  unfold UsedSide
  infer_instance

/-- The retained apex to which an old nonroot is attached. -/
def apexOf (n : F.Nonroot) : F.UsedSide c := ⟨c.side (.inr n), n, rfl⟩

abbrev PsiRoot := F.Root ⊕ F.UsedSide c
abbrev PsiNonroot := F.Nonroot ⊕ (F.Edge × Fin m)
abbrev PsiEdge := F.Nonroot ⊕ (F.Edge × Fin (m + 1))
abbrev PsiVertex := F.PsiRoot c ⊕ F.PsiNonroot m

/-- Repartition the subdivision vertices into old roots and nonroots. -/
def subIntoPsi : Incidence.SubVertex (V := F.Vertex) (E := F.Edge) m ↪ F.PsiVertex c m where
  toFun
    | .inl (.inl r) => .inl (.inl r)
    | .inl (.inr n) => .inr (.inl n)
    | .inr p => .inr (.inr p)
  inj' := by
    intro u v h
    cases u with
    | inl u =>
      cases v with
      | inl v => cases u <;> cases v <;> simp_all
      | inr v => cases u <;> simp_all
    | inr u =>
      cases v with
      | inl v => cases v <;> simp_all
      | inr v => simpa using h

@[simp] theorem subIntoPsi_old_root (r : F.Root) :
    F.subIntoPsi c m (.inl (.inl r)) = .inl (.inl r) := rfl

@[simp] theorem subIntoPsi_old_nonroot (n : F.Nonroot) :
    F.subIntoPsi c m (.inl (.inr n)) = .inr (.inl n) := rfl

@[simp] theorem subIntoPsi_internal (p : F.Edge × Fin m) :
    F.subIntoPsi c m (.inr p) = .inr (.inr p) := rfl

theorem subIntoPsi_ne_apex (v : Incidence.SubVertex (V := F.Vertex) (E := F.Edge) m)
    (s : F.UsedSide c) : F.subIntoPsi c m v ≠ .inl (.inr s) := by
  cases v with
  | inl v => cases v <;> simp
  | inr p => simp

/-- Endpoint presentation of Ψ.  Apex edges and path edges have disjoint labels. -/
def psiEnds : Incidence (F.PsiVertex c m) (F.PsiEdge m) where
  left
    | .inl n => .inl (.inr (F.apexOf c n))
    | .inr p => F.subIntoPsi c m ((F.ends.subdivide m).left p)
  right
    | .inl n => .inr (.inl n)
    | .inr p => F.subIntoPsi c m ((F.ends.subdivide m).right p)
  ne := by
    rintro (n | p)
    · simp
    · exact (F.ends.subdivide m).map (F.subIntoPsi c m) |>.ne p
  unique := by
    rintro (n | p) (k | q) h
    · rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · simpa using h
      · simp at h
    · rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact (F.subIntoPsi_ne_apex c m _ _ h.symm).elim
      · exact (F.subIntoPsi_ne_apex c m _ _ h.symm).elim
    · rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · exact (F.subIntoPsi_ne_apex c m _ _ h).elim
      · exact (F.subIntoPsi_ne_apex c m _ _ h).elim
    · exact congrArg Sum.inr (((F.ends.subdivide m).map (F.subIntoPsi c m)).unique p q h)

private theorem psi_independent (e : F.PsiEdge m) :
    (∃ n, (F.psiEnds c m).left e = Sum.inr n) ∨
      (∃ n, (F.psiEnds c m).right e = Sum.inr n) := by
  cases e with
  | inl n => exact Or.inr ⟨.inl n, rfl⟩
  | inr p =>
    obtain ⟨e, i⟩ := p
    by_cases hi : i.val = 0
    · by_cases hj : i.val = m
      · rcases F.independent e with ⟨n, hn⟩ | ⟨n, hn⟩
        · exact Or.inl ⟨.inl n, by
            change F.subIntoPsi c m (F.ends.chainLeft m e i) = _
            rw [Incidence.chainLeft, dif_pos hi, hn]
            rfl⟩
        · exact Or.inr ⟨.inl n, by
            change F.subIntoPsi c m (F.ends.chainRight m e i) = _
            rw [Incidence.chainRight, dif_pos hj, hn]
            rfl⟩
      · exact Or.inr ⟨.inr (e, ⟨i.val, by omega⟩), by
          change F.subIntoPsi c m (F.ends.chainRight m e i) = _
          rw [Incidence.chainRight, dif_neg hj]
          rfl⟩
    · exact Or.inl ⟨.inr (e, ⟨i.val - 1, by omega⟩), by
        change F.subIntoPsi c m (F.ends.chainLeft m e i) = _
        rw [Incidence.chainLeft, dif_neg hi]
        rfl⟩

/-- Ψ_(m+1), with only the used apices retained. -/
noncomputable def psi : Graph where
  Root := F.PsiRoot c
  Nonroot := F.PsiNonroot m
  Edge := F.PsiEdge m
  rootFintype := inferInstance
  nonrootFintype := inferInstance
  edgeFintype := inferInstance
  ends := F.psiEnds c m
  independent := F.psi_independent c m

@[simp] theorem psi_a : (F.psi c m).a = F.a + m * F.b := by
  change Fintype.card (F.Nonroot ⊕ (F.Edge × Fin m)) = F.a + m * F.b
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  simp [a, b, Nat.mul_comm]

@[simp] theorem psi_b : (F.psi c m).b = F.a + (m + 1) * F.b := by
  change Fintype.card (F.Nonroot ⊕ (F.Edge × Fin (m + 1))) = F.a + (m + 1) * F.b
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  simp [a, b, Nat.mul_comm]

@[simp] theorem psi_r : (F.psi c m).r = F.r + Fintype.card (F.UsedSide c) := by
  change Fintype.card (F.Root ⊕ F.UsedSide c) = F.r + Fintype.card (F.UsedSide c)
  rw [Fintype.card_sum]
  rfl

theorem psi_roots_nonempty (h : Nonempty F.Root) : Nonempty (F.psi c m).Root :=
  h.map Sum.inl

theorem psi_nonroots_nonempty (h : Nonempty F.Nonroot) : Nonempty (F.psi c m).Nonroot :=
  h.map Sum.inl

/-- The subdivision of the old core sits inside Ψ. -/
def psiSubHom : (F.ends.subdivide m).graph →g (F.psi c m).toSimpleGraph where
  toFun := F.subIntoPsi c m
  map_rel' := by
    rintro u v ⟨p, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
    · exact ⟨.inr p, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inr p, Or.inr ⟨rfl, rfl⟩⟩

theorem apex_adj (n : F.Nonroot) :
    (F.psi c m).toSimpleGraph.Adj (.inl (.inr (F.apexOf c n))) (.inr (.inl n)) :=
  (F.psi c m).ends.left_adj_right (.inl n)

/-- Each retained apex has a neighbor, so the operation preserves connectedness. -/
theorem psi_connected (h : F.toSimpleGraph.Connected) : (F.psi c m).toSimpleGraph.Connected := by
  have hsub := F.ends.subdivide_connected m h
  obtain ⟨v⟩ := h.nonempty
  have reach (w : Incidence.SubVertex (V := F.Vertex) (E := F.Edge) m) :
      (F.psi c m).toSimpleGraph.Reachable (F.subIntoPsi c m (.inl v)) (F.subIntoPsi c m w) :=
    (hsub (.inl v) w).map (F.psiSubHom c m)
  have allreach (w : (F.psi c m).Vertex) :
      (F.psi c m).toSimpleGraph.Reachable (F.subIntoPsi c m (.inl v)) w := by
    rcases w with (r | s) | (n | p)
    · exact reach (.inl (.inl r))
    · obtain ⟨n, hn⟩ := s.prop
      have hs : F.apexOf c n = s := Subtype.ext hn
      exact (reach (.inl (.inr n))).trans (by
        rw [← hs]
        exact (F.apex_adj c m n).symm.reachable)
    · exact reach (.inl (.inr n))
    · exact reach (.inr p)
  exact { preconnected := fun u w => (allreach u).symm.trans (allreach w)
          nonempty := ⟨F.subIntoPsi c m (.inl v)⟩ }

/-- The explicit colouring of Ψ, including the even-path-length case. -/
def psiSide : F.PsiVertex c m → Bool
  | .inl (.inl r) => Incidence.oldColor m c.side (.inl r)
  | .inl (.inr s) => !(if m % 2 = 0 then s.val else false)
  | .inr (.inl n) => Incidence.oldColor m c.side (.inr n)
  | .inr (.inr p) => F.ends.subColor m c.side (.inr p)

@[simp] theorem psiSide_sub (v : Incidence.SubVertex (V := F.Vertex) (E := F.Edge) m) :
    F.psiSide c m (F.subIntoPsi c m v) = F.ends.subColor m c.side v := by
  rcases v with (r | n) | p <;> rfl

def psiColoring : (F.psi c m).Bicoloring where
  side := F.psiSide c m
  proper := by
    rintro (n | p)
    · change (!(if m % 2 = 0 then c.side (.inr n) else false)) ≠
        (if m % 2 = 0 then c.side (.inr n) else false)
      cases (if m % 2 = 0 then c.side (.inr n) else false) <;> decide
    · change F.psiSide c m (F.subIntoPsi c m ((F.ends.subdivide m).left p)) ≠
        F.psiSide c m (F.subIntoPsi c m ((F.ends.subdivide m).right p))
      simpa only [psiSide_sub] using F.ends.subColor_proper m c.side c.proper p

theorem psi_bipartite : (F.psi c m).toSimpleGraph.IsBipartite :=
  (F.psiColoring c m).isBipartite

theorem psi_admissible (h : F.Admissible) : (F.psi c m).Admissible where
  roots_nonempty := F.psi_roots_nonempty c m h.roots_nonempty
  nonroots_nonempty := F.psi_nonroots_nonempty c m h.nonroots_nonempty
  connected := F.psi_connected c m h.connected
  bipartite := F.psi_bipartite c m

/-- The requested ℓ-indexed count formulas, for every positive path length. -/
theorem psi_counts (l : ℕ) (hl : 1 ≤ l) :
    (F.psi c (l - 1)).a = F.a + (l - 1) * F.b ∧
      (F.psi c (l - 1)).b = F.a + l * F.b := by
  simp [show l - 1 + 1 = l by omega]

end Erdos571.Rooted.Graph
