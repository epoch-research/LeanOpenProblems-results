import Submission.RootedAnchoredCompatibility

/-! Connectivity and nonroot color classes for root-aware anchored subdivisions. -/

open SimpleGraph Function
open scoped Fin.NatCast

namespace Erdos571.AnchoredPaths

variable {A B : Type*}

structure HasCoreEdges (F : SimpleGraph (A ⊕ B)) (k : ℕ)
    (H : SimpleGraph (Vertex F k)) : Prop where
  direct : k = 0 → ∀ a b, F.Adj (.inl a) (.inr b) → H.Adj (.inl (.inl a)) (.inl (.inr b))
  first : ∀ (e : Edge F) (i : Fin k), i.val = 0 →
    H.Adj (.inl (.inl e.1.1)) (.inr (.inr (e, i)))
  last : ∀ (e : Edge F) (i : Fin k), i.val + 1 = k →
    H.Adj (.inr (.inr (e, i))) (.inl (.inr e.1.2))
  middle : ∀ (e : Edge F) (i j : Fin k), i.val + 1 = j.val →
    H.Adj (.inr (.inr (e, i))) (.inr (.inr (e, j)))

namespace HasCoreEdges

variable {F : SimpleGraph (A ⊕ B)} {k : ℕ} {H : SimpleGraph (Vertex F k)}

theorem reachable_mid (h : HasCoreEdges F k H) (e : Edge F) (i : Fin k) :
    H.Reachable (.inl (.inl e.1.1)) (.inr (.inr (e, i))) := by
  have aux : ∀ n (hn : n < k),
      H.Reachable (.inl (.inl e.1.1)) (.inr (.inr (e, ⟨n, hn⟩))) := by
    intro n
    induction n with
    | zero =>
      intro hn
      exact (h.first e ⟨0, hn⟩ rfl).reachable
    | succ n ih =>
      intro hn
      have hn' : n < k := by omega
      exact (ih hn').trans ((h.middle e ⟨n, hn'⟩ ⟨n+1, hn⟩ rfl).reachable)
  exact aux i.val i.isLt

theorem reachable_edge (h : HasCoreEdges F k H) (e : Edge F) :
    H.Reachable (.inl (.inl e.1.1)) (.inl (.inr e.1.2)) := by
  cases k with
  | zero => exact (h.direct rfl e.1.1 e.1.2 e.2).reachable
  | succ k =>
    exact (h.reachable_mid e (Fin.last k)).trans
      ((h.last e (Fin.last k) (by simp)).reachable)

theorem reachable_of_adj (h : HasCoreEdges F k H)
    (hAA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hBB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    {u v : A ⊕ B} (huv : F.Adj u v) : H.Reachable (.inl u) (.inl v) := by
  cases u with
  | inl a =>
    cases v with
    | inl a' => exact (hAA a a' huv).elim
    | inr b => exact h.reachable_edge ⟨(a,b), huv⟩
  | inr b =>
    cases v with
    | inl a => exact (h.reachable_edge ⟨(a,b), huv.symm⟩).symm
    | inr b' => exact (hBB b b' huv).elim

theorem reachable_of_walk (h : HasCoreEdges F k H)
    (hAA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hBB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    {u v : A ⊕ B} (p : F.Walk u v) : H.Reachable (.inl u) (.inl v) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj p ih => exact (h.reachable_of_adj hAA hBB hadj).trans ih

theorem reachable_old (h : HasCoreEdges F k H) (hF : F.Preconnected)
    (hAA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hBB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) (u v : A ⊕ B) :
    H.Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := hF u v
  exact h.reachable_of_walk hAA hBB p

theorem connected (h : HasCoreEdges F k H) (hF : F.Preconnected)
    (hAA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hBB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (a : A) (b : B)
    (ha : H.Adj (.inl (.inl a)) (.inr (.inl false)))
    (hb : H.Adj (.inl (.inr b)) (.inr (.inl true))) : H.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  refine ⟨.inl (.inl a), ?_⟩
  intro v
  cases v with
  | inl v => exact h.reachable_old hF hAA hBB _ v
  | inr v =>
    cases v with
    | inl c =>
      cases c
      · exact ha.reachable
      · exact (h.reachable_old hF hAA hBB _ (.inr b)).trans hb.reachable
    | inr ei =>
      exact (h.reachable_old hF hAA hBB _ (.inl ei.1.1.1)).trans
        (h.reachable_mid ei.1 ei.2)

end HasCoreEdges

theorem edge_nonempty_of_preconnected {F : SimpleGraph (A ⊕ B)}
    (hF : F.Preconnected) (hAA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (a : A) (b : B) : Nonempty (Edge F) := by
  obtain ⟨p⟩ := hF (.inl a) (.inr b)
  cases p with
  | cons hadj p =>
    rename_i v
    cases v with
    | inl a' => exact (hAA a a' hadj).elim
    | inr b' => exact ⟨⟨(a,b'), hadj⟩⟩

theorem nonroots_both_colors (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (a : A) (b : B) (ha : Sum.inl a ∉ R) (hb : Sum.inr b ∉ R) [Nonempty (Edge F)] :
    (∃ u : Vertex F k, u ∉ RootedAnchored.roots F R k ∧ color F k u = 0) ∧
    (∃ v : Vertex F k, v ∉ RootedAnchored.roots F R k ∧ color F k v = 1) := by
  refine ⟨⟨.inl (.inl a), ha, rfl⟩, ?_⟩
  by_cases hk : ((k+1 : ℕ) : Fin 2) = 1
  · exact ⟨.inl (.inr b), hb, hk⟩
  · have hkpos : 0 < k := by
      by_contra h
      have : k = 0 := by omega
      simp [this] at hk
    let e : Edge F := Classical.choice inferInstance
    exact ⟨.inr (.inr (e, ⟨0, hkpos⟩)), fun h => h, rfl⟩

end Erdos571.AnchoredPaths

