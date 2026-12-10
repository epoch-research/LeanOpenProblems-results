import Submission.Proof.Work.SafePacket26

/-! # Uniform endpoint cut menus before the configuration or its active slots

At bounded arity there are only finitely many numerical schedule types. The
strict-radius constant may be increased without changing any endpoint, wall,
edge set or price.
-/
namespace Erdos1083.Safe26

open PolarForest32 PolarClaims5 Finset
noncomputable section

variable {a b : ℕ} {F : Family a b} {i : F.ι} {h j N M : ℕ}

private def enlargeLeaf (l : StrictLeaf F N i) (h : N ≤ M) : StrictLeaf F M i where
  r := l.r
  r_one := l.r_one
  half := l.half
  comparable := l.comparable.trans (Nat.mul_le_mul_right l.r h)
  Xc := l.Xc
  Yc := l.Yc
  X_sub := l.X_sub
  Y_sub := l.Y_sub
  X_size := l.X_size
  Y_size := l.Y_size
  E := l.E
  eligible := l.eligible
  ends := l.ends

def Packet.enlarge {E : Finset (F.Pair i)} {p : F.Left i → Pt h} {q : F.Right i → Pt j}
    {ε η : ℝ} (t : Packet F E p q ε η N) (hNM : N ≤ M) : Packet F E p q ε η M where
  rx := t.rx
  ry := t.ry
  rx_ne := t.rx_ne
  ry_ne := t.ry_ne
  rx_deg := t.rx_deg.trans hNM
  ry_deg := t.ry_deg.trans hNM
  ns := t.ns
  fan := t.fan.trans hNM
  strict k := enlargeLeaf (t.strict k) hNM
  cover := t.cover
  pack := t.pack

variable (F) (ε η : ℝ) (DX DY : ℕ)

def Entry (N h j cx cy : ℕ) : Prop :=
  ∀ i : F.ι, N ≤ F.R i → ∀ E : Finset (F.Pair i), E ⊆ F.flags i →
  ∀ (p : F.Left i → Pt h) (q : F.Right i → Pt j),
  (∀ y ∈ F.Y i, Relations (probe E Prod.fst Prod.snd p y) (h-cx) DX) →
  (∀ x ∈ F.X i, Relations (probe E Prod.snd Prod.fst q x) (j-cy) DY) →
  Nonempty (Packet F E p q ε η N)

variable {F ε η DX DY}

theorem Entry.enlarge {h j cx cy : ℕ} (run : Entry F ε η DX DY N h j cx cy) (hn : N ≤ M) :
    Entry F ε η DX DY M h j cx cy := by
  intro i hi E he p q hp hq
  exact (run i (hn.trans hi) E he p q hp hq).map fun t => t.enlarge hn

/-- One envelope covering ALL feasible schedule choices through arity `m`. -/
theorem uniform_menu (hp : Provider F ε) (hη : 0 < η) (m DX DY : ℕ) :
    ∃ N : ℕ, ∀ h ≤ m, ∀ j ≤ m, ∀ cx ≤ h, ∀ cy ≤ j,
      Nonempty (Polar24.Schedule a b h j cx cy) → Entry F ε η DX DY N h j cx cy := by
  classical
  let T := Fin (m+1) × Fin (m+1) × Fin (m+1) × Fin (m+1)
  let Menu (k : T) (N : ℕ) := ↑k.2.2.1 ≤ (k.1:ℕ) → ↑k.2.2.2 ≤ (k.2.1:ℕ) →
    Nonempty (Polar24.Schedule a b k.1 k.2.1 k.2.2.1 k.2.2.2) →
    Entry F ε η DX DY N k.1 k.2.1 k.2.2.1 k.2.2.2
  have chooseN (k : T) : ∃ N : ℕ, Menu k N := by
    by_cases ok : ↑k.2.2.1 ≤ (k.1:ℕ) ∧ ↑k.2.2.2 ≤ (k.2.1:ℕ) ∧
        Nonempty (Polar24.Schedule a b k.1 k.2.1 k.2.2.1 k.2.2.2)
    · obtain ⟨l,r,⟨s⟩⟩ := ok
      obtain ⟨N,H⟩ := hp _ _ _ _ DX DY l r s η hη
      exact ⟨N,fun _ _ _ => H⟩
    · exact ⟨0,fun l r s => (ok ⟨l,r,s⟩).elim⟩
  choose n hn using chooseN
  refine ⟨univ.sup n,?_⟩
  intro h hh j hj cx hc cy hd s
  let k : T := (⟨h,by omega⟩, ⟨j,by omega⟩, ⟨cx,by omega⟩, ⟨cy,by omega⟩)
  exact (hn k hc hd s).enlarge (le_sup (f := n) (mem_univ k))

end
end Erdos1083.Safe26
