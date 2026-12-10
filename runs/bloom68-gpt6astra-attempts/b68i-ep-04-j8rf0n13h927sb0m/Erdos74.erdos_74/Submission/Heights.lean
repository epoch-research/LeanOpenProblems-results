import Submission.Basic

/-! Integer heights and homomorphisms to odd cycles. -/
namespace Erdos74Proof
open SimpleGraph
open scoped Fin.NatCast


-- The integer (unreduced) label used after extending the height function.
def rawLabel (s h : ℕ) : ℕ := h + (h+s)%2

theorem rawLabel_step {s s' h h' : ℕ}
    (hs : s < 2) (hs' : s' < 2) (hne : s ≠ s')
    (hh : h ≤ h' + 1) (hh' : h' ≤ h + 1) :
    rawLabel s h + 1 = rawLabel s' h' ∨
      rawLabel s' h' + 1 = rawLabel s h := by
  unfold rawLabel
  omega

def heightLabel (d s h : ℕ) : Fin (d+1) :=
  ↑(rawLabel s h)

theorem natLabel_adj {d a b : ℕ} (hd : 2 ≤ d)
    (hab : a+1 = b ∨ b+1 = a) :
    (cycleGraph (d+1)).Adj
      (⟨a % (d+1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d+1))
      (⟨b % (d+1), Nat.mod_lt _ (Nat.succ_pos d)⟩ : Fin (d+1)) := by
  cases d with
  | zero => omega
  | succ n =>
    rw [cycleGraph_adj]
    change (↑a : Fin (n+2)) - (↑b : Fin (n+2)) = 1 ∨
      (↑b : Fin (n+2)) - (↑a : Fin (n+2)) = 1
    rcases hab with hab | hab
    · subst b
      right
      simp
    · subst a
      left
      simp

theorem heightLabel_step {d s s' h h' : ℕ}
    (hd : 2 ≤ d) (hs : s < 2) (hs' : s' < 2) (hne : s ≠ s')
    (hh : h ≤ h'+1) (hh' : h' ≤ h+1) :
    (cycleGraph (d+1)).Adj (heightLabel d s h) (heightLabel d s' h') := by
  exact natLabel_adj hd (rawLabel_step hs hs' hne hh hh')

theorem heightLabel_endpoints {d s : ℕ}
    (hd : 2 ≤ d) (heven : Even d) (hs : s < 2) :
    (cycleGraph (d+1)).Adj (heightLabel d s 0) (heightLabel d s d) := by
  have hm : d % 2 = 0 := Nat.even_iff.mp heven
  have hzero : rawLabel s 0 = s := by simp [rawLabel, Nat.mod_eq_of_lt hs]
  have hlast : rawLabel s d = d+s := by
    simp [rawLabel, Nat.add_mod, hm, Nat.mod_eq_of_lt hs]
  unfold heightLabel
  rw [hzero, hlast]
  cases d with
  | zero => omega
  | succ n =>
    rw [cycleGraph_adj]
    change (↑s : Fin (n+2)) - ↑(n+1+s : ℕ) = 1 ∨
      (↑(n+1+s : ℕ) : Fin (n+2)) - (↑s : Fin (n+2)) = 1
    left
    apply sub_eq_iff_eq_add.mpr
    have heq : 1 + (n+1+s) = (n+2)+s := by omega
    calc
      (↑s : Fin (n+2)) = ↑((n+2)+s) := by simp
      _ = ↑(1+(n+1+s)) := congrArg (fun x : ℕ => (↑x : Fin (n+2))) heq.symm
      _ = 1 + ↑(n+1+s) := by simp

-- Conditional readout lemma: the global extension proof needs only these local data.
theorem hom_of_integer_heights {V : Type*} (G : SimpleGraph V)
    {d : ℕ} (hd : 2 ≤ d) (heven : Even d)
    (sigma height : V → ℕ) (hsigma : ∀ v, sigma v < 2)
    (hedge : ∀ u v, G.Adj u v →
      (sigma u ≠ sigma v ∧ height u ≤ height v+1 ∧ height v ≤ height u+1) ∨
      (sigma u = sigma v ∧
        ((height u = 0 ∧ height v = d) ∨ (height u = d ∧ height v = 0)))) :
    Nonempty (G →g cycleGraph (d+1)) := by
  refine ⟨⟨fun v => heightLabel d (sigma v) (height v), ?_⟩⟩
  intro u v huv
  rcases hedge u v huv with hp | ⟨hs, hb⟩
  · exact heightLabel_step hd (hsigma u) (hsigma v) hp.1 hp.2.1 hp.2.2
  · rcases hb with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hs, hu, hv]
      exact heightLabel_endpoints hd heven (hsigma v)
    · rw [hs, hu, hv]
      exact (heightLabel_endpoints hd heven (hsigma v)).symm

/-- Natural-number lower-envelope extension, formulated with walks so disconnected
vertices need no special metric convention.  This lemma works even for infinite V. -/
theorem integer_height_extension {V : Type*} (P : SimpleGraph V)
    (d : ℕ) (S : Set V) (a : V → ℕ)
    (hbound : ∀ z ∈ S, a z ≤ d)
    (hcompat : ∀ x ∈ S, ∀ z ∈ S, ∀ w : P.Walk x z,
      a x ≤ a z + w.length) :
    ∃ H : V → ℕ, (∀ v, H v ≤ d) ∧ (∀ z ∈ S, H z = a z) ∧
      (∀ u v, P.Adj u v → H u ≤ H v+1 ∧ H v ≤ H u+1) := by
  classical
  let C (v : V) : Set ℕ := {n | n = d ∨
    ∃ z ∈ S, ∃ w : P.Walk v z, n = a z+w.length}
  have hnonempty (v : V) : (C v).Nonempty := ⟨d, Or.inl rfl⟩
  let H (v : V) : ℕ := sInf (C v)
  have hmem (v : V) : H v ∈ C v := Nat.sInf_mem (hnonempty v)
  have hcap (v : V) : H v ≤ d := Nat.sInf_le (Or.inl rfl : d ∈ C v)
  have hwalk (v z : V) (hz : z ∈ S) (w : P.Walk v z) :
      H v ≤ a z+w.length :=
    Nat.sInf_le (Or.inr ⟨z, hz, w, rfl⟩ : a z+w.length ∈ C v)
  have hdata (z : V) (hz : z ∈ S) : H z = a z := by
    apply le_antisymm
    · simpa using hwalk z z hz .nil
    · rcases hmem z with he | ⟨x, hx, w, he⟩
      · rw [he]
        exact hbound z hz
      · rw [he]
        exact hcompat z hz x hx w
  have hstep (u v : V) (huv : P.Adj u v) : H u ≤ H v+1 := by
    rcases hmem v with he | ⟨z, hz, w, he⟩
    · rw [he]
      exact (hcap u).trans (Nat.le_succ d)
    · have hw := hwalk u z hz (w.cons huv)
      simp only [SimpleGraph.Walk.length_cons] at hw
      omega
  exact ⟨H, hcap, hdata, fun u v h => ⟨hstep u v h, hstep v u h.symm⟩⟩

/-- Edgewise one-sided height bounds telescope along any walk. -/
theorem walk_height_bound {V : Type*} (P : SimpleGraph V) (a : V → ℕ)
    (hstep : ∀ u v, P.Adj u v → a u ≤ a v+1)
    {u v : V} (w : P.Walk u v) : a u ≤ a v+w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv w ih =>
    have hu := hstep u v huv
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Binary boundary extension. Only the opposite boundary sets must be separated.
This is the simpler height lemma needed in the final discrete formulation. -/
theorem integer_separator {V : Type*} (P : SimpleGraph V)
    (d : ℕ) (Z0 Z1 : Set V)
    (hsep : ∀ x ∈ Z1, ∀ z ∈ Z0, ∀ w : P.Walk x z, d ≤ w.length) :
    ∃ H : V → ℕ, (∀ v, H v ≤ d) ∧
      (∀ z ∈ Z0, H z = 0) ∧ (∀ z ∈ Z1, H z = d) ∧
      (∀ u v, P.Adj u v → H u ≤ H v+1 ∧ H v ≤ H u+1) := by
  classical
  let C (v : V) : Set ℕ := {n | n = d ∨
    ∃ z ∈ Z0, ∃ w : P.Walk v z, n = w.length}
  have hnonempty (v : V) : (C v).Nonempty := ⟨d, Or.inl rfl⟩
  let H (v : V) : ℕ := sInf (C v)
  have hmem (v : V) : H v ∈ C v := Nat.sInf_mem (hnonempty v)
  have hcap (v : V) : H v ≤ d := Nat.sInf_le (Or.inl rfl : d ∈ C v)
  have hwalk (v z : V) (hz : z ∈ Z0) (w : P.Walk v z) : H v ≤ w.length :=
    Nat.sInf_le (Or.inr ⟨z, hz, w, rfl⟩ : w.length ∈ C v)
  have hzero (z : V) (hz : z ∈ Z0) : H z = 0 := by
    have h := hwalk z z hz .nil
    simpa using h
  have hone (z : V) (hz : z ∈ Z1) : H z = d := by
    apply le_antisymm (hcap z)
    rcases hmem z with he | ⟨x, hx, w, he⟩
    · omega
    · rw [he]
      exact hsep z hz x hx w
  have hstep (u v : V) (huv : P.Adj u v) : H u ≤ H v+1 := by
    rcases hmem v with he | ⟨z, hz, w, he⟩
    · rw [he]
      exact (hcap u).trans (Nat.le_succ d)
    · have hw := hwalk u z hz (w.cons huv)
      simp only [SimpleGraph.Walk.length_cons] at hw
      omega
  exact ⟨H, hcap, hzero, hone, fun u v h => ⟨hstep u v h, hstep v u h.symm⟩⟩


end Erdos74Proof
