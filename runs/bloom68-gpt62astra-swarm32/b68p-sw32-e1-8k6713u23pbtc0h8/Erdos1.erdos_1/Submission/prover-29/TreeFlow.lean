import Submission.TreeBasic

/-!
# Integral flows through a stopping tree

`Flow t k r c P` records an assignment with integral input `k`, return `r`, total
output `c`, and a predicate `P` witnessed by a zero assignment. Every local output
must be a trit. In a closed assignment `k=r`; then either the assignment vanishes
or its total output has size at least one more than the target height.
-/

namespace ErdosOne

inductive Flow : HitTree → ℤ → ℤ → ℤ → Prop → Prop where
  | bad (k : ℤ) {P : Prop} (hp : P) : Flow .bad k 0 0 P
  | good {k y : ℤ} {P : Prop} (h : |2*y-k| ≤ 1) (hp : y = 0 → P) :
      Flow .good k y (2*y-k) P
  | fork {l r : HitTree} {k u a b c e : ℤ} {L R P : Prop}
      (h : |2*u-k| ≤ 1) (hl : Flow l u a c L) (hr : Flow r (k-u) b e R)
      (hp : u=0 → L → R → P) : Flow (.fork l r) k (a+b) (2*u-k+c+e) P

private lemma split_range {k u : ℤ} (h : |2*u-k| ≤ 1) (hk : 0 ≤ k) :
    0 ≤ u ∧ u ≤ k := by
  have h' := abs_le.mp h
  omega

/-- Change the sign of every assigned variable. -/
lemma Flow.neg {t : HitTree} {k r c : ℤ} {P : Prop} (h : Flow t k r c P) :
    Flow t (-k) (-r) (-c) P := by
  induction h with
  | bad k hp => simpa using Flow.bad (-k) hp
  | @good k y P h hp =>
    have h' : |2*(-y)-(-k)| ≤ 1 := by rw [show 2*(-y)-(-k) = -(2*y-k) by ring, abs_neg]; exact h
    have g := Flow.good h' (show -y=0 → P by simpa using hp)
    have he : 2*(-y)-(-k) = -(2*y-k) := by ring
    simpa only [he] using g
  | @fork l r k u a b c e L R P h hl hr hp il ir =>
    have h' : |2*(-u)-(-k)| ≤ 1 := by rw [show 2*(-u)-(-k) = -(2*u-k) by ring, abs_neg]; exact h
    have ir' : Flow r (-k-(-u)) (-b) (-e) R := by rw [show -k-(-u) = -(k-u) by ring]; exact ir
    have g := Flow.fork h' il ir' (show -u=0 → L → R → P by simpa using hp)
    convert g using 1 <;> ring

lemma Flow.pos {t : HitTree} {k r c : ℤ} {P : Prop} (h : Flow t k r c P) :
    ∀ d : ℤ, t.valid d → 0 ≤ k →
    0 ≤ r ∧ r ≤ k ∧ (k=0 → P) ∧ (r=k → c=(d+1)*k) := by
  induction h with
  | bad k hp =>
    intro d hv hk
    exact ⟨le_rfl, hk, fun _ => hp, fun h => by rw [←h]; simp⟩
  | @good k y P h hp =>
    intro d hv hk
    have h0 : d=0 := hv
    obtain ⟨hy,hy'⟩ := split_range h hk
    refine ⟨hy,hy',fun h => hp (by omega),?_⟩
    intro h
    rw [h,h0]; ring
  | @fork l r k u a b c e L R P h hl hr hp il ir =>
    intro d hv hk
    obtain ⟨ul,ur⟩ := split_range h hk
    obtain ⟨al,au,az,ac⟩ := il (d-1) hv.1 ul
    obtain ⟨bl,bu,bz,bc⟩ := ir (d+1) hv.2 (by omega)
    refine ⟨by omega,by omega,fun hk0 => hp (by omega) (az (by omega)) (bz (by omega)),?_⟩
    intro hsum
    rw [ac (by omega),bc (by omega)]; ring

/-- Nontrivial closed flows have a large trit-sum. -/
lemma flow_protect_closed {t : HitTree} {k c : ℤ} {P : Prop} (h : Flow t k k c P)
    (d : ℕ) (hv : t.valid (d:ℤ)) : P ∨ (d:ℤ)+1 ≤ |c| := by
  rcases lt_trichotomy k 0 with hneg | hz | hpos
  · have e := (h.neg.pos d hv (by omega)).2.2.2 rfl
    right
    have hprod : (d:ℤ)+1 ≤ ((d:ℤ)+1)*(-k) := by nlinarith
    have a := le_abs_self (-c)
    rw [abs_neg] at a
    omega
  · exact Or.inl ((h.pos d hv hz.ge).2.2.1 hz)
  · right
    have e := (h.pos d hv hpos.le).2.2.2 rfl
    have hprod : (d:ℤ)+1 ≤ ((d:ℤ)+1)*k := by nlinarith
    have a := le_abs_self c
    omega

end ErdosOne