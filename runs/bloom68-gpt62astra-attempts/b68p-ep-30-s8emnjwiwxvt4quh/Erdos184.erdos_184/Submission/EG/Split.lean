import Submission.EG.Basic

/-! # Splitting a closed trail at a repeated vertex -/

namespace EG184

open Equiv
open scoped Classical

variable {E V : Type*} [Fintype E]

private theorem split_mem_orbit {p : Perm E} {x y : E} :
    y ∈ orbitSet p x ↔ p.SameCycle x y := by
  simp [orbitSet]

private theorem split_orbit_eq {p : Perm E} {x y : E} :
    orbitSet p x = orbitSet p y ↔ p.SameCycle x y := by
  constructor
  · intro he
    apply split_mem_orbit.mp
    rw [he]
    exact split_mem_orbit.mpr .rfl
  · intro h
    ext z
    rw [split_mem_orbit, split_mem_orbit]
    exact ⟨h.symm.trans, h.trans⟩

private theorem split_mem_family {p : Perm E} {s : Finset E} :
    s ∈ orbitFamily p ↔ ∃ x, orbitSet p x = s := by
  simp [orbitFamily]

/-- A forward-invariant predicate holds throughout a finite orbit once it holds at one point. -/
private theorem split_invariant {p : Perm E} {S : E → Prop}
    (step : ∀ x, S x → S (p x)) {x y : E} (h : p.SameCycle x y) (hx : S x) : S y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact step _ ih

private theorem split_orbit_agree {p q : Perm E} {x : E}
    (agree : ∀ z, p.SameCycle x z → p z = q z) : orbitSet p x = orbitSet q x := by
  have powers (n : ℕ) : (p ^ n) x = (q ^ n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' p, pow_succ' q, Perm.mul_apply, Perm.mul_apply, ← ih]
      exact agree _ Perm.SameCycle.rfl.pow_right
  have sc (r : Perm E) (y : E) : r.SameCycle x y ↔ ∃ n : ℕ, (r ^ n) x = y :=
    ⟨Perm.SameCycle.exists_nat_pow_eq, fun ⟨n, hn⟩ => ⟨n, hn⟩⟩
  ext y
  simp only [split_mem_orbit, sc, powers]

/-- The segment starting at `a` and ending just before the first `b` is closed under the
modified successor: its last step now returns to `a`. In particular `b` is not in its orbit. -/
private theorem split_separates [DecidableEq E] {p : Perm E} {a b : E}
    (hab : p.SameCycle a b) (hne : a ≠ b) : ¬ (swap a b * p).SameCycle a b := by
  let d := Nat.find hab.exists_nat_pow_eq
  have hd : (p ^ d) a = b := Nat.find_spec hab.exists_nat_pow_eq
  have hmin {k : ℕ} (hk : k < d) : (p ^ k) a ≠ b := Nat.find_min hab.exists_nat_pow_eq hk
  have dpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    exact hne (by simpa [this] using hd)
  let S (x : E) := ∃ k < d, (p ^ k) a = x
  have start : S a := ⟨0, dpos, rfl⟩
  have step (x : E) (hx : S x) : S ((swap a b * p) x) := by
    obtain ⟨k, hk, rfl⟩ := hx
    change S (swap a b (p ((p ^ k) a)))
    rw [← Perm.mul_apply p (p ^ k), ← pow_succ']
    by_cases h : k + 1 = d
    · rw [h, hd, swap_apply_right]
      exact start
    · have hlt : k + 1 < d := by omega
      have noReturn : (p ^ (k + 1)) a ≠ a := by
        intro hr
        apply hmin (k := d - (k + 1)) (by omega)
        calc
          (p ^ (d - (k + 1))) a = (p ^ (d - (k + 1))) ((p ^ (k + 1)) a) := by rw [hr]
          _ = (p ^ d) a := by rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
          _ = b := hd
      rw [swap_apply_of_ne_of_ne noReturn (hmin hlt)]
      exact ⟨k + 1, hlt, rfl⟩
  intro h
  obtain ⟨k, hk, he⟩ := split_invariant step h start
  exact hmin hk he

/-- Swapping two distinct outputs in a common orbit replaces exactly that orbit by two. -/
theorem split_orbit_card [DecidableEq E] {p : Perm E} {a b : E}
    (hab : p.SameCycle a b) (hne : a ≠ b) :
    (orbitFamily (swap a b * p)).card = (orbitFamily p).card + 1 := by
  let q := swap a b * p
  change (orbitFamily q).card = _
  -- All orbits outside the one being cut remain unchanged.
  have outside {x : E} (hx : ¬ p.SameCycle a x) : orbitSet p x = orbitSet q x := by
    apply split_orbit_agree
    intro z hz
    symm
    apply swap_apply_of_ne_of_ne
    · intro he
      have h := hz.apply_right
      rw [he] at h
      exact hx h.symm
    · intro he
      have h := hz.apply_right
      rw [he] at h
      exact hx (hab.trans h.symm)
  -- Along the old orbit we stay in one of the two new orbits: an old step that is
  -- not a new step must land at one of the two starting points.
  have cover {x : E} (hx : p.SameCycle a x) : q.SameCycle a x ∨ q.SameCycle b x := by
    refine split_invariant (S := fun y => q.SameCycle a y ∨ q.SameCycle b y) ?_ hx (.inl .rfl)
    intro z hz
    by_cases ha : p z = a
    · rw [ha]; exact .inl .rfl
    by_cases hb : p z = b
    · rw [hb]; exact .inr .rfl
    rw [← show q z = p z from swap_apply_of_ne_of_ne ha hb]
    exact hz.imp (fun h => h.apply_right) (fun h => h.apply_right)
  let T := (Finset.univ.filter fun x => ¬ p.SameCycle a x).image (orbitSet p)
  have memT (s : Finset E) : s ∈ T ↔ ∃ x, ¬ p.SameCycle a x ∧ orbitSet p x = s := by
    simp [T]
  have old : orbitFamily p = insert (orbitSet p a) T := by
    ext s
    rw [split_mem_family, Finset.mem_insert, memT]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : p.SameCycle a x
      · exact .inl (split_orbit_eq.mpr hx.symm)
      · exact .inr ⟨x, hx, rfl⟩
    · rintro (rfl | ⟨x, _, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨x, rfl⟩
  have new : orbitFamily q = insert (orbitSet q a) (insert (orbitSet q b) T) := by
    ext s
    rw [split_mem_family, Finset.mem_insert, Finset.mem_insert, memT]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : p.SameCycle a x
      · rcases cover hx with ha | hb
        · exact .inl (split_orbit_eq.mpr ha.symm)
        · exact .inr (.inl (split_orbit_eq.mpr hb.symm))
      · exact .inr (.inr ⟨x, hx, outside hx⟩)
    · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · exact ⟨x, (outside hx).symm⟩
  have misses {s : Finset E} (hs : s ∈ T) : a ∉ s ∧ b ∉ s := by
    obtain ⟨x, hx, rfl⟩ := (memT _).mp hs
    exact ⟨fun ha => hx (split_mem_orbit.mp ha).symm,
      fun hb => hx (hab.trans (split_mem_orbit.mp hb).symm)⟩
  have notA (r : Perm E) : orbitSet r a ∉ T := fun hs => (misses hs).1 (split_mem_orbit.mpr .rfl)
  have notB : orbitSet q b ∉ T := fun hs => (misses hs).2 (split_mem_orbit.mpr .rfl)
  have sep : orbitSet q a ≠ orbitSet q b := fun he => split_separates hab hne (split_orbit_eq.mp he)
  simp [new, old, notA, notB, sep]

end EG184
