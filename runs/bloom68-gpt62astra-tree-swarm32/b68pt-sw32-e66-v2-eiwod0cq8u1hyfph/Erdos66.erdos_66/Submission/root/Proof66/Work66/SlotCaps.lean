import Submission.Proof66.Work66.SignedRoots

/-! Deterministic local caps, independent of the stage gap. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Master
open Finset Real
variable (m : Master)

theorem active_tag_le {s i : ℕ} (hs : s ∈ m.L.active i) : m.L.J i ≤ 4*m.L.J s :=
  (m.near_tag_cap le_rfl (by omega) hs).2

theorem irregular_le {s J K sx sy : ℕ} (hJ : J ≤ 4*m.L.J s) :
    ((m.L.slot s).irregularLabels J K sx sy).card ≤ irregBound m.G s := by
  apply le_trans _ ((m.protected_slot s).irregular K sx sy)
  apply Finset.card_le_card
  intro u hu
  obtain ⟨ha,hb,hc,hd⟩ := Slot.mem_irregularLabels.mp hu
  exact Slot.mem_irregularLabels.mpr ⟨ha.trans_le hJ,hb,hc.trans_le hJ,hd⟩

theorem root_cap {s u v : ℕ} (hu : u<4*m.L.J s) (hv : v<4*m.L.J s) (sx sy : ℕ) :
    ((m.L.slot s).roots u v sx sy).card ≤ 2 := by
  let l := m.L.slot s
  let : Fact l.p.Prime := ⟨(m.word s).prime⟩
  by_cases h : sx < l.p ∧ sy < l.p
  · have hz := (m.protected_slot s).root_count u hu v hv sx h.1 sy h.2
    have hk (a b : ZMod l.p) : (1:ℤ)+quadraticChar _ a * quadraticChar _ b ≤ 2 := by
      rcases (quadraticChar_isQuadratic _ a) with ha|ha|ha <;> rcases (quadraticChar_isQuadratic _ b) with hb|hb|hb <;> rw [ha,hb] <;> decide
    exact_mod_cast hz.le.trans (hk _ _)

  · by_cases he : (l.roots u v sx sy).Nonempty
    · obtain ⟨⟨x,y⟩,hxy⟩ := he
      have hi := l.mem_roots.mp hxy
      have hp : 0 < l.p := Nat.zero_lt_one.trans l.hp
      exact False.elim (h ⟨hi.2.2.1 ▸ Nat.mod_lt _ hp, hi.2.2.2 ▸ Nat.mod_lt _ hp⟩)
    · simp only [Finset.not_nonempty_iff_eq_empty] at he
      change (l.roots u v sx sy).card ≤ 2; simp [he]

/-- A vertical coordinate in a genuine chart has at most two preimages. -/
theorem val_cap {s u : ℕ} (hu : u<4*m.L.J s) (y : ℕ) :
    ((range (m.L.slot s).p).filter fun x ↦ (m.L.slot s).val u x=y).card ≤ 2 := by
  classical
  let l := m.L.slot s
  let : Fact l.p.Prime := ⟨(m.word s).prime⟩
  let A := (range l.p).filter fun x ↦ l.val u x=y
  change A.card ≤ 2
  rcases A.eq_empty_or_nonempty with he | ⟨r,hr⟩
  · simp [he]
  · have hx0 (x : ℕ) (hx : x∈A) : x < l.p ∧ l.val u x=y := by simpa [A] using hx
    let c : ZMod l.p := (m.T₀ s + u : ℕ)
    have hcu : m.T₀ s + u < l.p := by
      have hh := (m.protected_slot s).large
      dsimp [l]; omega
    have hc : c ≠ 0 := by
      intro hg
      have hng := congrArg ZMod.val hg
      dsimp [c] at hng
      rw [ZMod.val_natCast_of_lt hcu,ZMod.val_zero] at hng
      have := m.T₀pos s; omega
    have hy (x : ℕ) (hx : x ∈ A) : (x:ZMod l.p)^2 = (y:ZMod l.p)*c := by
      have hval := (m.word s).parabola u x
      rw [(hx0 x hx).2] at hval
      have hu0 := congrArg (fun n : ℕ ↦ (n:ZMod l.p)) hval
      rw [ZMod.natCast_zmod_val] at hu0
      exact (div_eq_iff hc).mp hu0.symm
    apply le_trans _ (Finset.card_le_two (a:=(r:ZMod l.p)) (b:=-r))
    apply Finset.card_le_card_of_injOn fun n : ℕ ↦ (n:ZMod l.p)
    · intro z hz
      exact Finset.mem_insert.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp ((hy z hz).trans (hy r hr).symm)).imp_right fun h ↦ Finset.mem_singleton.mpr h)
    · intro z hz w hw heq
      have := congrArg ZMod.val heq
      simpa only [ZMod.val_natCast_of_lt (hx0 z hz).1,ZMod.val_natCast_of_lt (hx0 w hw).1] using this

end E66.Master
