import Submission.ChainLimb

/-! # One-pin recursion on actual interval and path tests

This is the combinatorial closure certificate, independent of any host or
notion of lightness. If a set of known positions is closed under the two
specified smaller-test rules, the roots and *any* one more role suffice.
In particular pins in an ordinary arm or in an exiting link are not silently
assumed to be core pins.
-/
namespace E571.Chain
open Piece in
/-- A two-ended path test pin splits it into two strictly shorter actual test
paths; a side of length one has no additional role to determine. -/
theorem PathIn.one_pin {S : Piece} {k m j : ℕ} (p : PathIn S k m) {K : Role → Prop}
    (end₀ : K (p.atPos 0)) (end₁ : K (p.atPos m)) (hj : 0 < j ∧ j < m) (pin : K (p.atPos j))
    (close : ∀ a n, (h : a+n ≤ m) → 2 ≤ n → n < m → K (p.atPos a) → K (p.atPos (a+n)) →
      ∀ d ≤ n, K ((p.restrict a n h).atPos d)) : ∀ d ≤ m, K (p.atPos d) := by
  intro d hd; by_cases h : d ≤ j
  · by_cases hs : 2 ≤ j
    · simpa [PathIn.restrict] using close 0 j (by omega) hs hj.2 end₀ (by simpa using pin) d h
    · rcases (show d=0 ∨ d=j by omega) with rfl|rfl; exacts [end₀,pin]
  · by_cases hs : 2 ≤ m-j
    · have hh := close j (m-j) (by omega) hs (by omega) pin (by simpa [Nat.add_sub_of_le hj.2.le] using end₁)
        (d-j) (by omega)
      simpa [PathIn.restrict,Nat.add_sub_of_le (by omega : j ≤ d)] using hh
    · exact (show d=m by omega) ▸ end₁

namespace Word
open Finset SimpleGraph Piece

variable {W : Word} {l h : ℕ} {K : Role → Prop}

/-- The smaller-test rules allowed inside `Q_[l,h)`. No test is moved to
a different absolute position or a different orientation. -/
structure Closed (W : Word) (l h : ℕ) (K : Role → Prop) : Prop where
  path : ∀ {j} (p : PathIn (W.tile l h) W.k j), p.IsTest → K (p.atPos 0) → K (p.atPos j) →
    ∀ d ≤ j, K (p.atPos d)
  interval : ∀ a b, l ≤ a → a < b → b ≤ h → (l < a ∨ b < h) →
    (∀ x ∈ (W.tile a b).verts W.k, W.TestRoot a b x → K x) → ∀ x ∈ (W.tile a b).verts W.k, K x

abbrev RootsKnown (W : Word) (l h : ℕ) (K : Role → Prop) :=
  ∀ x ∈ (W.tile l h).verts W.k, W.TestRoot l h x → K x

private theorem tile_ports_or_body (ok : W.Valid l h) {i : ℕ} (hm : Role.core i ∈ (W.tile l h).verts W.k) :
    (l ≤ i ∧ i < h) ∨ Role.core i ∈ W.active l h := by
  have hh := (W.tile_core ok).mp hm
  rw [W.mem_active]; simp only [left,right] at hh
  simp only [Role.core.injEq]; split_ifs at hh <;> omega

/-- An interior core supplies the extra barrier root for both shorter tests. -/
theorem core_pin (ok : W.Valid l h) (c : Closed W l h K) (root : RootsKnown W l h K) {i : ℕ}
    (hi : l ≤ i ∧ i < h) (known : K (.core i)) : ∀ x ∈ (W.tile l h).verts W.k, K x := by
  have coreKnown (j : ℕ) (hm : Role.core j ∈ (W.tile l h).verts W.k) : K (.core j) := by
    rcases tile_ports_or_body ok hm with hj|hj
    · rcases lt_trichotomy j i with hji|rfl|hij
      · have sm : W.tile l i ⊆ W.tile l h := W.tile_subset le_rfl hi.2.le
        have sub : W.Valid l i := ⟨ok.1,by omega,hi.2.le.trans ok.2.2⟩
        apply c.interval l i le_rfl (by omega) hi.2.le (Or.inr hi.2) _
        · exact (W.tile_core sub).mpr (by unfold left right; split_ifs <;> omega)
        · intro x hx hr; rcases hr with hp|ha
          · exact root x (verts_mono sm _ hx) (Or.inl hp)
          · rcases W.mem_active.mp ha with hh|⟨_,rfl⟩
            · exact root x (verts_mono sm _ hx) (Or.inr (W.mem_active.mpr (Or.inl hh)))
            · exact known
      · exact known
      · have sm : W.tile (i+1) h ⊆ W.tile l h := W.tile_subset (by omega) le_rfl
        have sub : W.Valid (i+1) h := ⟨by have := ok.1; omega,by omega,ok.2.2⟩
        apply c.interval (i+1) h (by omega) (by omega) le_rfl (Or.inl (by omega)) _
        · exact (W.tile_core sub).mpr (by unfold left right; split_ifs <;> omega)
        · intro x hx hr; rcases hr with hp|ha
          · exact root x (verts_mono sm _ hx) (Or.inl hp)
          · rcases W.mem_active.mp ha with ⟨_,rfl⟩|hh
            · simpa using known
            · exact root x (verts_mono sm _ hx) (Or.inr (W.mem_active.mpr (Or.inr hh)))
    · exact root _ hm (Or.inr hj)
  have hk : 0 < W.k := by have := W.hk; omega
  intro x hx; obtain ⟨s,hs,d,hd,rfl⟩ := mem_verts.mp hx
  have atZero : K (s.point W.k 0) := by
    rw [Strand.point_zero]; exact coreKnown _ ((Strand.point_zero W.k s) ▸ point_mem hs (Nat.zero_le _))
  cases s with
  | guard j =>
    change d ≤ 1 at hd; interval_cases d
    · exact atZero
    · exact root _ (point_mem hs le_rfl) (Or.inl trivial)
  | arm j a =>
    apply c.path (PathIn.strand _ hs) ⟨W.hk,le_rfl⟩ atZero _ d hd
    change K ((Strand.arm j a).point W.k W.k); rw [Strand.point_arm_end hk]
    exact root _ (arm_mem.mpr ⟨hs,hk,le_rfl⟩) (Or.inl rfl)
  | link j =>
    apply c.path (PathIn.strand _ hs) ⟨W.hk,le_rfl⟩ atZero _ d hd
    change K ((Strand.link j).point W.k W.k); rw [Strand.point_link_end hk]
    exact coreKnown _ ((Strand.point_link_end hk j) ▸ point_mem hs le_rfl)

private theorem guard_to_pin (c : Closed W l h K) (root : RootsKnown W l h K) {i d : ℕ}
    (hi : l ≤ i ∧ i < h) (hd : 0 < d ∧ d < W.k) (p : PathIn (W.tile l h) W.k d)
    (fromCore : p.atPos 0 = .core i) (known : K (p.atPos d))
    (notGuard : ∀ j ≤ d, Role.guard i ≠ p.atPos j) : K (.core i) := by
  have hs : Strand.guard i ∈ W.tile l h := mem_panel_guard.mpr hi
  let q := p.cons (.guard i) (guard_mem.mpr hs) (by rw [fromCore]; exact Or.inr ⟨_,hs,0,Nat.zero_lt_one,rfl,rfl⟩) notGuard
  have h₁ : K (q.atPos 0) := root _ (guard_mem.mpr hs) (Or.inl trivial)
  have h₂ := c.path q ⟨by omega,hd.2⟩ h₁ known 1 (by omega)
  exact fromCore ▸ h₂

/-- Main pin certificate. If the given position is a core it is used directly;
otherwise the first test has length `1+distance(pin, included core) ≤ k`. -/
theorem one_pin (ok : W.Valid l h) (c : Closed W l h K) (root : RootsKnown W l h K)
    {x : Role} (hx : x ∈ (W.tile l h).verts W.k) (hn : ¬ W.TestRoot l h x) (known : K x) :
    ∀ v ∈ (W.tile l h).verts W.k, K v := by
  have hk := W.hk
  cases x with
  | core i =>
    rcases tile_ports_or_body ok hx with hi|he
    · exact core_pin ok c root hi known
    · exact (hn (Or.inr he)).elim
  | guard i => exact (hn (Or.inl trivial)).elim
  | arm i a d =>
    obtain ⟨hs,hpos,hle⟩ := arm_mem.mp hx
    obtain ⟨hl,hh,ha⟩ := mem_panel_arm.mp hs
    have hlt : d < W.k := by by_contra! h; exact hn (Or.inl (show d = W.k by omega))
    let p := (PathIn.strand (k := W.k) (.arm i a) hs).restrict 0 d (by simp [hle])
    apply core_pin ok c root ⟨hl,hh⟩ (guard_to_pin c root ⟨hl,hh⟩ ⟨hpos,hlt⟩ p rfl ?_ ?_)
    · simpa [p,PathIn.restrict,PathIn.strand,Strand.point,hpos.ne'] using known
    · intro j _; by_cases hz : j = 0 <;> simp [p,PathIn.restrict,PathIn.strand,Strand.point,hz]
  | link i d =>
    obtain ⟨hs,hpos,hlt⟩ := link_mem.mp hx
    have ha := (mem_panel_link.mp hs).1; have hb := (mem_panel_link.mp hs).2
    change W.left l ≤ i at ha; change i+1 < W.right h at hb
    unfold left at ha; unfold right at hb
    let q := PathIn.strand (k := W.k) (.link i) hs
    have never (j : ℕ) (a : ℕ) : Role.guard a ≠ q.atPos j := by
      dsimp [q,PathIn.strand]; unfold Strand.point; split_ifs <;> simp
    by_cases leftCore : l ≤ i
    · have hi : l ≤ i ∧ i < h := ⟨leftCore,by split_ifs at hb <;> omega⟩
      let p := q.restrict 0 d (by simp [hlt.le])
      apply core_pin ok c root hi (guard_to_pin c root hi ⟨hpos,hlt⟩ p rfl ?_ ?_)
      · simpa [p,q,PathIn.restrict,PathIn.strand,Strand.point,hpos.ne',hlt.ne] using known
      · intro j _; exact never (0+j) i
    · have hi : l ≤ i+1 ∧ i+1 < h := by have := ok.2.1; split_ifs at ha <;> omega
      let p := q.reverse.restrict 0 (W.k-d) (by simp)
      apply core_pin ok c root hi (guard_to_pin c root hi (d := W.k-d) ⟨by omega,by omega⟩ p ?_ ?_ ?_)
      · simpa [p,q,PathIn.reverse,PathIn.restrict,PathIn.strand] using Strand.point_link_end (by omega : 0 < W.k) i
      · simpa [p,q,PathIn.reverse,PathIn.restrict,PathIn.strand,Strand.point,hpos.ne',hlt.ne,Nat.sub_sub_self hlt.le] using known
      · intro j _; exact never (W.k-(0+j)) (i+1)

end Word
end E571.Chain
