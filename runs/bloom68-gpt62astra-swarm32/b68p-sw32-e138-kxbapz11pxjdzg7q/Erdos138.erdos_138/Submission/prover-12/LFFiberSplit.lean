import Submission.LFQuadratic

/-! # Canonical exceptional set for a word

A label is exceptional when some residue key on its fiber occurs more than twice.
This definition only uses the words, not any witnesses of quadratic parametrization. -/
namespace Erdos138.LF

open Finset

variable {k h : ℕ} {Z : Type*} [DecidableEq Z]

/-- Visible (nondependent) modular address of an occurrence. -/
def modAddr (L : Fin k → Z) (Q : Fin k → ℕ) (r : Z → ℕ) (t : Fin k) : Z × ℕ :=
  (L t, Q t % r (L t))

/-- The labels for which the multiplicity bound on a modular address fails. -/
noncomputable def modExcep (L : Fin k → Z) (Q : Fin k → ℕ) (r : Z → ℕ) : Finset Z := by
  classical
  exact (univ.image L).filter (fun z => ∃ y : ℕ,
    2 < (univ.filter fun t => L t = z ∧ Q t % r z = y).card)

theorem mem_modExcep_iff {L : Fin k → Z} {Q : Fin k → ℕ} {r : Z → ℕ} {z : Z} :
    z ∈ modExcep L Q r ↔ ∃ y : ℕ, 2 < (univ.filter fun t => L t = z ∧ Q t % r z = y).card := by
  classical
  constructor
  · exact fun hz => (mem_filter.mp hz).2
  · intro hh
    obtain ⟨y,hy⟩ := hh
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (univ.filter fun t => L t = z ∧ Q t % r z = y).card by omega)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨t,mem_univ _,(mem_filter.mp ht).2.1⟩, y, hy⟩

/-- On exceptional labels, a prime divisor is used up and the modular address is static. -/
theorem modExcep_dvd_static {L : Fin k → Z} {x g v} (H : ParallelDigits (h:=h) L x g v)
    {r : Z → ℕ} (hpr : ∀ z, (r z).Prime) (hkr : ∀ z, k < r z) (hg : 0 < g) (hgk : g ≤ k)
    {z : Z} (hz : z ∈ modExcep L (fun t => normRead (x t)) r) :
    r z ∣ slopeNorm v ∧ ∃ y : ℕ, ∀ t, L t=z → normRead (x t) % r z = y := by
  classical
  let p := r z
  have : Fact p.Prime := ⟨hpr z⟩
  obtain ⟨b,c,_,hc | hn⟩ := mod_fiber_dichotomy (p:=p) H hg (hgk.trans_lt (hkr z)) (hkr z).le z
  · refine ⟨hc.1, c.val, fun t ht => ?_⟩
    exact (ZMod.val_natCast _ _).symm.trans (congrArg ZMod.val (hc.2 t ht))
  · obtain ⟨y,hy⟩ := mem_modExcep_iff.mp hz
    have : (univ.filter fun t => L t=z ∧ normRead (x t) % r z = y).card ≤ 2 := by
      apply le_trans (card_le_card ?_) (hn (y : ZMod p))
      intro t ht
      rcases mem_filter.mp ht with ⟨_,hL,hQ⟩
      refine mem_filter.mpr ⟨mem_univ _,hL, (ZMod.natCast_eq_natCast_iff' ..).mpr ?_⟩
      change normRead (x t) % r z = y % r z
      conv_rhs => rw [← hQ]
      rw [Nat.mod_mod]
    omega

theorem mod_regular_cap {L : Fin k → Z} {Q : Fin k → ℕ} {r : Z → ℕ} {z : Z}
    (hz : z ∉ modExcep L Q r) (y : ℕ) : (univ.filter fun t => L t = z ∧ Q t % r z = y).card ≤ 2 := by
  exact le_of_not_gt fun hy => hz (mem_modExcep_iff.mpr ⟨y,hy⟩)

/-- After removing exceptional samples the modular addresses collectively have multiplicity ≤2. -/
theorem filtered_modAddr_cap (L : Fin k → Z) (Q : Fin k → ℕ) (r : Z → ℕ) (a : Z × ℕ) :
    ((univ.filter fun t => L t ∉ modExcep L Q r).filter fun t => modAddr L Q r t = a).card ≤ 2 := by
  classical
  rcases a with ⟨z,y⟩
  by_cases hz : z ∈ modExcep L Q r
  · suffices (univ.filter fun t => L t ∉ modExcep L Q r).filter (fun t => modAddr L Q r t = (z,y)) = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    rcases mem_filter.mp ht with ⟨ht,he⟩
    have hL : L t = z := congrArg Prod.fst he
    exact (mem_filter.mp ht).2 (hL.symm ▸ hz)
  · refine (card_le_card ?_).trans (mod_regular_cap hz y)
    intro t ht
    have he := (mem_filter.mp ht).2
    have hL : L t=z := congrArg Prod.fst he
    have hQ : Q t % r (L t) = y := congrArg Prod.snd he
    exact mem_filter.mpr ⟨mem_univ _,hL,by rwa [←hL]⟩

/-- Integer addresses collectively have bounded multiplicity, with no exceptional samples removed. -/
theorem intAddr_cap {L : Fin k → Z} {x g v} (H : ParallelDigits (h:=h) L x g v)
    (hg : 0 < g) (hv : 0 < slopeNorm v) (a : Z × ℕ) :
    (univ.filter fun t => (L t, normRead (x t)) = a).card ≤ 2 := by
  rcases a with ⟨z,y⟩
  simpa only [Prod.mk.injEq] using int_pair_multiplicity H hg hv z y

end Erdos138.LF
