import Submission.SmoothMass184
import Submission.SmoothBounds184

/-! A single charge. Both left and center charges enlarge `Z`; only an ordinary
right charge enlarges `H`. In the latter case `Z` may already contain the port. -/
namespace EG184.Smoothing

set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ}

inductive Site | left | middle | last

def Site.pick : Site → Tri V → V
  | .left, a => a.1
  | .middle, a => a.2.1
  | .last, a => a.2.2

def Site.allowed : Site → Key V → Prop
  | .last, k => ordinary k.2
  | _, _ => True

noncomputable def Site.hubs : Site → Finset V → V → Finset V
  | .last, H, v => insert v H
  | _, H, _ => H

variable (J : Scene V t)

def Calm (Z H : Finset V) : Prop := ∀ k ∈ J.keys H, ∀ p : Site, p.allowed k → ∀ v,
  rate t * J.mass ((J.atoms Z H k).filter (fun a => p.pick a = v)) ≤ J.W Z H k

/-- Everything needed to book a charge to `k`; in particular the charge for a new
hub is always to an initial key (`J.keys ∅`). -/
structure Move (Z H : Finset V) (k : Key V) (Z' H' : Finset V) : Prop where
  present : k ∈ J.keys H
  zsub : Z' ⊆ J.U
  hsub : H' ⊆ Z' ∩ J.core
  moreH : H ⊆ H'
  grows : Z.card + H.card < Z'.card + H'.card
  chargeZ : Z'.card ≤ Z.card + 1
  chargeH : H'.card ≤ H.card + if k ∈ J.keys ∅ then 1 else 0
  old : ∀ i ∈ J.keys H, J.W Z' H' i ≤ J.W Z H i
  pos : 0 < J.W Z H k
  cut : J.W Z' H' k * Real.exp (1 / rate t) ≤ J.W Z H k

private theorem ordinary_port {H : Finset V} {k : Key V} {v : V} (hk : k ∈ J.keys H)
    (ho : ordinary k.2) (hv : v ∈ Scene.right H k.2) : v ∈ J.core ∧ v ∉ H := by
  rcases k with ⟨c, d | y⟩
  · obtain ⟨hd, hh⟩ := Finset.mem_sdiff.mp hv
    exact ⟨Finset.mem_biUnion.mpr ⟨d, ((key_inl J).mp hk).2, hd⟩, hh⟩
  · exact ho.elim

theorem move_of_not_calm (ht : 0 < t) {Z H : Finset V} (hz : Z ⊆ J.U)
    (hh : H ⊆ Z ∩ J.core) (h : ¬Calm J Z H) : ∃ k Z' H', Move J Z H k Z' H' := by
  unfold Calm at h
  push Not at h
  obtain ⟨k, hk, p, hp, v, bad⟩ := h
  let P (a : Tri V) := p.pick a = v
  let F := (J.atoms Z H k).filter P
  have hw : 0 ≤ J.W Z H k := mass_nonneg J _
  have hf : 0 < J.mass F := pos_of_mul_pos_right (hw.trans_lt bad) (pow_nonneg (Nat.cast_nonneg _) _)
  have hpos := hf.trans_le (mass_mono J (Finset.filter_subset P (J.atoms Z H k)))
  obtain ⟨a, haf, _⟩ := (Finset.sum_pos_iff_of_nonneg (s := F) (fun a _ => wt_nonneg J a)).mp hf
  obtain ⟨ha, he : p.pick a = v⟩ := Finset.mem_filter.mp haf
  obtain ⟨hal, ham, har⟩ := atom_on J ha
  have hvU : v ∈ J.U := by rw [← he]; cases p <;> assumption
  have hz' := Finset.subset_insert v Z
  have hh' : H ⊆ p.hubs H v := by cases p <;> simp [Site.hubs]
  have hH0 : H ⊆ insert v Z ∩ J.core := by
    intro x hx; obtain ⟨hxz, hxc⟩ := Finset.mem_inter.mp (hh hx)
    exact Finset.mem_inter.mpr ⟨hz' hxz, hxc⟩
  have geom : p.hubs H v ⊆ insert v Z ∩ J.core ∧
      Z.card + H.card < (insert v Z).card + (p.hubs H v).card ∧
      (p.hubs H v).card ≤ H.card + if k ∈ J.keys ∅ then 1 else 0 := by
    by_cases hr : p = .last
    · subst p
      have hy : a.2.2 ∈ Scene.right H k.2 := ((atom_spec J).mp ha).1.2.2
      change a.2.2 = v at he
      rw [he] at hy
      obtain ⟨hvc, hvh⟩ := ordinary_port J hk hp hy
      have hki := ordinary_initial J hk hp
      simp only [Site.hubs, if_pos hki, Finset.card_insert_of_notMem hvh]
      exact ⟨Finset.insert_subset (Finset.mem_inter.mpr ⟨Finset.mem_insert_self .., hvc⟩) hH0,
        by have := Finset.card_le_card hz'; omega, le_rfl⟩
    · have heH : p.hubs H v = H := by cases p <;> simp_all only [Site.hubs, not_true_eq_false]
      have hvz : v ∉ Z := by
        rw [← he]
        cases p with
        | left => exact (Finset.mem_sdiff.mp ((atom_spec J).mp ha).1.1).2
        | middle => exact (Finset.mem_sdiff.mp ((atom_spec J).mp ha).1.2.1).2
        | last => exact (hr rfl).elim
      rw [heH, Finset.card_insert_of_notMem hvz]
      exact ⟨hH0, by omega, Nat.le_add_right ..⟩
  have hold (i) (hi : i ∈ J.keys H) := atoms_antitone J hz' hh' hi
  have avoid (a' : Tri V) (ha' : a' ∈ J.atoms (insert v Z) (p.hubs H v) k) : ¬P a' := by
    obtain ⟨⟨hx, hl, hy⟩, _⟩ := (atom_spec J).mp ha'
    cases p with
    | left => exact fun he => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert.mpr (Or.inl he))
    | middle => exact fun he => (Finset.mem_sdiff.mp hl).2 (Finset.mem_insert.mpr (Or.inl he))
    | last =>
      rcases k with ⟨c, d | y⟩
      · exact fun he => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert.mpr (Or.inl he))
      · exact hp.elim
  exact ⟨k, insert v Z, p.hubs H v, hk, Finset.insert_subset hvU hz, geom.1, hh',
    geom.2.1, Finset.card_insert_le .., geom.2.2, fun i hi => mass_mono J (hold i hi), hpos,
    exp_cut ht hw bad (mass_loss J P (hold k hk) avoid)⟩

end EG184.Smoothing
