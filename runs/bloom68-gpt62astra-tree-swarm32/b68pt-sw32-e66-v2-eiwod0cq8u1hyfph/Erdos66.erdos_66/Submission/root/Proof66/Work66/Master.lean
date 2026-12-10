import Submission.Proof66.Work66.SmallProfiles
import Submission.Proof66.Work66.GridBudget
import Submission.Proof66.Work66.PairBoundary
import Submission.Proof66.Work66.WordData

/-! The same infinite slot layout realizes the scheduled signs and satisfies the
physical and probabilistic numerical budgets. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Erdos66.Window Filter Real Finset
open scoped Topology
noncomputable section

def virtDim (h : ℕ) := 2^(h+h/2)
def virtDegree (h : ℕ) := Nat.sqrt (virtDim h) + 1
def irregBound {cost : ℕ → ℕ} (G : Grid cost) (s : ℕ) := 2*(2*virtDegree (G.r s)-1)

/-- The one common layout with all its local prime-slot specifications. -/
structure Master where
  cost : ℕ → ℕ
  G : Grid cost
  X : ℕ → SignRow
  L : Layout
  T₀ : ℕ → ℕ
  scheduled : Scheduled G L
  budget : SlotBudget G L
  prescribed : G.Prescribes X
  T₀pos : ∀ s, 0 < T₀ s
  word : ∀ s, Slot.ForWord (G.signWord X s) (T₀ s) (tagCap (G.r s))
        (virtDim (G.r s)) (virtDegree (G.r s)) (L.slot s)

/-- Common fusion of the finite prime factory and the infinite signed calendar. -/
theorem master_of_words (factory : ∀ h : ℕ,
    ∃ T : ℕ, 0 < T ∧ ∀ (b : Fin (2^(h+2)) → Bool) (S D r : ℕ),
     1 < S → 0 < D → D ≤ r^2 → ∀ᶠ t : ℝ in atTop,
      ∃ l : E66.Slot, l.ForWord b T S D r ∧ t ≤ Real.log l.size ∧ Real.log l.size ≤ 2*t) :
    Nonempty Master := by
  let Q (r : ℕ) (b : Grid.SignWord r) (l : Slot) :=
    ∃ T : ℕ, 0 < T ∧ Slot.ForWord b T (tagCap r) (virtDim r) (virtDegree r) l
  have avail (r : ℕ) (b : Grid.SignWord r) : ∀ᶠ t : ℝ in atTop,
      ∃ s : Slot, Q r b s ∧ Even s.S ∧ t ≤ log (s.size : ℝ) ∧ log (s.size : ℝ) ≤ 2*t := by
    obtain ⟨T,hT,hs⟩ := factory r
    have hs' := hs b (tagCap r) (virtDim r) (virtDegree r)
      (Nat.one_lt_pow (by omega : r+2 ≠ 0) (by decide))
      (by unfold virtDim; positivity) (Nat.lt_succ_sqrt' _).le
    filter_upwards [hs'] with t ht
    obtain ⟨s,hw,hl,hu⟩ := ht
    refine ⟨s,⟨T,hT,hw⟩,?_,hl,hu⟩
    rw [hw.spacer_eq]; exact Nat.even_pow.mpr ⟨even_two,by omega⟩
  obtain ⟨cost,G,X,L,hcost,hsch,hX,hQ⟩ := layout_of_factories tagCap Q avail
  choose T hTp hW using (show ∀ s, ∃ t:ℕ, 0<t ∧ _ from hQ)
  have hb : SlotBudget G L := by
    refine ⟨fun s ↦ (hW s).log_colors.trans ?_,fun s ↦ ?_,fun s ↦ ?_⟩
    · dsimp [virtDim]
      push_cast
      have hp := Real.log_natCast_nonneg (L.slot s).p
      have ht : (0:ℝ) < 2^(G.r s+G.r s/2) := by positivity
      apply le_add_of_le_of_nonneg _ (Nat.cast_nonneg _)
      rw [div_mul_eq_mul_div]; gcongr <;> norm_num
    · rw [(hW s).spacer_eq]
      apply (Real.log_le_self (Nat.cast_nonneg _)).trans
      exact_mod_cast (le_trans (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : G.r s+2 ≤ (G.r s+3)+2)) (hcost _))
    · rw [(hW s).spacer_eq,hsch.tags_eq]
      exact Nat.pow_le_pow_right (by decide) (by omega : G.r s ≤ G.r s+2)
  exact ⟨⟨cost,G,X,L,T,hsch,hb,hX,hTp,hW⟩⟩

namespace Master
variable (m : Master)

theorem tagcap_eq (s : ℕ) : tagCap (m.G.r s) = 4 * m.L.J s := by
  rw [m.scheduled.tags_eq,Grid.tags,tagCap,pow_add]; ring

theorem protected_slot (s : ℕ) : Slot.IsProtected (m.T₀ s) (4*m.L.J s) (virtDegree (m.G.r s)) (m.L.slot s) :=
  m.tagcap_eq s ▸ (m.word s).protect

theorem signs (s u : ℕ) (hu : u<4*m.L.J s) :
    @legendreSym (m.L.slot s).p ⟨(m.word s).prime⟩ ((m.T₀ s+u : ℕ) : ℤ) = (m.X s).1 u := by
  let a : Fin (tagCap (m.G.r s)) := ⟨u, by simpa only [m.tagcap_eq] using hu⟩
  have hs := (m.word s).signs a
  rcases (m.X s).property u with hx|hx <;> simp [a,Grid.signWord,hx] at hs ⊢ <;> exact_mod_cast hs

/-- Tags of either operand fit the signed slot for bounded-gap stages. -/
theorem near_tag_cap {i j s : ℕ} (hij : i ≤ j) (hji : j ≤ i+20) (hs : s ∈ m.L.active i) :
    m.L.J i ≤ m.L.J j ∧ m.L.J j ≤ 4*m.L.J s := by
  have hw := mem_Ico.mp hs
  have hr : m.G.r j ≤ m.G.r s + 1 := m.G.coverWindow i s j (by
    have hbi : i - m.G.k i ≤ s := by simpa [m.scheduled.bot_eq,Grid.bottom] using hw.1
    omega) (by omega)
  rw [m.scheduled.tags_eq]
  refine ⟨Nat.le_of_dvd (m.G.tags_pos _) (m.G.tags_dvd hij),?_⟩
  calc
    _ ≤ 2^(m.G.r s+1) := Nat.pow_le_pow_right (by decide) hr
    _ ≤ _ := by rw [pow_succ,Grid.tags]; omega

/-- Local sparse budget in the entire anticipatory window; covers shared and fresh slots. -/
theorem exceptional_budget (c E : ℝ) (hc : 0<c) :
    ∀ᶠ j in atTop,
      c * (2:ℝ)^(m.G.k j) * (∑ s ∈ m.G.nearWindow j, irregBound m.G s : ℕ) / (m.L.J j:ℝ) ≤ exp (-E*m.G.ell j) ∧
      c * (m.G.k j:ℝ) * (2:ℝ)^(m.G.k j) * ((m.G.nearWindow j).sup (irregBound m.G) : ℕ) / (m.L.J j:ℝ) ≤ exp (-E*m.G.ell j) := by
  have h := m.G.standard_bad_sum_max c E hc m.G.nearWindow (irregBound m.G) (K:=4) (by norm_num)
    (Eventually.of_forall (fun _ ↦ subset_rfl)) (Eventually.of_forall (fun j s _ ↦ by
      unfold irregBound virtDegree virtDim
      exact_mod_cast (show 2*(2*(Nat.sqrt (2^(m.G.r s + m.G.r s/2)) + 1)-1) ≤
        4*(Nat.sqrt (2^(m.G.r s + m.G.r s/2)) + 1) by omega)))
  simpa only [m.scheduled.tags_eq,Grid.tags,Nat.cast_pow,Nat.cast_ofNat] using h

end Master
end
end E66
