import Submission.Proof66.Work66.Master

/-! Signed root counts at actual prescribed slots. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Master
open Filter Finset Real
variable (m : Master)

/-- Root table on a pair of nearby phases. On each actual sum of tags it has a
single curvature parameter and signs from the prescribed array, not freshly chosen signs. -/
theorem root_table {s i j : ℕ} (hij : i ≤ j) (hji : j ≤ i+20) (hs : s ∈ m.L.active i)
    (sx sy : ℕ) (hx : sx < (m.L.slot s).p) (hy : sy < (m.L.slot s).p) :
    ∃ η : ℕ → ℝ, (∀ H, |η H| ≤ 1) ∧
      ∀ u < m.L.J i, ∀ v < m.L.J j,
        (((m.L.slot s).roots u v sx sy).card : ℝ) =
          1 + ((m.X s).1 u * (m.X s).1 v) * η (u+v) := by
  let l := m.L.slot s
  letI : Fact l.p.Prime := ⟨(m.word s).prime⟩
  let F := ZMod l.p
  let a := m.T₀ s
  let W (H : ℕ) : F := ((2:F)*a + H)*sy - (sx:F)^2
  refine ⟨fun H ↦ (quadraticChar F (W H):ℤ),?_,?_⟩
  · intro H
    by_cases hW : W H = 0
    · simp [hW]
    · rcases quadraticChar_dichotomy hW with hz | hz <;> simp [hz]
  · intro u hu v hv
    have hcap := m.near_tag_cap hij hji hs
    have hu' := hu.trans_le (hcap.1.trans hcap.2)
    have hv' := hv.trans_le hcap.2
    have hz := (m.protected_slot s).root_count u hu' v hv' sx hx sy hy
    have hχ (t : ℕ) (ht : t < 4*m.L.J s) :
        ((quadraticChar F ((↑(a+t):ZMod l.p)):ℤ):ℝ) = (m.X s).1 t := by
      have hmt := m.signs s t ht
      simp only [legendreSym,Int.cast_natCast] at hmt
      exact hmt
    have hvv : ((a+u:ℕ):F) + ((a+v:ℕ):F) = (2:F)*a+(u+v:ℕ) := by push_cast; ring
    change ((l.roots u v sx sy).card:ℤ) = 1 + (quadraticChar F _)*quadraticChar F _ at hz
    rw [map_mul,hvv] at hz
    rw [←hχ u hu',←hχ v hv']
    have hc := congrArg (fun z : ℤ ↦ (z:ℝ)) hz
    dsimp only [W,a] at hc ⊢
    push_cast at hc ⊢
    exact hc

/-- All cells in the near index band satisfy the root table identity. -/
theorem near_root_table {j i s : ℕ} (hi : i∈Layout.nearIdx j) (hs : s∈m.L.active i ∩ m.L.active j)
    (sx sy : ℕ) (hx : sx<(m.L.slot s).p) (hy : sy<(m.L.slot s).p) :
    ∃ η : ℕ → ℝ, (∀ H, |η H| ≤ 1) ∧ ∀ u < m.L.J i, ∀ v < m.L.J j,
       (((m.L.slot s).roots u v sx sy).card : ℝ) = 1+((m.X s).1 u * (m.X s).1 v)*η (u+v) := by
  have he := Finset.mem_Ico.mp hi
  exact m.root_table (by omega) (by omega) (mem_inter.mp hs).1 sx sy hx hy

end E66.Master
