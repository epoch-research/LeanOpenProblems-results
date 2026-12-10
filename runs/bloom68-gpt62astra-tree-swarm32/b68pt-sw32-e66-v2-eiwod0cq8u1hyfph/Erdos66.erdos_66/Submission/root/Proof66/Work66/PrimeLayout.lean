import Submission.Proof66.Work66.Physical

/-! A full physical schedule built from finite sign-word prime-slot factories. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66
open Erdos66 Erdos66.Window Filter Real
open scoped Topology
noncomputable section

namespace Grid
variable {cost : ℕ→ℕ} (G : Grid cost)

/-- Correlations on every initial segment of a true label anti-diagonal. -/
def Prescribes (X : ℕ → SignRow) : Prop := ∀ i T, T.Nonempty →
    T ⊆ Finset.Icc (G.bottom i) i → ∀ h A B : ℕ,
      h ≤ 2*(2*G.tags i) → A ≤ 2*G.tags i → B ≤ 2*G.tags i →
      pairCorr X T h A B ≤ 2*signAllowance (G.r i)+1

theorem exists_prescribes : ∃ X, G.Prescribes X := by
  have hc (V I : Type) [Fintype V] [Fintype I] : SignChooser V I :=
    fun s v a hsep _ _ hvar hQ hL hcount ↦
      Signing.exists_signing s v a (fun i _w hw h ↦ hsep i _ h _ hw rfl) hQ hL hvar hcount
  simpa only [Prescribes, tags, pow_succ, Nat.mul_comm (2^_)] using
    exists_sign_window (N:=fun i ↦ tagCap (G.r i)) (J:=fun i ↦ 2^(G.r i+1)) G.bottom_mono
      (fun _ ↦ tagCap_pos _) (by
        intro s m hm hms
        unfold tagCap
        apply Nat.pow_le_pow_right (by decide)
        have h := G.coverInterval s m (Finset.mem_Icc.mpr ⟨hm,hms⟩)
        omega) (fun i ↦ signAllowance_nonneg (G.r i)) (signAllowance_mono.comp G.r_mono)
      (fun _ ↦ hc _ _) (fun s ↦ by simpa only [G.index_sub_bottom] using sign_window_count (G.k_le s))

private lemma filter_range (H A B : ℕ) :
    (Finset.range A).filter (fun u ↦ u≤H ∧ H-u<B) = Finset.Ico (H+1-B) (min (H+1) A) := by
  ext u
  simp
  omega

/-- Uniform additive error on an interval of tags on a fixed actual sum line `u+v=H`.
The partner cutoff is `J'`, and `u∈Ico lo hi`, with `H-u<J'` and `u≤H` throughout. -/
theorem Prescribes.interval {X : ℕ → SignRow} (h : G.Prescribes X) {i H lo hi J' : ℕ}
    (hH : H ≤ 2*(2*G.tags i)) (hhi : hi ≤ 2*G.tags i) (hJ : J' ≤ 2*G.tags i)
    (hh : hi ≤ H+1) (hle : lo ≤ hi) (hlo : H+1-J' ≤ lo)
    (w : Finset ℕ) (hw : w ⊆ Finset.Icc (G.bottom i) i) (η : ℕ → ℝ) (hη : ∀ s∈w, |η s|≤1) :
    |∑ u∈Finset.Ico lo hi, ∏ s∈w,(1 + ((X s).1 u * (X s).1 (H-u)) * η s) - (hi-lo:ℕ)| ≤
      2 * (2:ℝ)^w.card * (2*signAllowance (G.r i)+1) := by
  have pos := signAllowance_nonneg (G.r i)
  have hline (K : Finset ℕ) (hKw : K ⊆ w) (hn : K.Nonempty) :
      |∑ u ∈ Finset.Ico lo hi, ∏ s ∈ K,((X s).1 u * (X s).1 (H-u))| ≤ 2*(2*signAllowance (G.r i)+1) := by
    have hp (a : ℕ) (ha : lo ≤ a ∧ a ≤ hi) := h i K hn (hKw.trans hw) H a J' hH (ha.2.trans hhi) hJ
    have hi' := hp hi ⟨hle,le_rfl⟩
    have lo' := hp lo ⟨le_rfl,hle⟩
    simp only [pairCorr, filter_range, min_eq_right hh, min_eq_right (hle.trans hh)] at hi' lo'
    have heq := Finset.sum_Ico_consecutive (fun u ↦ ∏ s∈K,((X s).1 u * (X s).1 (H-u))) hlo hle
    have hab := abs_sub (∑ u∈Finset.Ico (H+1-J') hi, ∏ s∈K,((X s).1 u * (X s).1 (H-u)))
        (∑ u∈Finset.Ico (H+1-J') lo, ∏ s∈K,((X s).1 u * (X s).1 (H-u)))
    rw [← heq, add_sub_cancel_left, heq] at hab
    linarith
  have hoa := signProductSum_bound w (Finset.Ico lo hi) ({()}:Finset Unit)
    (fun _ ↦ ()) (by simp) (fun s u ↦ (X s).1 u * (X s).1 (H-u)) (fun s _ ↦ η s) _
    (by positivity : 0 ≤ 2*(2*signAllowance (G.r i)+1))
    (fun s hs _ _ ↦ hη s hs) (fun _ _ K hKw hn ↦ by simpa using hline K hKw hn)
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul, Nat.card_Ico,
    mul_left_comm (2^w.card) (2:ℝ), mul_assoc] using hoa

/-- With a physical sign prescription, summing along a cyclic tag fibre produces a uniform
relative approximation. The error is independent of the target and of the chosen tag sum. -/
theorem Prescribes.cyclic {X : ℕ → SignRow} (hX : G.Prescribes X) (i j : ℕ) (hij : i ≤ j)
    (hji : j ≤ i+20) (w : Finset ℕ) (hw : w ⊆ Finset.Ico (G.bottom i) i)
    (t : ℕ) (ht : t < G.tags i) (η : ℕ→ℕ→ℝ)
    (hη : ∀ s ∈ w, ∀ H < G.tags i+G.tags j, |η s H| ≤ 1) :
    |(∑ p ∈ curvaturePairs (G.tags i) (G.tags j) t, ∏ s ∈ w,
       (1 + ((X s).1 p.1 * (X s).1 p.2) * η s (p.1+p.2))) - G.tags j| ≤
       G.signError i * G.tags j := by
  have hJ := G.tags_near hij hji
  have hI : G.tags i ≤ G.tags j := Nat.le_of_dvd (G.tags_pos _) (G.tags_dvd hij)
  have hpos := signAllowance_nonneg (G.r i)
  have h := signProductCyclic_bound w (G.tags i) (G.tags j) t (G.tags_pos i) ht (G.tags_dvd hij)
    (fun s u ↦ (X s).1 u) η _ (by positivity : 0 ≤ 2*signAllowance (G.r i)+1) hη (by
      intro H hH K hKw hK
      have ha := hX i K hK (hKw.trans (hw.trans Finset.Ico_subset_Icc_self)) H (G.tags i) (G.tags j)
        (by omega) (by omega) (by omega)
      simpa only [pairCorr, filter_range] using ha)
  apply h.trans
  have hc : w.card ≤ G.k i := (Finset.card_le_card hw).trans (by simp [G.index_sub_bottom])
  have hratio : G.tags j / G.tags i + 1 ≤ 3 := by
    have hd : G.tags j / G.tags i ≤ 2 := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hJ)
    omega
  have hden : (0:ℝ) < G.tags i := by exact_mod_cast G.tags_pos i
  have hcast : (G.tags i:ℝ) ≤ G.tags j := by exact_mod_cast hI
  calc
    _ ≤ (3:ℝ)*((2:ℝ)^G.k i*(2*signAllowance (G.r i)+1)) := by gcongr <;> first | exact_mod_cast hratio | norm_num
    _ = G.signError i * G.tags i := by unfold signError; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (G.signError_nonneg i)

/-- A finite word of prescribed Legendre signs; the CRT factory uses the extra
last tag separately for a common nonsquare. -/
abbrev SignWord (r : ℕ) := Fin (tagCap r) → Bool

def signWord (X : ℕ → SignRow) (i : ℕ) : SignWord (G.r i) := fun u ↦ (X i).1 u.val = 1
end Grid

/-- A choice of *physical* layout, prime-character array, and logarithmic-size clock.
The only input is a local finite template constructor: at each fixed level and for each
finite sign word, every sufficiently large logarithmic scale admits a slot. Its threshold
can depend on the sign word; our outer calendar absorbs the maximum automatically. -/
theorem layout_of_factories (extraCost : ℕ→ℕ) (Q : (r : ℕ) → Grid.SignWord r → Slot → Prop)
    (factory : ∀ r b, ∀ᶠ t : ℝ in atTop, ∃ s : Slot, Q r b s ∧ Even s.S ∧
       t ≤ log (s.size : ℝ) ∧ log (s.size : ℝ) ≤ 2*t) :
    ∃ (cost : ℕ→ℕ) (G : Grid cost) (X : ℕ → SignRow) (L : Layout),
      (∀ r, extraCost r ≤ cost r) ∧ Scheduled G L ∧ G.Prescribes X ∧ ∀ s, Q (G.r s) (G.signWord X s) (L.slot s) := by
  classical
  have hc (r : ℕ) : ∃ c : ℕ, ∀ t : ℝ, (c:ℝ) ≤ t → ∀ b, ∃ s : Slot, Q r b s ∧ Even s.S ∧
      t ≤ log (s.size : ℝ) ∧ log (s.size : ℝ) ≤ 2*t := by
    obtain ⟨C,hC⟩ := eventually_atTop.mp (Filter.eventually_all.mpr (factory r))
    exact ⟨⌈C⌉₊, fun t ht ↦ hC _ ((Nat.le_ceil C).trans ht)⟩
  let cost (r : ℕ) := max (extraCost r) ((Finset.range (r+1)).sup (fun u ↦ (hc u).choose))
  obtain ⟨G⟩ := exists_grid cost
  obtain ⟨X,hX⟩ := G.exists_prescribes
  obtain ⟨L,hS,hQ⟩ := exists_scheduled_layout G (fun s l ↦ Q (G.r s) (G.signWord X s) l) (by
    intro i t ht
    have hle : (hc (G.r i)).choose ≤ cost (G.r i+3) :=
      (Finset.le_sup (f:=fun u ↦ (hc u).choose) (Finset.mem_range.mpr (show G.r i < G.r i + 3 + 1 by omega))).trans (le_max_right ..)
    exact (hc _).choose_spec t ((by exact_mod_cast hle : ((hc (G.r i)).choose:ℝ) ≤ cost (G.r i+3)).trans ht) _ )
  exact ⟨cost,G,X,L,fun _ ↦ le_max_left ..,hS,hX,hQ⟩

end
end E66
