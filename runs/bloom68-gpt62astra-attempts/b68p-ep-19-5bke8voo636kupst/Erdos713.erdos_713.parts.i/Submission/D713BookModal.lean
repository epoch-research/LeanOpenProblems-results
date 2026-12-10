import Submission.D713BookUpper

/-! Modal labels and the total cost of discarding atypical vertices. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
open SimpleGraph Finset Filter
open scoped Classical Topology
namespace D713.BookBounds
variable {V : Type*} [Fintype V]

structure Modal (G : SimpleGraph V) (k M : ℕ) where
  T : V → Finset V
  U : V → Finset V
  sub : ∀ v, U v ⊆ nbr G v
  size : ∀ v, (T v).card ≤ k
  active : ∀ v x, x ∈ U v → (T v).card = k ∧ label G M v x = T v
  cost : ∀ v, (nbr G v \ U v).card ^ 2 ≤ errors G k M v

/-- Minimize the number of misses in one row of each wedge table. -/
theorem modal_exists (G : SimpleGraph V) (k M : ℕ) : Nonempty (Modal G k M) := by
  classical
  have atVertex (v : V) : ∃ T U : Finset V, U ⊆ nbr G v ∧ T.card ≤ k ∧
      (∀ x ∈ U, T.card = k ∧ label G M v x = T) ∧ (nbr G v \ U).card ^ 2 ≤ errors G k M v := by
    rcases (nbr G v).eq_empty_or_nonempty with he|hn
    · exact ⟨∅,∅,by simp,by simp,by simp,by simp [he]⟩
    obtain ⟨a,ha,hmin⟩ := (nbr G v).exists_min_image (fun x ↦ (misses G k M v x).card) hn
    let U := (nbr G v).filter (Agree G k M v a)
    let T := if (label G M v a).card = k then label G M v a else ∅
    have eq : nbr G v \ U = misses G k M v a := by ext; simp [U,misses]; tauto
    have h₁ := sum_le_sum (s := nbr G v) fun x hx ↦ hmin x hx
    simp only [sum_const,smul_eq_mul] at h₁
    refine ⟨T,U,filter_subset ..,by dsimp [T]; split_ifs <;> simp_all,?_,?_⟩
    · intro x hx; have h := (mem_filter.mp hx).2; exact ⟨by simp [T,h.1],by simpa only [T,if_pos h.1] using h.2.symm⟩
    · rw [eq,sq]; exact (Nat.mul_le_mul_right _ (card_filter_le ..)).trans h₁
  choose T U h using atVertex
  exact ⟨⟨T,U,fun v ↦ (h v).1, fun v ↦ (h v).2.1, fun v ↦ (h v).2.2.1, fun v ↦ (h v).2.2.2⟩⟩

namespace Modal
variable {n k M : ℕ} {G : SimpleGraph (Fin n)} (P : Modal G k M)
noncomputable def missed (v : Fin n) : Finset (Fin n) := nbr G v \ P.U v
noncomputable def noise (v : Fin n) : ℝ := |(mass G k M v:ℝ) - alpha k * radius n| + (P.missed v).card
noncomputable def total : ℝ := ∑ v, P.noise v
noncomputable def typical : Finset (Fin n) := univ.filter fun v ↦ P.noise v ≤ radius n / 8
noncomputable def core : Finset (Fin n) := P.typical.filter fun v ↦ P.T v ⊆ P.typical

@[simp] theorem mem_typical {v} : v ∈ P.typical ↔ P.noise v ≤ radius n / 8 := by simp [typical]
@[simp] theorem mem_core {v} : v ∈ P.core ↔ v ∈ P.typical ∧ P.T v ⊆ P.typical := mem_filter

theorem noise_nn (v) : 0 ≤ P.noise v := by dsimp [noise]; positivity
theorem total_nn : 0 ≤ P.total := sum_nonneg fun v _ ↦ P.noise_nn v

theorem noise_bound (hn : 0 < n) (hk : 0 < k) :
    P.total / ((n:ℝ)*radius n) ≤ Real.sqrt (2*energy G k M) := by
  have sqv (v) : P.noise v ^ 2 ≤ 2*deviation G k M v + 2*(errors G k M v:ℝ) := by
    have h : ((P.missed v).card:ℝ)^2 ≤ errors G k M v := by
      norm_cast; convert! P.cost v using 3; ext; simp [missed]
    unfold noise deviation
    nlinarith only [h, sq_abs ((mass G k M v:ℝ)-alpha k*radius n),
      sq_nonneg (|(mass G k M v:ℝ)-alpha k*radius n|-(P.missed v).card)]
  have s₁ := sum_le_sum (s := univ) fun v _ ↦ sqv v
  simp only [sum_add_distrib,← mul_sum] at s₁
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := P.noise)
  simp only [card_univ,Fintype.card_fin] at hcs
  have hd : 0 ≤ ∑ v, deviation G k M v := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hk' : (1:ℝ) ≤ 2*k := by exact_mod_cast (show 1 ≤ 2*k by omega)
  have h₁ := mul_le_mul_of_nonneg_right hk' hd
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,mul_pow,radius_sq,div_le_iff₀ (by positivity)]; unfold energy
  field_simp
  unfold total
  nlinarith only [hcs.trans (mul_le_mul_of_nonneg_left s₁ (Nat.cast_nonneg n)),
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*(n:ℝ) by positivity)]

theorem weight_range (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M)
    {v x} (hx : x ∈ nbr G v) : k ≤ weight G k M v x ∧ weight G k M v x ≤ 3*k := by
  have := label_budget hM hf hc (mem_nbr.mp hx); unfold weight load; omega

theorem mass_range (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M) (v : Fin n) :
    (nbr G v).card ≤ mass G k M v ∧ mass G k M v ≤ (nbr G v).card * (3*k) := by
  have h (x) (hx : x ∈ nbr G v) := weight_range hk hM hf hc hx
  constructor
  · simpa [mass] using sum_le_sum (s := nbr G v) fun x hx ↦ (show 1 ≤ weight G k M v x from hk.trans_le (h x hx).1)
  · simpa [mass] using sum_le_sum (s := nbr G v) fun x hx ↦ (h x hx).2

theorem typical_data (hn : 0 < n) (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M)
    {v} (hv : v ∈ P.typical) : radius n / 4 ≤ ((P.U v).card:ℝ) ∧ ((P.missed v).card:ℝ) ≤ radius n/8 ∧
      v ∈ P.T v ∧ (P.T v).card = k := by
  have hnoise := (P.mem_typical.mp hv)
  have q (v) : ((P.missed v).card:ℝ) ≤ P.noise v := le_add_of_nonneg_left (abs_nonneg _)
  have h₁ : alpha k * radius n ≤ (mass G k M v:ℝ)+P.noise v := by unfold noise; linarith [neg_le_abs ((mass G k M v:ℝ)-alpha k*radius n),(Nat.cast_nonneg (P.missed v).card : (0:ℝ) ≤ _)]
  have h₂ : (mass G k M v:ℝ) ≤ (nbr G v).card*(3*(k:ℝ)) := by exact_mod_cast (mass_range hk hM hf hc v).2
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : (1:ℝ) ≤ Real.sqrt k := (Real.one_le_sqrt).mpr hk'
  have h₃ : 2*k*radius n ≤ alpha k * radius n := by unfold alpha; nlinarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*(k:ℝ)*radius n by have := radius_pos hn; positivity)]
  have hr := radius_pos hn
  have deg : radius n/2 ≤ ((nbr G v).card:ℝ) := by
    by_contra! ht
    nlinarith only [mul_lt_mul_of_pos_right ht (show 0 < 3*(k:ℝ) by positivity),h₁,h₂,h₃,hnoise,mul_le_mul_of_nonneg_right hk' hr.le]
  have decomp : ((P.missed v).card:ℝ) + (P.U v).card = (nbr G v).card := by exact_mod_cast card_sdiff_add_card_eq_card (P.sub v)
  have hu : radius n/4 ≤ ((P.U v).card:ℝ) := by linarith only [deg,decomp,q v,hnoise]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.U v).card by exact_mod_cast (show (0:ℝ) < (P.U v).card by linarith))
  have ha := P.active v x hx
  exact ⟨hu,(q v).trans hnoise,ha.2 ▸ mem_label.mpr (.inl rfl),ha.1⟩

/-- A modal group sees all of the frequent neighbors, in either orientation of the label. -/
theorem sees {v w x} (hw : w ∈ P.T v) (hx : x ∈ P.U v) : G.Adj w x ∧ v ∈ label G M w x := by
  rw [← (P.active v x hx).2] at hw
  rcases mem_label.mp hw with rfl | ⟨h,hr⟩
  · exact ⟨mem_nbr.mp (P.sub _ hx),mem_label.mpr (.inl rfl)⟩
  · exact ⟨h.symm, mem_label.mpr (.inr ⟨(mem_nbr.mp (P.sub _ hx)).symm,rich_comm.mp hr⟩)⟩

theorem core_closed (hn : 0 < n) (hk : 0 < k) (hM : 2*(2*k-1)+2 ≤ M) (hrM : (M:ℝ) ≤ radius n/4)
    (hf : (bookCount k).Free G) (hc : CleanAt G M) {v} (hv : v ∈ P.core) {w} (hw : w ∈ P.T v) :
    w ∈ P.core ∧ P.T w = P.T v := by
  obtain ⟨hv,hs⟩ := P.mem_core.mp hv
  have dv := P.typical_data hn hk hM hf hc hv
  have dw := P.typical_data hn hk hM hf hc (hs hw)
  have hlt : (P.missed w).card < (P.U v).card := by exact_mod_cast (show ((P.missed w).card:ℝ) < (P.U v).card by linarith only [dw.2.1,dv.1,radius_pos hn])
  obtain ⟨x,hx,hnx⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hxw : x ∈ P.U w := by by_contra hn; exact hnx (mem_sdiff.mpr ⟨mem_nbr.mpr (P.sees hw hx).1,hn⟩)
  have sub : P.T v ⊆ P.T w := by
    intro z hz; rw [← (P.active w x hxw).2]; apply mem_label.mpr
    by_cases he : z = w
    · exact .inl he
    · refine .inr ⟨(P.sees hz hx).1.symm,Ne.symm he,?_⟩
      apply le_trans (show M ≤ (P.U v).card by exact_mod_cast hrM.trans dv.1)
      exact card_le_card fun y hy ↦ mem_cn.mpr ⟨(P.sees hw hy).1,(P.sees hz hy).1⟩
  have eq := eq_of_subset_of_card_le sub (dw.2.2.2.trans dv.2.2.2.symm).le
  exact ⟨P.mem_core.mpr ⟨hs hw,eq ▸ hs⟩,eq.symm⟩

end Modal
end D713.BookBounds
