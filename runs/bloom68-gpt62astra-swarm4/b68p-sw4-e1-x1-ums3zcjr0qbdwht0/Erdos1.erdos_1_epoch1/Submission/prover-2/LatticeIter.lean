import Submission.LatticeGlue
/-! # Iterate the full lattice lift and extract a projected basis. -/
namespace Erdos1.LatticeGlue
open Matrix Filter
open scoped Matrix Topology
structure Ambient where
  I : Type
  [ft : Fintype I]
  [de : DecidableEq I]
  card_ge : 2 ≤ Fintype.card I
  A : Matrix I I ℚ
  port : I
  height : ℚ
  pos : 0 < height
  det_pos : 0 < A.det
  col : ∀ j, ∑ i, A i j = if j = port then height else 0
  free : CubeFree A
attribute [instance] Ambient.ft Ambient.de
def Ambient.ratio (L : Ambient) : ℚ := L.A.det / L.height
private def seedM : Matrix (Fin 2) (Fin 2) ℚ := !![1,-1; 0,1]
private lemma seed_free : CubeFree seedM := by
  intro z hz i
  have h0 := hz 0
  have h1 := hz 1
  simp [seedM, mulVec, dotProduct, Fin.sum_univ_two, abs_lt] at h0 h1
  have ha : -1 < z 1 ∧ z 1 < 1 := by exact_mod_cast h1
  have hb : z 1 = 0 := by omega
  rw [hb] at h0
  norm_num at h0
  have hc : 0 < 1 + z 0 ∧ z 0 < 1 := by exact_mod_cast h0
  fin_cases i <;> simp <;> omega
private noncomputable def seed : Ambient where
  I := Fin 2
  card_ge := by simp
  A := seedM
  port := 0
  height := 1
  pos := by norm_num
  det_pos := by norm_num [seedM, Matrix.det_fin_two]
  col := by intro j; fin_cases j <;> norm_num [seedM, Fin.sum_univ_two]
  free := seed_free

theorem exists_width (m : ℕ) : ∃ k : ℕ, (1+(1/2:ℚ)^(2*k+3))^m ≤ 5/4 := by
  have ht : Tendsto (fun k : ℕ => 2*k+3) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
    (by norm_num)).comp ht
  have h' : Tendsto (fun k : ℕ => (1+(1/2:ℝ)^(2*k+3))^m) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add h).pow m
  obtain ⟨k,hk⟩ := (h'.eventually_lt_const (by norm_num : (1:ℝ)<5/4)).exists
  refine ⟨k, (Rat.cast_le (K:=ℝ)).mp ?_⟩
  push_cast
  exact hk.le

def Gadgets : Prop := ∀ m : ℕ, ∃ (p : ℕ) (C : Matrix (Fin (p+1)) (Fin (p+1)) ℚ),
  CubeFree C ∧ OnePort C ∧ (∀ j, ∑ i, C i j = 3/2) ∧ 0 < C.det ∧ C.det ^ m ≤ 5/4
private theorem step (hG : Gadgets) (L : Ambient) : ∃ K : Ambient,
    K.ratio ≤ 5/6 * L.ratio := by
  obtain ⟨p,C,hf,hp,hc,hd,he⟩ := hG (Fintype.card L.I)
  let K : Ambient := {
    I := Fin (p+1) × L.I
    card_ge := by simpa [Fintype.card_prod] using
      (le_trans L.card_ge (Nat.le_mul_of_pos_left _ (Nat.succ_pos p)))
    A := lift C L.A
    port := (0,L.port)
    height := 3/2 * L.height
    pos := mul_pos (by norm_num) L.pos
    det_pos := by rw [lift_det]; exact mul_pos (pow_pos hd _) L.det_pos
    col := by
      rintro ⟨j,i⟩
      rw [lift_col C L.A hc]
      refine Fin.cases ?_ (fun a => ?_) j
      · simp [L.col, mul_ite]
      · simp
    free := lift_free C L.A hp hf L.free }
  refine ⟨K, ?_⟩
  change (lift C L.A).det / (3/2 * L.height) ≤ 5/6 * (L.A.det / L.height)
  rw [lift_det]
  have h := mul_le_mul_of_nonneg_right he L.det_pos.le
  field_simp [L.pos]
  linarith
private theorem iter (hG : Gadgets) : ∀ k : ℕ, ∃ L : Ambient, L.ratio ≤ (5/6 : ℚ)^k := by
  intro k
  induction k with
  | zero =>
    refine ⟨seed, ?_⟩
    change seedM.det / 1 ≤ (5/6:ℚ)^0
    norm_num [seedM, Matrix.det_fin_two]
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨K, hK⟩ := step hG L
    refine ⟨K, hK.trans ?_⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hL (by norm_num)

theorem Ambient.project (L : Ambient) : ∃ (d : ℕ) (T : Matrix (Fin (d+1)) (Fin d) ℚ),
    1 ≤ d ∧ (∀ j, ∑ i, T i j = 0) ∧ |(T.submatrix Fin.castSucc id).det| = L.ratio ∧
    (∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 1 ≤ |(T *ᵥ fun j => (z j : ℚ)) i|) := by
  classical
  let d := Fintype.card L.I - 1
  have hc := L.card_ge
  have he : Fintype.card L.I = d + 1 := by dsimp [d]; omega
  let e : Fin (d+1) ≃ L.I := (Fintype.equivFinOfCardEq he).symm
  let B := L.A.submatrix e e
  let j0 := e.symm L.port
  have hB (j) : ∑ i, B i j = if j = j0 then L.height else 0 := by
    change (∑ i : Fin (d+1), L.A (e i) (e j)) = _
    rw [e.sum_comp (fun i => L.A i (e j)), L.col]
    simp [j0, Equiv.eq_symm_apply]
  have hdet : B.det = L.A.det := det_submatrix_equiv_self e L.A
  let T : Matrix (Fin (d+1)) (Fin d) ℚ := B.submatrix id j0.succAbove
  refine ⟨d, T, by dsimp [d]; omega, ?_, ?_, ?_⟩
  · intro j
    change (∑ i, B i (j0.succAbove j)) = 0
    rw [hB, if_neg (j0.succAbove_ne j)]
  · have h := det_eq_sum_column_mul_submatrix_succAbove_succAbove_det B (Fin.last d) j0
      (fun j hj => by rw [hB, if_neg hj])
    rw [hB, if_pos rfl, hdet, Fin.succAbove_last] at h
    have ha := congrArg abs h
    simp [abs_mul, abs_pow, abs_of_pos L.pos, abs_of_pos L.det_pos] at ha
    change |(B.submatrix Fin.castSucc j0.succAbove).det| = L.A.det / L.height
    exact (eq_div_iff L.pos.ne').mpr (by linarith)
  · have hfree : CubeFree B := by
      intro z hz i
      have h := L.free (z ∘ e.symm)
      have hh : ∀ t, |(L.A *ᵥ fun j => ((z ∘ e.symm) j : ℚ)) t| < 1 := by
        intro t
        specialize hz (e.symm t)
        simpa [B, submatrix_mulVec_equiv, Function.comp_def] using hz
      simpa using h hh (e i)
    intro z hn
    by_contra! ha
    let zz : Fin (d+1) → ℤ := j0.insertNth 0 z
    have hzz : ∀ i, |(B *ᵥ fun k => (zz k : ℚ)) i| < 1 := by
      intro i
      have hh : (B *ᵥ fun k => (zz k : ℚ)) i = (T *ᵥ fun j => (z j : ℚ)) i := by
        change (∑ k, B i k * (zz k : ℚ)) = ∑ j, B i (j0.succAbove j) * (z j : ℚ)
        rw [Fin.sum_univ_succAbove _ j0]
        simp [zz]
      rw [hh]
      exact ha i
    apply hn
    funext j
    simpa [zz] using hfree zz hzz (j0.succAbove j)

theorem small_basis (hG : Gadgets) (ε : ℝ) (he : 0 < ε) :
    ∃ (d : ℕ) (T : Matrix (Fin (d+1)) (Fin d) ℚ), 1 ≤ d ∧
      (∀ j, ∑ i, T i j = 0) ∧ 0 < |(T.submatrix Fin.castSucc id).det| ∧
      ((|(T.submatrix Fin.castSucc id).det| : ℚ) : ℝ) ≤ ε ∧
      (∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 1 ≤ |(T *ᵥ fun j => (z j : ℚ)) i|) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (5/6:ℝ)<1)
  obtain ⟨L,hL⟩ := iter hG k
  obtain ⟨d,T,hd,hcol,hdet,hfree⟩ := L.project
  refine ⟨d,T,hd,hcol, hdet ▸ div_pos L.det_pos L.pos, ?_,hfree⟩
  rw [hdet]
  have ht := (Rat.cast_le (K:=ℝ)).mpr hL
  push_cast at ht
  exact ht.trans hk.le
end Erdos1.LatticeGlue
