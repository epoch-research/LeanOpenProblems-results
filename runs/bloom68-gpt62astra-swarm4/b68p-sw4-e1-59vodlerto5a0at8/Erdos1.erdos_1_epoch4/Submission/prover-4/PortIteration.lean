import Submission.PortLaw
import Submission.PortDet
import Submission.PortRoot

/-! # Rectangular devices with arbitrarily small maximal minors

At each stage the column sum grows by `1/2`. An odd cycle length controls the
determinant increment, and the preceding stage can be chosen sufficiently
close to one even after its determinant is raised to that cycle length.
-/

namespace Erdos1.Port
open scoped BigOperators Matrix

private structure Device (k : ℕ) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  [nt : Nontrivial I]
  p : I
  R : Matrix I I ℚ
  col : ColSum R ((k + 2) / 2)
  detPos : 0 < R.det
  avoid : Admissible R
  port : HasPort R p

attribute [instance] Device.fin Device.dec Device.nt

private noncomputable def base : Device 0 where
  I := Fin 2
  p := 0
  R := 1
  col := by intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, Matrix.one_apply]
  detPos := by simp
  avoid := by
    intro x hx
    funext i
    have h : |(x i : ℚ)| < 1 := by simpa using hx i
    have h' : |x i| < 1 := by exact_mod_cast h
    obtain ⟨hlo,hhi⟩ := abs_lt.mp h'
    change x i = 0
    omega
  port := by
    intro z _ hz
    have h : (z 1 : ℚ) < 1 := by simpa using hz (1 : Fin 2) (by decide)
    have h' : z 1 < 1 := by exact_mod_cast h
    have h'' : (z 1 : ℚ) ≤ 0 := by exact_mod_cast (show z 1 ≤ 0 by omega)
    simpa [Fin.sum_univ_two] using h''

private noncomputable def advance {k : ℕ} (M : Device k) (g : ℕ) [NeZero g] (hg : Odd g) : Device (k+1) where
  I := Fin g × M.I
  p := (0,M.p)
  R := portMatrix (g := g) M.R M.p (1/2)
  col := by
    convert! port_colSum (g := g) (p := M.p) (c := 1/2) M.col using 1
    push_cast; ring
  detPos := by
    rw [port_det M.detPos.ne' M.col (by positivity) hg]; have := M.detPos; positivity
  avoid := port_admissible M.avoid M.port hg (by norm_num) (by norm_num)
  port := port_hasPort M.port (by norm_num) (by norm_num)

private theorem advance_det {k : ℕ} (M : Device k) (g : ℕ) [NeZero g] (hg : Odd g) :
    (advance M g hg).R.det = M.R.det ^ g * (1 + ((1/2) / ((k+2)/2)) ^ g) :=
  port_det M.detPos.ne' M.col (by positivity) hg

open Filter Topology in
private theorem close_power (g : ℕ) (β : ℚ) (hβ : 1 < β) : ∃ a : ℚ, 1 < a ∧ a^g < β := by
  have hlim := (continuousAt_pow (1 : ℚ) g).tendsto
  have ham : ∀ᶠ x : ℚ in 𝓝 1, x^g < β := hlim.eventually_lt_const (by simpa using hβ)
  have hgt : ∀ᶠ x : ℚ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  exact (hgt.and (ham.filter_mono nhdsWithin_le_nhds)).exists

private theorem small_device (k : ℕ) (ε : ℚ) (hε : 0 < ε) :
    ∃ M : Device k, M.R.det < 1+ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨base, ?_⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℚ).det < 1+ε
    rw [Matrix.det_one]; linarith
  | succ k ih =>
    let s : ℚ := (k+2)/2
    let r : ℚ := (1/2)/s
    have hs : (1/2 : ℚ) < s := by dsimp [s]; linarith [show (0:ℚ) ≤ k by positivity]
    have hspos : 0 < s := by linarith
    have hrl : r < 1 := (div_lt_one hspos).mpr hs
    have hr0 : 0 ≤ r := div_nonneg (by norm_num) hspos.le
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε hrl
    let g := 2*m+1
    have : NeZero g := ⟨by dsimp [g]; omega⟩
    have ho : Odd g := ⟨m,rfl⟩
    have hrg : r^g < ε := lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hrl.le (by dsimp [g]; omega)) hm
    have hgpos : 0 < 1+r^g := by positivity
    have hrat : 1 < (1+ε)/(1+r^g) := (one_lt_div hgpos).mpr (by linarith)
    obtain ⟨a,ha,hpow⟩ := close_power g _ hrat
    obtain ⟨M,hM⟩ := ih (a-1) (sub_pos.mpr ha)
    have hM' : M.R.det ≤ a := by linarith
    refine ⟨advance M g ho, ?_⟩
    rw [advance_det]
    exact (lt_div_iff₀ hgpos).mp ((pow_le_pow_left₀ M.detPos.le hM' g).trans_lt hpow)

private theorem admissible_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {R : Matrix ι ι ℚ} (hR : Admissible R) : Admissible (R.reindex e e) := by
  intro z hz
  have h (i : ι) : (R *ᵥ fun j => (z (e j) : ℚ)) i = ((R.reindex e e) *ᵥ fun j => (z j : ℚ)) (e i) := by
    simpa [Matrix.mulVec_apply_eq_sum, Matrix.reindex_apply, Matrix.submatrix_apply] using
      e.sum_comp (fun j => R i (e.symm j) * (z j : ℚ))
  have hzero := hR (fun j => z (e j)) (fun i => h i ▸ hz (e i))
  funext j
  simpa using congrFun hzero (e.symm j)

/-- Restricting the square devices to the root lattice gives the rational
rectangular inputs used by the scalar transfer. -/
theorem exists_small_rect (u : ℚ) (hu : 0 < u) :
    ∃ (d : ℕ) (_ : 0 < d) (B : Matrix (Fin (d+1)) (Fin d) ℚ) (b : ℚ),
      RectAdmissible B ∧ 0 < b ∧ b < u ∧
        (∀ i : Fin (d+1), |(B.submatrix i.succAbove id).det| = b) ∧ (∀ j, (∑ i, B i j) = 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/u)
  obtain ⟨M,hM⟩ := small_device k 1 (by norm_num)
  let s : ℚ := (k+2)/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hb : M.R.det / s < u := by
    have hku := (div_lt_iff₀ hu).mp hk
    apply (div_lt_iff₀ hs).mpr
    dsimp [s]; nlinarith
  let d := Fintype.card M.I - 1
  have hnt : 1 < Fintype.card M.I := Fintype.one_lt_card
  have hd : 0 < d := by dsimp [d]; omega
  have he : Fintype.card M.I = d+1 := by dsimp [d]; omega
  let e := Fintype.equivFinOfCardEq he
  let R := M.R.reindex e e
  have hdR : R.det = M.R.det := Matrix.det_reindex_self e M.R
  have hc : ColSum R s := fun j => (e.symm.sum_comp (fun t => M.R t (e.symm j))).trans (M.col _)
  have hp : 0 < R.det := hdR.symm ▸ M.detPos
  refine ⟨d, hd, rootMatrix R, R.det / s, rootMatrix_admissible (admissible_reindex e M.avoid),
    div_pos hp hs, hdR.symm ▸ hb, rootMatrix_minor_abs hc hs hp, rootMatrix_colSum_zero hc⟩

end Erdos1.Port
