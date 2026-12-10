import Submission.Proof.W31.Analytic
import Submission.Proof.W31.SlabLower
import Submission.Proof.W31.SlabUpper
import Submission.Proof.W31.SupportCount

/-! The passed-antichain mass estimate at compact shape, with constants chosen
before the slab parameter. All analytic and arithmetic inputs are unconditional. -/
namespace Pass31
open Real Filter

private theorem lower_barrier_le_on_base {H J : Bool → ℝ → ℝ} {K A t : ℝ} {s : State}
    (law : ProfileLaw H J K) (hH : ∀ σ u, H σ u ≤ 8) (hA : 2 ≤ A) (ht : 0 < t)
    (hs : s.Good) (hbase : A*t/2 ≤ s.ell) :
    barrier H J t s ≤ (8 + 8*K) * (s.E / t^2) := by
  have he := Good.E_pos hs
  have hl := Good.ell_pos hs
  have hu := Good.one_le_param hs
  have hb := b_pos_of_one_le hu
  have hle : t ≤ s.ell := by linarith only [mul_le_mul_of_nonneg_right hA ht.le,hbase]
  have hr : t/s.ell ≤ 1 := (div_le_one hl).mpr hle
  have hJ : J s.σ s.param ≤ 8*K := by
    rw [law.J_eq _ _ hu]
    linarith only [mul_le_mul_of_nonneg_left (hH s.σ s.param) law.K_nonneg,hb]
  have hj' : t/s.ell * J s.σ s.param ≤ 8*K :=
    (mul_le_mul_of_nonneg_left hJ (div_nonneg ht.le hl.le)).trans <|
      mul_le_of_le_one_left (mul_nonneg (by norm_num) law.K_nonneg) hr
  have hsc : s.E/s.ell^2 ≤ s.E/t^2 :=
    div_le_div_of_nonneg_left he.le (pow_pos ht _) (pow_le_pow_left₀ ht.le hle _)
  rw [barrier, mul_comm (8+8*K)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hH _ _) hj') (Good.scale_pos hs).le).trans
    (mul_le_mul_of_nonneg_right hsc (by linarith [law.K_nonneg]))

/-- Uniform reciprocal-weight mass of the positive, distinctly prime-labelled
passed antichain, in terms of the logarithm of the residual level. -/
theorem compact_F (S : ℝ) (hS : 1 ≤ S) :
    ∃ η > (0:ℝ), ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∃ T : ℝ, ∀ t ≥ T,
      ∀ s : State, s.Good → s.param ≤ S → t ≤ η*s.ell →
        m*(s.E/s.ell^2) ≤ F t s ∧ F t s ≤ M*(s.E/s.ell^2) := by
  obtain ⟨H,J,K,C,c,E0,W0,g⟩ := analyticPackage
  obtain ⟨D,hD,htail⟩ := g.order_two
  obtain ⟨D',hD',htail'⟩ := g.order_one
  let A := 100 + 128*D + 4*K
  have hA : 100 ≤ A := by dsimp [A]; linarith only [hD,g.K_pos]
  have hApos : 0 < A := by linarith
  have hAD : 128*D ≤ A := by dsimp [A]; linarith only [g.K_pos]
  have hAK : 4*K ≤ A := by dsimp [A]; linarith only [hD]
  obtain ⟨lo,hlo,hLow⟩ := eventually_F_slab_lower A hA
  obtain ⟨d,hd,hUpp⟩ := g.law.eventually_F_slab_le_barrier A hApos hAK
  let a := lo / (8+8*K)
  have hden : 0 < 8+8*K := by linarith only [g.K_pos]
  have ha : 0 < a := div_pos hlo hden
  obtain ⟨T,hT,hsl⟩ := g.q.slab_bounded_tiny g.law (U:=1) (A:=A) (a:=a) (d:=d)
    hD' (by norm_num) htail' 0 g.c_pos hApos (by linarith [g.K_pos]) ha.le hd
  obtain ⟨T',_,htiny⟩ := exists_F_tiny_onset W0
  obtain ⟨ε,hε,m,hm,M,hM,hcmp⟩ := g.law.compact_comparison hS (fun σ => (g.H_cont σ).continuousOn)
    (fun σ u _ => g.H_pos σ u) ha hd
  let η := min ε (1/A)
  have hη : 0 < η := lt_min hε (one_div_pos.mpr hApos)
  refine ⟨η,hη,m,hm,M,hM,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hLow,hUpp,eventually_ge_atTop T,eventually_ge_atTop T'] with t hL hU ht ht'
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (hT.trans ht)
  have hb (s : State) (hs : s.Good) (hlb : A*t/2 ≤ s.ell) (hub : s.ell ≤ A*t) :
      BetweenBarriers H J t a d (F t) s := by
    refine ⟨?_,hU _ hs hlb hub⟩
    by_cases hpos : 0 < barrier H J t s
    · have hw := g.law.large_log_w_of_lower_pos hApos (by linarith only [hAK,g.K_pos]) hD hAD
          (by linarith only [hA]) htail htpos.le hs hlb hub hpos
      have he := lower_barrier_le_on_base g.law g.H_le_eight (by linarith only [hA]) htpos hs hlb
      calc _ ≤ a * ((8+8*K)*(s.E/t^2)) := mul_le_mul_of_nonneg_left he ha.le
           _ = lo*s.E/t^2 := by dsimp [a]; rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']; ring
           _ ≤ _ := hL s hs hlb hub hw
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hpos)).trans (Good.F_nonneg hs t)
  have hbb := hsl t ht (F t) (fun _ => 0) hb (fun _ hs _ _ => Good.F_nonneg hs _)
    (fun s _ _ hw => (htiny _ ht' s hw.le).le)
    (fun s _ h _ => by rw [add_zero]; exact F_eq_transfer (by linarith only [h,mul_le_mul_of_nonneg_right hA htpos.le,htpos]))
    (fun _ _ _ _ => by norm_num)
  intro s hs hup hscale
  have hl := Good.ell_pos hs
  have hηA := hscale.trans (mul_le_mul_of_nonneg_right (min_le_right ε (1/A)) hl.le)
  have hAt : t*A ≤ s.ell := (le_div_iff₀ hApos).mp (by simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hηA)
  exact hcmp t _ s htpos.le hs hup ((div_le_iff₀ hl).mpr (hscale.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl.le)))
    (hbb s hs (by linarith only [hAt,hl,mul_comm A t]))

/-- One-sided export matching the macro pair wrapper. -/
theorem compact_F_lower (S : ℝ) (hS : 1 ≤ S) :
    ∃ η > (0:ℝ), ∃ m > (0:ℝ), ∃ T : ℝ, ∀ t ≥ T,
      ∀ s : State, s.Good → s.param ≤ S → t ≤ η*s.ell → m*(s.E/s.ell^2) ≤ F t s := by
  obtain ⟨η,hη,m,hm,_,_,T,h⟩ := compact_F S hS
  exact ⟨η,hη,m,hm,T,fun t ht s hs hS hratio => (h t ht s hs hS hratio).1⟩

/-- Uniform count of every retained path even without compactness of the shape. -/
theorem ordinary_path_support_bound :
    ∃ C > (0:ℝ), ∃ X ≥ (1:ℝ), ∀ s : State, s.Good → X ≤ s.E →
      (s.paths.card : ℝ) ≤ C*s.E/s.ell^2 := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := analyticPackage
  exact a.q.exists_paths_card_upper a.law a.c_pos

end Pass31
