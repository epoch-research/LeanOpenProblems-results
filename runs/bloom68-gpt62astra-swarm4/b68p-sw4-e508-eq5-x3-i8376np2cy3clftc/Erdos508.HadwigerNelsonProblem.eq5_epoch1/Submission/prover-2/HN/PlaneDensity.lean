import Submission.HN.PlaneOrbit
namespace HNFormal
open HNAudit Filter Set ComplexConjugate
open scoped Topology
noncomputable section

theorem exists_alg_seq (x : ℂ) : ∃ f : ℕ → A, Tendsto (fun n => (f n : ℂ)) atTop (𝓝 x) := by
  obtain ⟨p,_,_,hp⟩ := Real.exists_seq_rat_strictMono_tendsto x.re
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictMono_tendsto x.im
  refine ⟨fun n => (p n : A) + (q n : A)*planeI, ?_⟩
  change Tendsto (fun n => (p n : ℂ) + (q n : ℂ)*Complex.I) atTop (𝓝 x)
  have P := Complex.continuous_ofReal.continuousAt.tendsto.comp hp
  have Q := Complex.continuous_ofReal.continuousAt.tendsto.comp hq
  simpa only [Function.comp_def,Complex.ofReal_ratCast,Complex.re_add_im] using P.add (Q.mul_const Complex.I)

private lemma norm_mem_algPlane (z : A) : (‖(z:ℂ)‖:ℂ) ∈ A := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n:=2) (by decide)
  apply mem_algebraicClosure_iff.mp
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  exact A.mul_mem (planeConj z).property z.property

theorem exists_unit_alg_seq (u : ℂ) (hu : ‖u‖=1) :
    ∃ f : ℕ → A, (∀ n, ‖(f n:ℂ)‖=1) ∧ Tendsto (fun n => (f n:ℂ)) atTop (𝓝 u) := by
  classical
  obtain ⟨g,hg⟩ := exists_alg_seq u
  have hn : u ≠ 0 := by rintro rfl; simp at hu
  let t (n : ℕ) : A := ⟨((g n:ℂ) / (‖(g n:ℂ)‖:ℂ)), A.div_mem (g n).property (norm_mem_algPlane (g n))⟩
  let f (n : ℕ) : A := if (g n : ℂ)=0 then 1 else t n
  refine ⟨f, fun n => ?_, ?_⟩
  · by_cases h : (g n:ℂ)=0
    · simp only [f,if_pos h,IntermediateField.coe_one,norm_one]
    · simp only [f,if_neg h,t,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]
  · have hnorm := Complex.continuous_ofReal.continuousAt.tendsto.comp hg.norm
    have hN : (‖u‖:ℂ) ≠ 0 := by simp [hu]
    have ht : Tendsto (fun n => ((t n:A):ℂ)) atTop (𝓝 u) := by
      simpa only [t, Function.comp_def,hu,Complex.ofReal_one,div_one,Pi.div_def] using hg.div hnorm hN
    apply ht.congr'
    filter_upwards [hg.eventually_ne hn] with n h using by simp only [f,if_neg h]

theorem zero_of_alg_unit {E : Type*} [TopologicalSpace E] [T1Space E] [Zero E]
    (K : ℂ → ℂ → E) (hk : Continuous (Function.uncurry K))
    (h : ∀ x u : A, ‖(u:ℂ)‖=1 → K (x:ℂ) ((x:ℂ)+(u:ℂ)) = 0) :
    ∀ x u : ℂ, ‖u‖ = 1 → K x (x+u) = 0 := by
  intro x u hu
  obtain ⟨a,ha⟩ := exists_alg_seq x
  obtain ⟨b,hb,hb'⟩ := exists_unit_alg_seq u hu
  have hlim := (hk.tendsto (x,x+u)).comp (ha.prodMk_nhds (ha.add hb'))
  exact isClosed_singleton.mem_of_tendsto hlim (.of_forall fun n => h (a n) (b n) (hb n))
end
end HNFormal
