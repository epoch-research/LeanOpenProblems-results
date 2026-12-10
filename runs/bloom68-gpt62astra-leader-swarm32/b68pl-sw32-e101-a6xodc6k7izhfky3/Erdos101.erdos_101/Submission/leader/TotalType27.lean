import Submission.RankLaw27

/-! An everywhere-defined Borel primary type, with exact covariance for **every** world
(including malformed worlds). This avoids modifying the stationary measure or using
nonmeasurable conull subtypes to obtain total dependent field families. -/
namespace Erdos101.TotalType27
open MeasureTheory Set Filter Topology MvPolynomial
open StationaryLimit27 PrimaryMarks27
noncomputable section

variable {K A D : Type*}
abbrev Signs (K : Type*) := Rank → PrimaryMarks27.Poly K → Fin 3

def read (ω : Space A K) : Signs K := fun g p => test (g,p) ω

def Fits (s : Signs K) (P : Finset (PrimaryMarks27.Poly K)) : Prop :=
  ∃ x : Rank × K → ℝ, ∀ p ∈ P, encodeSign (aeval x p) = s 0 p

def Nice (s : Signs K) : Prop :=
  (∀ g p, s g p = s 0 (rename (move g) p)) ∧ ∀ P, Fits s P

def Sound (s : Signs K) : Prop := ∀ g : Rank, Nice (shift g s)

lemma shift_zero (s : Rank → A) : shift 0 s = s := by ext g; simp [shift]
lemma shift_shift (s : Rank → A) (g h : Rank) : shift h (shift g s) = shift (g+h) s := by
  funext x; simp [shift,add_assoc]

lemma sound_shift (s : Signs K) (g : Rank) : Sound (shift g s) ↔ Sound s := by
  constructor
  · intro h t
    simpa only [shift_shift, add_neg_cancel_left] using h (-g+t)
  · intro h t
    rw [shift_shift]; exact h _

lemma sound_root {s : Signs K} (h : Sound s) : Nice s := by simpa only [shift_zero] using h 0

lemma fits_closed (P : Finset (PrimaryMarks27.Poly K)) : IsClosed {s : Signs K | Fits s P} := by
  classical
  let W : Set (P → Fin 3) := Set.range (fun x : Rank × K → ℝ => fun p : P => encodeSign (aeval x p.val))
  let proj : Signs K → P → Fin 3 := fun s p => s 0 p.val
  have hc : Continuous proj := continuous_pi (fun p => (continuous_apply p.val).comp (continuous_apply 0))
  convert (isClosed_discrete W).preimage hc using 1
  ext s
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x, funext fun p => h p.1 p.2⟩
  · rintro ⟨x,h⟩
    exact ⟨x, fun p hp => congrFun h ⟨p,hp⟩⟩

lemma nice_closed : IsClosed {s : Signs K | Nice s} := by
  change IsClosed ({s : Signs K | ∀ g p, s g p = s 0 (rename (move g) p)} ∩ {s | ∀ P, Fits s P})
  apply IsClosed.inter <;> -- intersections rather than finite cardinal bounds
    simp only [ofPred_forall]
  · exact isClosed_iInter fun g => isClosed_iInter (fun p => isClosed_eq
      ((continuous_apply p).comp (continuous_apply g))
      ((continuous_apply _).comp (continuous_apply 0)))
  · exact isClosed_iInter fits_closed

lemma sound_closed : IsClosed {s : Signs K | Sound s} := by
  change IsClosed {s : Signs K | ∀ g, Nice (shift g s)}
  simp only [ofPred_forall]; exact isClosed_iInter fun g => nice_closed.preimage (shift_cont g)

open Classical in
/-- On the malformed invariant set, use the exact theory of the all-zero tuple, which
is fixed under all rank translations. -/
def oracle (s : Signs K) (p : PrimaryMarks27.Poly K) : Fin 3 :=
  if Sound s then s 0 p else encodeSign (aeval (fun _ : Rank × K => (0 : ℝ)) p)

lemma oracle_shift (s : Signs K) (g : Rank) (p : PrimaryMarks27.Poly K) :
    oracle (shift g s) p = oracle s (rename (move g) p) := by
  by_cases h : Sound s
  · simp only [oracle, if_pos h, if_pos ((sound_shift s g).mpr h), shift, add_zero]
    exact (sound_root h).1 g p
  · simp only [oracle, if_neg h, if_neg ((sound_shift s g).not.mpr h),aeval_rename]
    rfl

lemma oracle_fits (s : Signs K) (P : Finset (PrimaryMarks27.Poly K)) : ∃ x : Rank × K → ℝ, ∀ p ∈ P,
    encodeSign (aeval x p) = oracle s p := by
  by_cases h : Sound s
  · simpa only [oracle,if_pos h,Fits] using (sound_root h).2 P
  · exact ⟨fun _ => 0, fun _ _ => by simp only [oracle,if_neg h]⟩

local instance polycnt [Countable K] : Countable (PrimaryMarks27.Poly K) :=
  (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=(Rank × K) →₀ ℕ)).countable
lemma oracle_measurable [Countable K] (p : PrimaryMarks27.Poly K) : Measurable (fun s : Signs K => oracle s p) :=
  Measurable.ite sound_closed.measurableSet ((measurable_pi_apply p).comp (measurable_pi_apply 0)) measurable_const

lemma read_measurable [MeasurableSpace A] : Measurable (read (A:=A) (K:=K)) :=
  measurable_pi_lambda _ fun g => measurable_pi_lambda _ fun p => (measurable_pi_apply p).comp (measurable_snd.comp (measurable_pi_apply g))
lemma read_shift (g : Rank) (ω : Space A K) : read (shift g ω) = shift g (read ω) := rfl

def bit (ω : Space A K) (p : PrimaryMarks27.Poly K) := oracle (read ω) p
lemma bit_measurable [MeasurableSpace A] [Countable K] (p : PrimaryMarks27.Poly K) : Measurable (fun ω : Space A K => bit ω p) :=
  (oracle_measurable _).comp read_measurable
lemma bit_shift (g : Rank) (ω : Space A K) (p : PrimaryMarks27.Poly K) : bit (shift g ω) p = bit ω (rename (move g) p) :=
  oracle_shift (read ω) g p

/-- Both membership bits have the orientation expected by the coordinate-field family. -/
lemma realize (ω : Space A K) (P : Finset (PrimaryMarks27.Poly K)) : ∃ x : Rank × K → ℝ, ∀ p ∈ P,
      (aeval x p = 0 ↔ bit ω p = 0) ∧ (0 ≤ aeval x p ↔ bit ω p ≠ 1) := by
  obtain ⟨x,h⟩ := oracle_fits (read ω) P
  refine ⟨x, fun p hp => ?_⟩
  change (_ ↔ oracle _ _ = 0) ∧ (_ ↔ oracle _ _ ≠ 1)
  rw [← h p hp,encodeSign_zero,Ne,encodeSign_neg,not_lt]
  exact ⟨Iff.rfl,Iff.rfl⟩

lemma root_sound_ae [MeasurableSpace A] (μ : Measure (Space A K))
    (hinv : ∀ g : Rank, MeasurePreserving (shift g) μ μ) (hn : ∀ᵐ ω ∂μ, Nice (read ω)) :
    ∀ᵐ ω ∂μ, Sound (read ω) := by
  apply ae_all_iff.mpr
  intro g
  exact (hinv g).quasiMeasurePreserving.ae hn

section Model
variable [TopologicalSpace A] [T2Space A] [SecondCountableTopology A] [MeasurableSpace A] [CompactSpace A] [BorelSpace A]
  [Countable D] [Countable K]
open RankLaw27
variable (side : ℕ → ℕ) (c : (j : ℕ) → Chart A D K (side j))

/-- Totalization has not altered *any* observed primary bit of almost every world,
simultaneously at all root choices and on all rational polynomial queries. -/
theorem bit_eq_observed (hs : Tendsto side atTop atTop) :
    ∀ᵐ ω ∂(μ side c : Measure (World A D K)), ∀ g p, bit (shift g ω) p = test (g,p) ω := by
  have hg := root_sound_ae _ (RankLaw27.invariant side c) (RankLaw27.primary side c hs)
  filter_upwards [hg] with ω h g p
  change oracle (shift g (read ω)) p = _
  rw [oracle, if_pos ((sound_shift _ g).mpr h)]
  simp [shift,read]

end Model
end
end Erdos101.TotalType27
#print axioms Erdos101.TotalType27.bit_measurable
#print axioms Erdos101.TotalType27.bit_shift
#print axioms Erdos101.TotalType27.realize
#print axioms Erdos101.TotalType27.bit_eq_observed
