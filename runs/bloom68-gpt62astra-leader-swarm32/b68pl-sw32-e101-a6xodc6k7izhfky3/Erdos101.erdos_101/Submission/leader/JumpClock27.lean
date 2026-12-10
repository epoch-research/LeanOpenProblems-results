import Submission.StationaryLimit27

/-! One-hot encoding of possibly-missing unbounded lattice links. A missing cell can never
be inferred from finitely many broken links. The auxiliary clock rules this out at the limit. -/

namespace Erdos101.JumpClock27
open Filter MeasureTheory Set Topology
open StationaryLimit27
open scoped ENNReal
noncomputable section

abbrev Stamp := Fin 2 × ℝ≥0∞ × (Rank → Fin 2)
def cost (a : Rank) := a.1.natAbs + a.2.natAbs
def value : Option Rank → ℕ := Option.elim' 0 cost

def stamp (hot : Fin 2) (j : Option Rank) : Stamp :=
  (hot, value j, fun a => if some a = j then 1 else 0)

@[simp] theorem cost_none : value none = 0 := rfl
@[simp] theorem cost_some (q : Rank) : value (some q) = cost q := rfl
@[simp] theorem step_bit (hot : Fin 2) (j : Option Rank) (a : Rank) :
    (stamp hot j).2.2 a = 1 ↔ some a = j := by simp [stamp]

def box (r : ℕ) : Finset Rank := Finset.Icc (-(r:ℤ)) r ×ˢ Finset.Icc (-(r:ℤ)) r
lemma mem_box {z : Rank} {r : ℕ} (h : cost z ≤ r) : z ∈ box r := by
  have ha : z.1.natAbs ≤ r := (Nat.le_add_right _ _).trans h
  have hb : z.2.natAbs ≤ r := (Nat.le_add_left _ _).trans h
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  exact ⟨abs_le.mp (Int.natCast_natAbs _ ▸ (show (z.1.natAbs:ℤ) ≤ r from by exact_mod_cast ha)),
    abs_le.mp (Int.natCast_natAbs _ ▸ (show (z.2.natAbs:ℤ) ≤ r from by exact_mod_cast hb))⟩

section Decode
private def select (s : Stamp) (n : ℕ) := s.2.2 ((Denumerable.eqv Rank).symm n) = 1 ∨ (∀ a : Rank, s.2.2 a ≠ 1)
private lemma has_index (s : Stamp) : ∃ n, select s n := by
  by_cases h : ∃ a, s.2.2 a = 1
  · obtain ⟨a,ha⟩ := h
    exact ⟨(Denumerable.eqv Rank) a, Or.inl (by simpa using ha)⟩
  · exact ⟨0,Or.inr (fun a ha => h ⟨a,ha⟩)⟩

open scoped Classical in
def decode (s : Stamp) : Rank := (Denumerable.eqv Rank).symm (Nat.find (has_index s))

lemma decode_correct {s : Stamp} {a : Rank} (hu : ∃! a, s.2.2 a = 1) (ha : s.2.2 a = 1) : decode s = a := by
  classical
  have hp := Nat.find_spec (has_index s)
  rcases hp with h | h
  · exact hu.unique h ha
  · exact (h a ha).elim

lemma measurable_decode : Measurable decode := by
  classical
  have hev (a : Rank) : Measurable fun s : Stamp => s.2.2 a := (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd)
  have hm (n : ℕ) : MeasurableSet {s : Stamp | select s n} := by
    unfold select
    apply ((hev _ ) (measurableSet_singleton 1)).union
    change MeasurableSet {s : Stamp | ∀ a : Rank, s.2.2 a ≠ 1}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun a => ((hev a) (measurableSet_singleton 1)).compl
  exact (measurable_of_countable (Denumerable.eqv Rank).symm).comp (measurable_find has_index hm)

end Decode

section Main
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
  [BorelSpace Ω] [HasOuterApproxClosed Ω]
variable {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]

/-- A uniformly integrable norm bound is NOT required: just bounded *mean* prelimit jump
lengths, and `o(1)` chance of a hot cell with no successor in the finite arrays. Returns an
actual unique decoded displacement at almost every hot site, and its exact integrable clock. -/
theorem links (enc : ∀ n, S n → Ω) (grab : Ω → Stamp) (hg : Continuous grab)
    (occ : ∀ n, S n → Fin 2) (jmp : ∀ n, S n → Option Rank)
    (he : ∀ n z, grab (enc n z) = stamp (occ n z) (jmp n z))
    (hmissing : Tendsto (fun n => (Nat.card {z : S n // occ n z = 1 ∧ jmp n z = none} : ℝ≥0∞) / Fintype.card (S n)) atTop (𝓝 0))
    (C : ℕ) (htotal : ∀ n, ∑ z, value (jmp n z) ≤ C * Fintype.card (S n)) :
    let μ := limitLaw (fun n => law (enc n))
    (∫⁻ x, (grab x).2.1 ∂(μ : Measure Ω) ≤ (C : ℝ≥0∞)) ∧
    ∀ᵐ x ∂(μ : Measure Ω), (grab x).1 = 1 →
        (∃! a : Rank, (grab x).2.2 a = 1) ∧ ∀ a : Rank, (grab x).2.2 a = 1 → (grab x).2.1 = cost a := by
  classical
  dsimp only
  let p (n : ℕ) := law (enc n)
  let d := fun x => (grab x).2.1
  have hd : Continuous d := continuous_fst.comp (continuous_snd.comp hg)
  have hd' : ∫⁻ x, d x ∂(limitLaw p : Measure Ω) ≤ (C : ℝ≥0∞) := by
    apply clock_bound _ hd (.of_forall fun n => ?_)
    rw [law_lintegral (enc n) hd.measurable]
    simp only [d, he, stamp]
    rw [← Nat.cast_sum]
    calc _ ≤ ((C : ℝ≥0∞)*Fintype.card (S n)) / Fintype.card (S n) := ENNReal.div_le_div_right (by exact_mod_cast htotal n) _
         _ = C := ENNReal.mul_div_cancel_right (by simp [Fintype.card_ne_zero]) (by finiteness)
  refine ⟨hd', ?_⟩
  have hdFin := ae_lt_top hd.measurable (ne_top_of_le_ne_top (ENNReal.natCast_ne_top C) hd')
  let bad (k : ℕ) : Set Ω := {x | (grab x).1 = 1 ∧ d x < k ∧ ∀ q ∈ box k, (grab x).2.2 q ≠ 1}
  have hbit (a : Rank) : Continuous fun x => (grab x).2.2 a :=
    (continuous_apply a).comp (continuous_snd.comp (continuous_snd.comp hg))
  have hop (k : ℕ) : IsOpen (bad k) := by
    apply ((isOpen_discrete ({1} : Set (Fin 2))).preimage (continuous_fst.comp hg)).inter
    apply (isOpen_lt hd continuous_const).inter
    change IsOpen {x | ∀ q ∈ box k, (grab x).2.2 q ≠ 1}
    simp only [ofPred_forall]
    exact (box k).finite_toSet.isOpen_biInter (fun q _ => (isOpen_discrete ({1}ᶜ : Set (Fin 2))).preimage (hbit q))
  have hbad := ae_no_forbidden p bad hop fun k => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmissing (fun _ => bot_le) (fun n => ?_)
    rw [law_apply (enc n) (bad k) (hop k).measurableSet]
    apply ENNReal.div_le_div_right (Nat.cast_le.mpr ?_)
    apply Nat.card_mono (Set.toFinite _)
    intro z hz
    obtain ⟨ho, hc, hn⟩ := hz
    simp only [d, he] at *
    constructor
    · exact ho
    cases hq : jmp n z with
    | none => rfl
    | some q =>
        exfalso
        have hck : (cost q : ℝ≥0∞) < k := by simpa [hq,stamp] using hc
        exact hn q (mem_box (Nat.cast_lt.mp hck).le) ((step_bit _ _ _).mpr hq.symm)
  let bad2 (a : Rank) : Set Ω := {x | (grab x).2.2 a = 1 ∧ (d x ≠ cost a ∨ ∃ b, (grab x).2.2 b = 1 ∧ b ≠ a)}
  have hop2 (a : Rank) : IsOpen (bad2 a) := by
    apply ((isOpen_discrete ({1} : Set (Fin 2))).preimage (hbit a)).inter
    apply ((isOpen_compl_iff.mpr (isClosed_eq hd continuous_const))).union
    change IsOpen {x | ∃ b, (grab x).2.2 b = 1 ∧ b ≠ a}
    simp only [ofPred_exists]
    apply isOpen_iUnion
    intro b
    exact ((isOpen_discrete ({1} : Set (Fin 2))).preimage (hbit b)).inter isOpen_const
  have hbad2 := ae_no_forbidden p bad2 hop2 fun a => by
    have hzero (n : ℕ) : (p n : Measure Ω) (bad2 a) = 0 := by
      rw [law_apply (enc n) (bad2 a) (hop2 a).measurableSet]
      have : IsEmpty {s : S n // enc n s ∈ bad2 a} := ⟨fun ⟨s, ha, h⟩ => by
        have hj : some a = jmp n s := (step_bit _ _ _).mp (he n s ▸ ha)
        rcases h with hh | ⟨b,hb,hb'⟩
        · exact hh (by simp [d, he, ← hj, stamp])
        · exact hb' (Option.some.inj (((step_bit _ _ _).mp (he n s ▸ hb)).trans hj.symm))⟩
      simp
    simp only [hzero, tendsto_const_nhds]
  filter_upwards [hdFin, hbad, hbad2] with x hx hn hm hox
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hx.ne
  have hex : ∃ a, (grab x).2.2 a = 1 := by
    by_contra! hh
    exact hn k ⟨hox,hk,fun a _ => hh a⟩
  obtain ⟨a,ha⟩ := hex
  exact ⟨⟨a, ha, fun b hb => by_contra fun hba => hm a ⟨ha,Or.inr ⟨b,hb,hba⟩⟩⟩,
    fun b hb => by_contra fun h => hm b ⟨hb,Or.inl h⟩⟩

end Main
end
end Erdos101.JumpClock27
