import Submission.StarWindowRoutingJoint

/-!
# The unconditional pre-HP edge envelope of the constructed joint law

U1/U2 are disjoint fixed palettes: the 16 and 32 terminal prices are
MAXIMIZED, never added. The supported chain cap is applied before HP averaging.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open SimpleGraph StarWindow StarWindowInduced StarWindowReservoir StarWindowLocal
open PhysicalPathCover PhysicalPathCover.Mixed FiniteLaw StarWindowBridgeSchedule
open StarWindowBridge StarWindowFiniteKernel
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable {Q : Reservoirs R J T D d g} {e : E ≃ Vertex T} {M : Matching E}
namespace HPLaw
variable (L : HPLaw (k := k) Q e M)

lemma hp_origin {s : State M (Q.incidence e)} {a b : V}
    (he : hpEdge (Q := Q) (e := e) s a b) :
    (a ∈ T ∧ b ∈ Q.left) ∨ (b ∈ T ∧ a ∈ Q.left) := by
  obtain ⟨t, u, _, he⟩ := he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨(e t).property, u.property⟩
  · exact Or.inr ⟨(e t).property, u.property⟩

lemma hp_terminal_other {s : State M (Q.incidence e)} {a b : V} (ha : a ∈ T)
    (he : hpEdge (Q := Q) (e := e) s a b) : b ∈ Q.left := by
  rcases hp_origin he with hh | hh
  · exact hh.2
  · exact ((Q.left_out hh.2).1 ha).elim

lemma bridge_origin (h : LocalData R J T D N d gamma g k) (z : L.JointOutcome)
    (hz : 0 < (L.jointLaw h).weight z) {a b : V}
    (he : ever (fun p => s(a,b) ∈ alphabetEdges (R \ J) p) z.2) :
    ((a ∈ T ∧ b ∈ Q.right) ∨ (b ∈ T ∧ a ∈ Q.right)) ∨ (a ∈ Q.right ∧ b ∈ Q.right) := by
  obtain ⟨i, hi⟩ := he
  have hg := L.good h ⟨z,hz⟩
  let S := Q.closingSlots e z.1.val.1 (L.order z.1)
  rcases (hg.paths i i.isLt).origin _ hi with ⟨u, hu, he⟩ | ⟨u, hu, he⟩ | ⟨u, hu, v, hv, _, he⟩
  · rcases Sym2.eq_iff.mp he with hh | hh
    · exact Or.inl (Or.inl ⟨hh.1 ▸ S.left_mem i, hh.2 ▸ hu⟩)
    · exact Or.inl (Or.inr ⟨hh.2 ▸ S.left_mem i, hh.1 ▸ hu⟩)
  · rcases Sym2.eq_iff.mp he with hh | hh
    · exact Or.inl (Or.inl ⟨hh.1 ▸ S.right_mem i, hh.2 ▸ hu⟩)
    · exact Or.inl (Or.inr ⟨hh.2 ▸ S.right_mem i, hh.1 ▸ hu⟩)
  · rcases Sym2.eq_iff.mp he with hh | hh
    · exact Or.inr ⟨hh.1 ▸ hu, hh.2 ▸ hv⟩
    · exact Or.inr ⟨hh.1 ▸ hv, hh.2 ▸ hu⟩

lemma bridge_terminal_other (h : LocalData R J T D N d gamma g k) (z : L.JointOutcome)
    (hz : 0 < (L.jointLaw h).weight z) {a b : V} (ha : a ∈ T)
    (he : ever (fun p => s(a,b) ∈ alphabetEdges (R \ J) p) z.2) : b ∈ Q.right := by
  rcases L.bridge_origin h z hz he with (hh | hh) | hh
  · exact hh.2
  · exact ((Q.right_out hh.2).1 ha).elim
  · exact ((Q.right_out hh.1).1 ha).elim

lemma hp_spoke_iff (s : State M (Q.incidence e)) (t : E) (u : Vertex Q.left) :
    hpEdge (Q := Q) (e := e) s (e t) u ↔ t ∈ s.val u := by
  constructor
  · rintro ⟨t', u', ht, he⟩
    rcases Sym2.eq_iff.mp he with hh | hh
    · have htt : t = t' := e.injective (Subtype.ext hh.1)
      have huu : u = u' := Subtype.ext hh.2
      simpa only [htt, huu] using ht
    · exact ((Q.left_out u'.property).1 (hh.1 ▸ (e t).property)).elim
  · exact fun ht => ⟨t, u, ht, rfl⟩

lemma hp_probability {a b : V} (ha : a ∈ T) (hb : b ∈ Q.left) :
    L.law.prob (fun q => hpEdge (Q := Q) (e := e) q.1 a b) ≤ 16 / (R.degree a : ℝ) := by
  let t : E := e.symm ⟨a,ha⟩
  let u : Vertex Q.left := ⟨b,hb⟩
  have ht : (e t).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)
  have hh := L.spoke t u
  rw [← ht]
  apply (prob_mono L.law (fun q he => (hp_spoke_iff q.1 t u).mp he)).trans
  exact hh

lemma joint_hp (h : LocalData R J T D N d gamma g k) (a b : V) :
    (L.jointLaw h).prob (fun z => hpEdge (Q := Q) (e := e) z.1.val.1 a b) =
      L.law.prob (fun q => hpEdge (Q := Q) (e := e) q.1 a b) := by
  rw [jointLaw, sigmaJoint_fst (supportLaw L.law) (L.history h)
    (fun q => hpEdge (Q := Q) (e := e) q.val.1 a b)]
  exact supportLaw_prob L.law (fun q => hpEdge (Q := Q) (e := e) q.1 a b)

/-- The endpoint price is a MAXIMUM over disjoint reservoir palettes. -/
theorem terminal_tariff (h : LocalData R J T D N d gamma g k) {a b : V} (ha : a ∈ T) :
    (L.jointLaw h).prob (fun z => L.newEdge z a b) ≤ 32 / (R.degree a : ℝ) := by
  by_cases hb₁ : b ∈ Q.left
  · calc
      _ ≤ (L.jointLaw h).prob (fun z => hpEdge (Q := Q) (e := e) z.1.val.1 a b) := by
        apply prob_mono_support
        intro z hz he
        rcases he with he | he
        · exact he
        · exact (Q.left_right hb₁ (L.bridge_terminal_other h z hz ha he)).elim
      _ = _ := L.joint_hp h a b
      _ ≤ 16 / (R.degree a : ℝ) := L.hp_probability ha hb₁
      _ ≤ 32 / (R.degree a : ℝ) := div_le_div_of_nonneg_right (by norm_num) (h.degree_pos a).le
  · by_cases hb₂ : b ∈ Q.right
    · calc
        _ ≤ (L.jointLaw h).prob (fun z => ever (fun p => s(a,b) ∈ alphabetEdges (R \ J) p) z.2) := by
          apply prob_mono_support
          intro z _ he
          exact he.elim (fun hp => (hb₁ (hp_terminal_other ha hp)).elim) id
        _ ≤ 32 / (R.degree a : ℝ) := by
          apply sigmaJoint_prob_le (supportLaw L.law) (L.history h)
          intro q _
          exact spoke_tariff (Q.bulkData h) (Q.closingSlots e q.val.1 (L.order q))
            (L.count_le q) ha hb₂
    · have hz : (L.jointLaw h).prob (fun z => L.newEdge z a b) = 0 := by
        apply Distribution.prob_eq_zero_of_support
        intro z hz he
        exact he.elim (fun hp => hb₁ (hp_terminal_other ha hp))
          (fun hp => hb₂ (L.bridge_terminal_other h z hz ha hp))
      rw [hz]
      exact div_nonneg (by norm_num) (h.degree_pos a).le

/-- The SAME HP law's supported count pays the bulk bill before averaging. -/
theorem nonterminal_tariff (h : LocalData R J T D N d gamma g k) {a b : V}
    (ha : a ∉ T) (hb : b ∉ T) :
    (L.jointLaw h).prob (fun z => L.newEdge z a b) ≤
      (k : ℝ) * (512 * (ell N g d : ℝ) / d ^ 2) := by
  have hHP (s : State M (Q.incidence e)) : ¬hpEdge (Q := Q) (e := e) s a b := by
    intro he
    exact (hp_origin he).elim (fun hh => ha hh.1) (fun hh => hb hh.1)
  by_cases hU : a ∈ Q.right ∧ b ∈ Q.right
  · calc
      _ ≤ (L.jointLaw h).prob (fun z => ever (fun p => s(a,b) ∈ alphabetEdges (R \ J) p) z.2) := by
        exact prob_mono _ fun z he => he.elim (fun hp => (hHP _ hp).elim) id
      _ ≤ _ := by
        apply sigmaJoint_prob_le (supportLaw L.law) (L.history h)
        intro q _
        apply (bulk_tariff (Q.bulkData h) (Q.closingSlots e q.val.1 (L.order q))
          (L.count_le q) hU.1 hU.2).trans
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.count_le q) (by positivity)
  · have hz : (L.jointLaw h).prob (fun z => L.newEdge z a b) = 0 := by
      apply Distribution.prob_eq_zero_of_support
      intro z hz he
      rcases he with he | he
      · exact hHP _ he
      · rcases L.bridge_origin h z hz he with (hh | hh) | hh
        · exact ha hh.1
        · exact hb hh.1
        · exact hU hh
    rw [hz]
    positivity

/-- Exact audited 32-endpoint + 512*k*ell/d² envelope, unconditioned on HP. -/
theorem edge_marginal (h : LocalData R J T D N d gamma g k) (a b : V) :
    (L.jointLaw h).prob (fun z => (L.connectorGraph z).Adj a b) ≤ edgeRate R T N d g k a b := by
  change (L.jointLaw h).prob (fun z => L.newEdge z a b) ≤ _
  have hbulk : 0 ≤ 512 * (k : ℝ) * ell N g d / d ^ 2 := by positivity
  have hpoint (v : V) : 0 ≤ (if v ∈ T then 1 / (R.degree v : ℝ) else 0) := by positivity
  by_cases ha : a ∈ T
  · apply (L.terminal_tariff h ha).trans
    unfold edgeRate StarWindowSweep.endpointTariff
    rw [if_pos ha]
    calc
      32 / (R.degree a : ℝ) = 32 * (1 / (R.degree a : ℝ)) := by ring
      _ ≤ _ := by nlinarith [hpoint b]
  · by_cases hb : b ∈ T
    · have he : (fun z => L.newEdge z a b) = (fun z => L.newEdge z b a) :=
        funext fun z => propext (L.newEdge_symm z a b)
      rw [he]
      apply (L.terminal_tariff h hb).trans
      unfold edgeRate StarWindowSweep.endpointTariff
      rw [if_neg ha, if_pos hb]
      calc
        32 / (R.degree b : ℝ) = 32 * (0 + 1 / (R.degree b : ℝ)) := by ring
        _ ≤ _ := le_add_of_nonneg_right hbulk
    · apply (L.nonterminal_tariff h ha hb).trans_eq
      simp only [edgeRate, StarWindowSweep.endpointTariff, if_neg ha, if_neg hb,
        add_zero, mul_zero, zero_add]
      ring

/-- Dropping zero atoms for physical witnesses changes no edge marginal. -/
theorem physical_marginal (h : LocalData R J T D N d gamma g k) (a b : V) :
    (L.physicalLaw h).prob (fun z => (L.connectorGraph z.val).Adj a b) ≤ edgeRate R T N d g k a b := by
  rw [physicalLaw, supportLaw_prob (L.jointLaw h) (fun z => (L.connectorGraph z).Adj a b)]
  exact L.edge_marginal h a b

end HPLaw
end StarWindowRouting
