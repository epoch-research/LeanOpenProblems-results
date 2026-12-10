import Submission.TrimLD

/-! Explicit union bounds in a sparse selected key graph. Use a root scale `X`
such that `X^q` dominates the union target and degrees are at most `X⁻³`.
This formulation uses integer powers only. -/
namespace Erdos66.SparseGraph.SelLaw
open Finset
open scoped BigOperators
variable {V ι Ω : Type*} [DecidableEq V] [DecidableEq ι] (P : SelLaw V Ω)

/-- The edge supports of a linear hypergraph intersect in at most one vertex. -/
def Linear (E : Finset ι) (vars : ι → Finset V) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (vars e ∩ vars f).card ≤ 1

/-- Vertex neighbor cost in a support hypergraph: this is the sum of the
weights of each adjacent support with this vertex removed. For simple pairs
it adds the probabilities of all possible neighboring vertices. -/
def neighbor (E : Finset ι) (vars : ι → Finset V) (v : V) : ℝ :=
  ∑ e ∈ incident E vars v, P.mass (vars e \ {v})

omit [DecidableEq ι] in
lemma neighbor_nonneg (E : Finset ι) (vars : ι → Finset V) (v : V) : 0 ≤ P.neighbor E vars v :=
  sum_nonneg (fun _ _ => P.mass_nonneg _)

/-- A vertex of degree at most one may be entirely ignored. -/
def DegreeBound (E : Finset ι) (vars : ι → Finset V) (δ : ℝ) : Prop :=
  ∀ v, (incident E vars v).card ≤ 1 ∨ P.neighbor E vars v ≤ δ

lemma wedge_le_of_degree (E : Finset ι) (vars : ι → Finset V) (b : ℕ) {δ : ℝ}
    (hb : ∀ e ∈ E, (vars e).card ≤ b) (hδ : 0 ≤ δ) (hlin : Linear E vars) (hdeg : P.DegreeBound E vars δ) :
    (∑ z ∈ Wedges E vars, P.mass (WVars vars z)) ≤ ((∑ e ∈ E, P.mass (vars e)) * b) * δ := by
  rw [mul_assoc]
  apply wedge_mass_le
  intro e he
  let row (v : V) (f : ι) : ℝ := if v ∈ vars f ∧ f ≠ e then P.mass (vars f \ {v}) else 0
  have hrow (v) (hv : v ∈ vars e) : ∑ f ∈ E, row v f ≤ δ := by
    have hev : e ∈ incident E vars v := mem_filter.mpr ⟨he,hv⟩
    rcases hdeg v with hs | hn
    · have h0 : ∑ f ∈ E, row v f = 0 := by
        apply sum_eq_zero
        intro f hf
        simp only [row, ite_eq_right_iff]
        rintro ⟨hfmem,hne⟩
        exact (hne (Finset.card_le_one.mp hs f (mem_filter.mpr ⟨hf,hfmem⟩) e hev)).elim
      simpa [h0] using hδ
    · apply le_trans _ hn
      unfold neighbor incident
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro f _
      dsimp [row]; split_ifs <;> aesop (add safe P.mass_nonneg)
  calc
    _ ≤ ∑ f ∈ E, ∑ v ∈ vars e, row v f := by
      apply Finset.sum_le_sum
      intro f hf
      split_ifs with h
      · obtain ⟨hne,hno⟩ := h
        obtain ⟨v,hve,hvf⟩ := Finset.not_disjoint_iff.mp hno
        have hu (x : V) (hxe : x ∈ vars e) (hxf : x ∈ vars f) : x = v :=
          Finset.card_le_one.mp (hlin e he f hf hne) x (mem_inter.mpr ⟨hxe,hxf⟩) v (mem_inter.mpr ⟨hve,hvf⟩)
        have heq : vars f \ vars e = vars f \ {v} := by
          ext x
          simp only [mem_sdiff, mem_singleton]; grind
        calc
          _ = row v f := by simp [row,hvf,hne.symm,heq]
          _ ≤ _ := Finset.single_le_sum (f := fun i => row i f) (fun i _ => by simp only [row]; split_ifs <;> first |exact P.mass_nonneg _|positivity) hve
      · exact Finset.sum_nonneg (fun v _ => by simp only [row]; split_ifs <;> first |exact P.mass_nonneg _|positivity)
    _ = ∑ v ∈ vars e, ∑ f ∈ E, row v f := Finset.sum_comm
    _ ≤ ∑ _v ∈ vars e, δ := Finset.sum_le_sum hrow
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb e he)) hδ

lemma noTrim_le_cost (E : Finset ι) (vars : ι → Finset V) (U : Finset V) (T k b : ℕ) {δ : ℝ}
    (hU : ∀ e ∈ E, vars e ⊆ U) (hb : ∀ e ∈ E, (vars e).card ≤ b)
    (hlin : Linear E vars) (hdeg : P.DegreeBound E vars δ) (hT : 1 ≤ T) (hδ : 0 ≤ δ) :
    P.prob (P.NoTrim E vars (2*b*k*T)) ≤ U.card * δ^(T+1) +
      ((∑ e ∈ E, P.mass (vars e)) * b * δ)^k := by
  classical
  apply le_trans (P.noTrim_le E vars U T k b hU hb (fun v _ => stars_of_linear E vars hlin v))
  apply add_le_add
  · calc _ ≤ ∑ _v ∈ U.filter (fun v => T < (incident E vars v).card), δ^(T+1) := by
           apply Finset.sum_le_sum
           intro v hv
           exact pow_le_pow_left₀ (P.neighbor_nonneg E vars v) ((hdeg v).resolve_left (by have := (mem_filter.mp hv).2; omega)) _
         _ ≤ _ := by
           simp only [Finset.sum_const, nsmul_eq_mul]
           gcongr
           exact Finset.filter_subset _ _
  · apply pow_le_pow_left₀ (sum_nonneg fun _ _ => P.mass_nonneg _) (P.wedge_le_of_degree E vars b hb hδ hlin hdeg)

/-- Explicit bound, taking the number of sampled vertices at most `X^q`, the
edge mass times max arity at most `X`, and neighbor activation at most `X⁻³`.
The exceptional probability is summable when `X^q ≥ n`. -/
theorem trim_small (E : Finset ι) (vars : ι → Finset V) (U : Finset V) (b q : ℕ) {X : ℝ}
    (hX : 1 ≤ X) (hq : 1 ≤ q)
    (hU : ∀ e ∈ E, vars e ⊆ U) (hb : ∀ e ∈ E, (vars e).card ≤ b)
    (hlin : Linear E vars) (hdeg : P.DegreeBound E vars ((X^3)⁻¹))
    (hsize : (U.card : ℝ) ≤ X^q) (hmean : (∑ e ∈ E, P.mass (vars e)) * b ≤ X) :
    P.prob (P.NoTrim E vars (2*b*q*q)) ≤ 2 / (X^q)^2 := by
  have hxpos : 0 < X := by linarith
  have hz : 0 ≤ (X^3)⁻¹ := by positivity
  have h1 : (U.card : ℝ) * ((X^3)⁻¹)^(q+1) ≤ ((X^q)^2)⁻¹ := by
    calc
      _ ≤ X^q * ((X^3)⁻¹)^q := by
        apply mul_le_mul hsize _ (by positivity) (by positivity)
        apply pow_le_pow_of_le_one hz _ (by omega)
        rw [inv_le_one₀ (by positivity : 0 < X^3)]; exact one_le_pow₀ hX
      _ = _ := by
        rw [inv_pow, pow_right_comm]
        field_simp
  have h2 : ((∑ e ∈ E, P.mass (vars e)) * b * (X^3)⁻¹)^q ≤ ((X^q)^2)⁻¹ := by
    calc
      _ ≤ (X * (X^3)⁻¹)^q := by
        apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (sum_nonneg fun _ _ => P.mass_nonneg _) (by positivity)) hz)
        exact mul_le_mul_of_nonneg_right hmean hz
      _ = _ := by
        rw [mul_pow, inv_pow, pow_right_comm]
        field_simp
  calc
    _ ≤ _ := P.noTrim_le_cost E vars U q q b hU hb hlin hdeg hq hz
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)

/-- Form the degree hypothesis from a deterministic bound on the number of
neighboring keys times an upper bound on their activation probabilities. -/
theorem degreeBound_of_card_mul (E : Finset ι) (vars : ι → Finset V)
    (θ : V → ℝ) (δ : ℝ)
    (hprob : ∀ v e, e ∈ incident E vars v → P.mass (vars e \ {v}) ≤ θ v)
    (hdegree : ∀ v, (incident E vars v).card ≤ 1 ∨ (incident E vars v).card * θ v ≤ δ) :
    P.DegreeBound E vars δ := by
  intro v
  refine (hdegree v).imp id (fun h => le_trans ?_ h)
  calc
    _ ≤ ∑ _ ∈ incident E vars v, θ v := sum_le_sum (hprob v)
    _ = _ := by simp

/-- In the far case the mass itself is tiny, so the matching tail can be
bounded by the factorial-free disjointness estimate. -/
theorem far_small (E : Finset ι) (vars : ι → Finset V) (U : Finset V) (b q : ℕ) {X : ℝ}
    (hX : 1 ≤ X) (hq : 1 ≤ q)
    (hU : ∀ e ∈ E, vars e ⊆ U) (hb : ∀ e ∈ E, (vars e).card ≤ b)
    (hlin : Linear E vars) (hdeg : P.DegreeBound E vars ((X^3)⁻¹))
    (hsize : (U.card : ℝ) ≤ X^q) (hmean : (∑ e ∈ E, P.mass (vars e)) * b ≤ X)
    (hfar : ∑ e ∈ E, P.mass (vars e) ≤ (X^2)⁻¹) :
    P.prob {ω | 2*b*q*q + q ≤ (P.chosen E vars ω).card} ≤ 3 / (X^q)^2 := by
  have hcov : {ω | 2*b*q*q+q ≤ (P.chosen E vars ω).card} ⊆ P.NoTrim E vars (2*b*q*q) ∪ P.Packs E vars q := by
    intro ω hh
    by_cases hx : ω ∈ P.NoTrim E vars (2*b*q*q)
    · exact Or.inl hx
    right
    obtain ⟨M,hMs,hd,hdel⟩ := not_not.mp hx
    have he0 := Finset.card_sdiff_add_card_eq_card hMs
    change 2*b*q*q+q ≤ _ at hh
    exact ⟨M,hMs.trans (Finset.filter_subset _ _),hd,
      fun e he => (mem_filter.mp (show e ∈ E.filter _ from hMs he)).2,by omega⟩
  apply le_trans (P.mono hcov) ((P.union _ _).trans _)
  have hcap := P.trim_small E vars U b q hX hq hU hb hlin hdeg hsize hmean
  have hpow := (P.prob_Packs_le E vars q).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => P.mass_nonneg _) hfar _)
  rw [inv_pow, pow_right_comm] at hpow
  exact (add_le_add hcap hpow).trans_eq (by ring)

end Erdos66.SparseGraph.SelLaw
