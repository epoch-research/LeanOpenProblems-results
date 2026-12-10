import Submission.HeavyBookCount713

/-! The auxiliary graph and bad ordered-pair mass. Only the host graph changes
under deletions; the auxiliary graph stays fixed. -/
namespace HeavyTag713
open SimpleGraph Finset Core
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Real *absolute* threshold (typically `η√n`), distinct physical vertices only. -/
noncomputable def gamma (G : SimpleGraph V) (t : ℝ) : SimpleGraph V where
  Adj x z := x ≠ z ∧ t ≤ (cn G x z : ℝ)
  symm := ⟨fun x z h => ⟨h.1.symm, (cn_symm G x z) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem gamma_adj (G : SimpleGraph V) (t : ℝ) (x z : V) :
    (gamma G t).Adj x z ↔ x ≠ z ∧ t ≤ (cn G x z : ℝ) := Iff.rfl

/-- The sum of the codegrees at the Γ-neighbors of one label already suffices
for bounded degree. In particular, there is no bipartite-tester premise. -/
theorem gamma_degree_budget (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M)
    {t : ℝ} (ht : (bookCut M : ℝ) ≤ t) (x : V) :
    t * ((gamma G t).degree x : ℝ) ≤ M * (G.degree x : ℝ) := by
  classical
  have r := highRow_le G M hf x
  have rn : (∑ z, if x ≠ z ∧ bookCut M ≤ cn G x z then (cn G x z : ℝ) else 0) ≤ (M : ℝ)*(G.degree x : ℝ) := by
    exact_mod_cast r
  calc
    _ = ∑ z, t * (bit ((gamma G t).Adj x z) : ℝ) := by
      rw [← mul_sum,← Nat.cast_sum,bit_degree]
    _ ≤ ∑ z, if x ≠ z ∧ bookCut M ≤ cn G x z then (cn G x z : ℝ) else 0 := by
      apply sum_le_sum; intro z _
      by_cases h : (gamma G t).Adj x z
      · have hh := (gamma_adj ..).mp h
        have hc : bookCut M ≤ cn G x z := by exact_mod_cast ht.trans hh.2
        simpa only [bit,if_pos h,Nat.cast_one,mul_one,if_pos (And.intro hh.1 hc)] using hh.2
      · simp only [bit,if_neg h,Nat.cast_zero,mul_zero]; split <;> positivity
    _ ≤ _ := rn

theorem gamma_degree_le_ceil (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M)
    {K η q : ℝ} (hη : 0 < η) (hq : 0 < q) (ht : (bookCut M : ℝ) ≤ η*q)
    (hΔ : ∀ x, (G.degree x : ℝ) ≤ K*q) (x : V) :
    (gamma G (η*q)).degree x ≤ ⌈(M : ℝ)*K/η⌉₊ := by
  have b := (gamma_degree_budget G M hf ht x).trans (mul_le_mul_of_nonneg_left (hΔ x) (Nat.cast_nonneg M))
  have c : (((gamma G (η*q)).degree x : ℕ) : ℝ) * η ≤ M*K :=
    (mul_le_mul_iff_of_pos_right hq).mp (by convert b using 1 <;> ring)
  have d := (le_div_iff₀ hη).2 c
  exact_mod_cast d.trans (Nat.le_ceil _)

/-- The actual, full set of common neighbors, not a quotient join. -/
noncomputable def joinSet (G : SimpleGraph V) (x z : V) := G.neighborFinset x ∩ G.neighborFinset z

@[simp] theorem mem_joinSet {G : SimpleGraph V} {x z r : V} : r ∈ joinSet G x z ↔ G.Adj x r ∧ G.Adj z r := by
  simp [joinSet]

@[simp] theorem card_joinSet (G : SimpleGraph V) (x z : V) : (joinSet G x z).card = cn G x z := rfl

/-- Failure is a property of an ordered distinct pair in the given host and fixed Γ. -/
def Failed (G Γ : SimpleGraph V) (x z : V) : Prop := x ≠ z ∧ ¬ Γ.IsClique (joinSet G x z : Set V)

/-- Each failed ordered pair carries its full codegree. -/
noncomputable def failedWeight (G Γ : SimpleGraph V) : ℕ :=
  ∑ x, ∑ z, if Failed G Γ x z then cn G x z else 0

/-- Raw finite-index form, using the host type's concrete decidable equality. -/
theorem failedWeight_eq_raw_fin {n : ℕ} (G Γ : SimpleGraph (Fin n)) :
    failedWeight G Γ = ∑ x, ∑ z, if x ≠ z ∧ ¬ Γ.IsClique (↑(G.neighborFinset x ∩ G.neighborFinset z) : Set (Fin n))
      then cn G x z else 0 := by
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _
  have hj : joinSet G x z = G.neighborFinset x ∩ G.neighborFinset z := by ext; simp
  have hb : Failed G Γ x z ↔ x ≠ z ∧ ¬ Γ.IsClique (↑(G.neighborFinset x ∩ G.neighborFinset z) : Set (Fin n)) := by
    rw [Failed,hj]
  by_cases b : Failed G Γ x z
  · rw [if_pos b,if_pos (hb.mp b)]
  · rw [if_neg b,if_neg (b ∘ hb.mpr)]

theorem joinSet_mono {I G : SimpleGraph V} (h : I ≤ G) (x z : V) : joinSet I x z ⊆ joinSet G x z := by
  intro r hr; obtain ⟨hx,hz⟩ := mem_joinSet.mp hr; exact mem_joinSet.mpr ⟨h hx,h hz⟩

theorem cn_mono_of_le {I G : SimpleGraph V} (h : I ≤ G) (x z : V) : cn I x z ≤ cn G x z :=
  card_le_card (joinSet_mono h x z)

theorem Failed.of_le {I G Γ : SimpleGraph V} {x z : V} (h : I ≤ G) (hb : Failed I Γ x z) : Failed G Γ x z :=
  ⟨hb.1,fun hc => hb.2 (fun _ hi _ hj hn => hc (joinSet_mono h x z hi) (joinSet_mono h x z hj) hn)⟩

/-- The same Γ and the same global error bound work in every spanning subgraph. -/
theorem failedWeight_mono {I G : SimpleGraph V} (h : I ≤ G) (Γ : SimpleGraph V) : failedWeight I Γ ≤ failedWeight G Γ := by
  apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
  by_cases hb : Failed I Γ x z
  · simpa only [if_pos hb,if_pos (hb.of_le h)] using cn_mono_of_le h x z
  · simp [hb]

end HeavyTag713
