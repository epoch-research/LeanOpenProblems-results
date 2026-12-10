import Submission.NearMean

/-! Pair form of the independent near mean, for use with ordered edge pools. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable {S : Ladder P a r F c pad} {A : Geom.Layout} {lag : ℕ}

/-- In particular take `E := A.edges s t n` and `hE := fun z ↦ A.mem_edges`.
`repCount` is the genuine antidiagonal cardinality, not a cyclic count. -/
theorem repCount_eq_card {s t n : ℕ} (E : Finset (ℕ × ℕ))
    (hE : ∀ z, z ∈ E ↔ z.1+z.2=n ∧ A.stage z.1=s ∧ A.stage z.2=t ∧ A.liveAt s z.1 ∧ A.liveAt t z.2) :
    repCount A s t n = E.card := by
  apply card_bij (fun x _ ↦ (x,n-x))
  · exact fun x hx ↦ (hE _).2 (pair_mem_reps_iff.mp ⟨hx,rfl⟩)
  · exact fun _ _ _ _ e ↦ (Prod.mk.inj e).1
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,he⟩ := pair_mem_reps_iff.mpr ((hE _).1 h)
    exact ⟨x,hx,Prod.ext rfl he.symm⟩

open Classical in
/-- The entire near pool, on the actual ordered antidiagonal. -/
def nearEdges (A : Geom.Layout) (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun z ↦ Adj (A.stage z.1) (A.stage z.2) ∧ A.live z.1 ∧ A.live z.2

@[simp] lemma mem_nearEdges {n : ℕ} {z : ℕ × ℕ} : z ∈ nearEdges A n ↔
    z.1+z.2=n ∧ Adj (A.stage z.1) (A.stage z.2) ∧ A.live z.1 ∧ A.live z.2 := by
  classical simp [nearEdges]

/-- No multiplicity convention is implicit: an edge and its reversal are
distinct when their natural first endpoints differ, even with the same keys. -/
theorem independentNear_eq_edges (S : Ladder P a r F c pad) (lag : ℕ) (A : Geom.Layout) (n : ℕ) :
    independentNear S lag A n = ∑ z ∈ nearEdges A n,
      (S.keyProb lag A (A.key z.1):ℝ)*S.keyProb lag A (A.key z.2) := by
  classical
  unfold independentNear
  apply sum_bij (fun x _ ↦ (x,n-x))
  · intro x hx; obtain ⟨h,hg⟩ := mem_filter.mp hx; obtain ⟨hn,ha⟩ := mem_nearSites.mp h
    exact mem_nearEdges.mpr ⟨by dsimp; omega,ha,hg⟩
  · exact fun _ _ _ _ e ↦ (Prod.mk.inj e).1
  · rintro ⟨x,y⟩ hz; obtain ⟨hn,hadj,hl,hr⟩ := mem_nearEdges.mp hz
    change x+y=n at hn; have he : n-x=y := by omega
    exact ⟨x,mem_filter.mpr ⟨mem_nearSites.mpr ⟨by omega,he ▸ hadj⟩,hl,he ▸ hr⟩,Prod.ext rfl he⟩
  · exact fun _ _ ↦ rfl

/-- The full ordered near-edge product mean, normalized by `log n`, tends to one. -/
theorem tendsto_ordered_near (H : S.Aligned lag A) (hd : 2 ≤ lag) (hraw : FullFlat S A) :
    Tendsto (fun n : ℕ ↦ (∑ z ∈ nearEdges A n,
      (S.keyProb lag A (A.key z.1):ℝ)*S.keyProb lag A (A.key z.2)) / Real.log n) atTop (𝓝 1) := by
  simpa only [← independentNear_eq_edges] using tendsto_independentNear H hd hraw

end Erdos66.NearMean
