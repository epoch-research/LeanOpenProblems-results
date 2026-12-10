import Submission.Proof.VelocityReflectPole
import Submission.Proof.VelocityReflectQuadratic
import Submission.Proof.VelocityReflectCircle

/-! # A fixed, low-degree exclusion menu for one wall component

Once chosen, the parameters of `Test` are numerical constants. The ambient
relation need not quantify over functions, or even test divisibility.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Polynomial Finset
open scoped ComplexConjugate Classical

inductive Test where
  | none
  | poles (b : ℂ) (opposite : Finset ℂ)
  | rigid (A B E : ℂ)

def Test.width : Test → ℕ
  | .poles _ bs => bs.card
  | _ => 0

def Test.Bad : Test → ℂ → ℂ → Prop
  | .none, _, _ => False
  | .poles b bs, s, _ => s = b ∨ ∃ b' ∈ bs, PoleCircle b b' s
  | .rigid A B E, s, a => RigidTest A B E s a

/-- The menu is chosen once for the whole continuum of site jets. -/
theorem exists_test {G : Plane} {D : ℕ} (hp : 0 < G.natDegree) (hb : Bounded D G) :
    ∃ e : Test, e.width ≤ D ∧ ∀ s a, Full G s a → e.Bad s a := by
  let F := mean G
  by_cases hd : F.denom.natDegree = 0
  · have hq := eq_one_of_monic_natDegree_zero F.monic_denom hd
    have he : F = inc F.num := by simpa [hq] using F.num_div_denom.symm
    by_cases hn : F.num.natDegree ≤ 2
    · refine ⟨.rigid (F.num.coeff 2) (F.num.coeff 1) (F.num.coeff 0), Nat.zero_le _, ?_⟩
      intro s a hf
      have h : MeanLaw F s a := hf.meanLaw hp
      rw [he, quad_of_degree hn] at h
      exact h.rigid
    · refine ⟨.none, Nat.zero_le _, ?_⟩
      intro s a hf
      have h : MeanLaw F s a := hf.meanLaw hp
      rw [he] at h; exact hn h.polynomial_degree
  · obtain ⟨b,hb₀⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
    let q := F.denom.map cj
    refine ⟨.poles b q.roots.toFinset, q.roots.toFinset_card_le.trans (q.card_roots'.trans ?_), ?_⟩
    · exact natDegree_map_le.trans (mean_degrees hp hb).2
    · intro s a hf
      rcases (hf.meanLaw hp).pole hb₀ with he | ⟨u,hu,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨u, hu, congrArg Complex.re he⟩

/-- Point, pole-circle and infinitesimal rigid-field exclusions at a static
table. One nominated mark per distinct site; the bound counts sites. -/
theorem Test.card_bad (e : Test) {P S : Finset ℂ} {vel : ℂ → ℂ}
    (h : Witnessed P S) (hx : Expands vel S) :
    (S.filter (fun s ↦ e.Bad s (vel s))).card ≤ 1 + e.width * (P.card * 2) := by
  cases e with
  | none =>
    rw [filter_false_of_mem (p := fun s ↦ Test.none.Bad s (vel s)) (fun _ _ ↦ id)]
    simp
  | rigid A B E =>
    exact (card_le_card (t := S.filter fun s ↦ RigidTest A B E s (vel s))
      (fun s hs ↦ mem_filter.mpr (mem_filter.mp hs))).trans
        ((rigid_card hx A B E).trans (Nat.le_add_right ..))
  | poles b bs =>
    let W (b' : ℂ) := S.filter (PoleCircle b b')
    have hs : S.filter (fun s ↦ (Test.poles b bs).Bad s (vel s)) ⊆ {b} ∪ bs.biUnion W := by
      intro s hs
      obtain ⟨hs,hb⟩ := mem_filter.mp hs
      rcases hb with rfl | ⟨b',hb',he⟩
      · simp
      · exact mem_union_right _ (mem_biUnion.mpr ⟨b',hb',mem_filter.mpr ⟨hs,he⟩⟩)
    exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add (by simp)
      (card_biUnion_le_card_mul _ _ _ fun b' _ ↦ poleCircle_card h b b')))

end
end Audit104.VelocityReflect
