import Submission.Proof66.Work66.Demands
import Submission.Proof66.Work66.LayoutLaw

/-! The pair representation requests on a digit layout. Stage and eligibility filters are
supplied through `T`; the early-stage index can vary across its members. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout
open E66 Erdos66 Finset
open scoped E66 BigOperators
noncomputable section

def pairDemandsAt (L : Layout) (T : Finset (ℕ × ℕ)) (st : (q : T) → ℕ × ℕ) :
    Demands (ℕ × ℕ) (fun z ↦ L.State z.1) T where
  l q := ((st q).1, L.cell (st q).1 q.val.1)
  r q := ((st q).2, L.cell (st q).2 q.val.2)
  a q := L.want (st q).1 q.val.1
  b q := L.want (st q).2 q.val.2

abbrev pairDemands (L : Layout) (T : Finset (ℕ × ℕ)) (i j : ℕ) :=
  L.pairDemandsAt T fun _ ↦ (i,j)

lemma pairDemands_disjoint_of_stages (L : Layout) (T : Finset (ℕ × ℕ)) (st : (q : T) → ℕ × ℕ)
    (h : ∀ u v, (st u).1 ≠ (st v).2) :
    Disjoint (L.pairDemandsAt T st).rows (L.pairDemandsAt T st).cols := by
  classical
  apply Finset.disjoint_left.2
  intro k hk hk'
  rcases Finset.mem_image.1 hk with ⟨u, _, rfl⟩
  rcases Finset.mem_image.1 hk' with ⟨v, _, hv⟩
  exact h u v (congrArg Prod.fst hv).symm

lemma pairDemands_disjoint (L : Layout) (T : Finset (ℕ × ℕ)) {i j : ℕ} (h : i ≠ j) :
    Disjoint (L.pairDemands T i j).rows (L.pairDemands T i j).cols :=
  L.pairDemands_disjoint_of_stages T _ (fun _ _ ↦ h)

private lemma subSum (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) : (∑ q : T, f (q:ℕ×ℕ)) = ∑ q ∈ T, f q :=
  (Finset.sum_subtype (F := (inferInstance : Fintype T)) T (fun _ ↦ Iff.rfl) f).symm

lemma pairDemands_count (L : Layout) (T : Finset (ℕ × ℕ)) (i j : ℕ) (ω : L.Sample) :
    (L.pairDemands T i j).count ω = ∑ q ∈ T, L.hit i q.1 ω * L.hit j q.2 ω := by
  classical
  rw [Demands.count, ← subSum T]
  apply Finset.sum_congr rfl
  intro q _
  change stateHit (some (L.want i q.val.1)) (ω (i, L.cell i q.val.1)) * stateHit (some (L.want j q.val.2)) (ω (j, L.cell j q.val.2)) = _
  simp only [stateHit, hit, stateBit]
  split_ifs <;> simp_all

lemma pairDemands_mean (L : Layout) (T : Finset (ℕ × ℕ)) (i j : ℕ) (θ : ℕ × ℕ → ℝ) :
    (L.pairDemands T i j).mean θ = ∑ q ∈ T, θ (i, L.cell i q.1) * θ (j, L.cell j q.2) := by
  classical
  rw [Demands.mean, Finset.sum_subtype T (fun _ ↦ Iff.rfl)]
  rfl

open scoped Classical in
private theorem siteHit_stage (L : Layout) (i h g : ℕ) (z : L.State i) (v : Option (L.State i)) :
    siteHit (X := fun c : ℕ × ℕ ↦ Option (L.State c.1)) (i,h) (some z) (i,g) v =
      if h = g ∧ some z = v then 1 else 0 := by
  classical
  by_cases e : h = g
  · subst g
    by_cases hz : some z = v
    · subst v; simp [stateHit]
    · simp [stateHit, hz, Ne.symm hz]
  · have he : (i,h) ≠ (i,g) := fun he ↦ e (congrArg Prod.snd he)
    simp [e]

open scoped Classical in
lemma pairDemands_rowCount (L : Layout) (T : Finset (ℕ × ℕ)) (i j h : ℕ) (u : Option (L.State i))
    (ω : L.Sample) : (L.pairDemands T i j).rowCount (i,h) u ω =
      ((T.filter (fun q ↦ L.cell i q.1 = h ∧ some (L.want i q.1) = u ∧
        ω (j, L.cell j q.2) = some (L.want j q.2))).card : ℝ) := by
  classical
  rw [Demands.rowCount, Finset.card_filter]
  push_cast
  rw [← subSum T]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [pairDemands, pairDemandsAt]
  rw [siteHit_stage L i (L.cell i q.val.1) h (L.want i q.val.1) u]
  simp only [stateHit]
  split_ifs <;> simp_all

open scoped Classical in
lemma pairDemands_colWeight (L : Layout) (T : Finset (ℕ × ℕ)) (i j g : ℕ)
    (v : Option (L.State j)) (θ : ℕ × ℕ → ℝ) :
    (L.pairDemands T i j).colWeight θ (j,g) v =
      ∑ q ∈ T with L.cell j q.2 = g ∧ some (L.want j q.2) = v, θ (i, L.cell i q.1) := by
  classical
  rw [Demands.colWeight, Finset.sum_filter, ← subSum T]
  apply Finset.sum_congr rfl
  intro q _
  simp only [pairDemands, pairDemandsAt]
  rw [siteHit_stage L j (L.cell j q.val.2) g (L.want j q.val.2) v]
  simp only [mul_ite, mul_one, mul_zero]
end
end E66.Layout
