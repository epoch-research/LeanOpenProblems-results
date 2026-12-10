import Submission.D713PackExtractDeck

/-! Ordered-edge volume, and hereditary budgets on reindexed induced subgraphs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Extract
open Finset Function SimpleGraph D713.Route
open scoped Classical
noncomputable section

variable {V W : Type*}

def volume [Fintype V] (G : SimpleGraph V) : ℝ := cut G univ univ

theorem volume_eq [Fintype V] (G : SimpleGraph V) : volume G = 2*(G.edgeFinset.card:ℝ) := by
  rw [volume,cut_univ_eq]; push_cast; rfl

theorem score_eq {n : ℕ} (G : SimpleGraph (Fin n)) : score G = G.edgeFinset.card / scale n := by
  simp only [score,Fintype.card_fin,pow_scale]

def Budget {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℝ) : Prop :=
  ∀ s t : Finset (Fin n), (cut G s t:ℝ) ≤ M*scale (s ∪ t).card

theorem cut_image (G : SimpleGraph V) (f : W → V) (inj : Injective f) (s t : Finset W) :
    cut G (s.image f) (t.image f) = cut (G.comap f) s t := by
  classical
  have rows (x : W) : row G (t.image f) (f x) = (row (G.comap f) t x).image f := by
    ext y; simp only [row,mem_filter,mem_image,comap_adj]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,h⟩; exact ⟨j,⟨hj,h⟩,rfl⟩
    · rintro ⟨j,⟨hj,h⟩,rfl⟩; exact ⟨⟨j,hj,rfl⟩,h⟩
  rw [cut,sum_image (fun _ _ _ _ h ↦ inj h),cut]
  exact sum_congr rfl fun x _ ↦ (congrArg card (rows x)).trans (card_image_of_injective _ inj)

/-- Realize the diagonal cut of any set as the volume of an ordinary graph on
`Fin s.card`. Its inclusion preserves all the forbidden-copy information. -/
theorem reindex (G : SimpleGraph V) (s : Finset V) :
    ∃ K : SimpleGraph (Fin s.card), K ⊑ G ∧ volume K = (cut G s s:ℝ) := by
  let e := s.equivFinOfCardEq (rfl : s.card = s.card)
  let f (i : Fin s.card) := (e.symm i).val
  have inj : Injective f := Subtype.val_injective.comp e.symm.injective
  have im : univ.image f = s := by
    ext x; constructor
    · rintro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (e.symm i).property
    · intro hx; exact mem_image.mpr ⟨e ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply _)⟩
  refine ⟨G.comap f,⟨⟨⟨f,fun h ↦ h⟩,inj⟩⟩,?_⟩
  have h := cut_image G f inj univ univ
  rw [im] at h; exact congrArg Nat.cast h.symm

/-- It suffices to bound smaller hosts and the current diagonal; the latter
is only used for rectangular cuts whose shores cover the entire order. -/
theorem budget_of_proper {n : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph W} (free : H.Free G)
    {M : ℝ} (here : volume G ≤ M*scale n)
    (small : ∀ m < n, ∀ K : SimpleGraph (Fin m), H.Free K → volume K ≤ M*scale m) : Budget G M := by
  intro s t
  let u := s ∪ t
  have hu : u.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rcases hu.lt_or_eq with h|h
  · obtain ⟨K,sub,eqn⟩ := reindex G u
    have bound := small _ h K (fun e ↦ free (e.trans sub))
    rw [eqn] at bound
    exact (show (cut G s t:ℝ) ≤ cut G u u by exact_mod_cast cut_mono G subset_union_left subset_union_right).trans bound
  · change (cut G s t:ℝ) ≤ M*scale u.card; rw [h]
    exact (show (cut G s t:ℝ) ≤ volume G by unfold volume; exact_mod_cast cut_mono G (subset_univ s) (subset_univ t)).trans here

theorem trivial_volume {n : ℕ} (G : SimpleGraph (Fin n)) : volume G ≤ n*scale n := by
  have h : cut G univ univ ≤ n*n := calc
    _ ≤ ∑ _x : Fin n, n := sum_le_sum fun x _ ↦ (card_le_univ (row G univ x)).trans_eq (Fintype.card_fin _)
    _ = _ := by simp
  have h' : volume G ≤ (n:ℝ)*n := by unfold volume; exact_mod_cast h
  rcases n.eq_zero_or_pos with rfl|hp
  · simpa [scale] using h'
  · have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hp)
    exact h'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hr) (by positivity))

end
end D713.Pack.Extract
