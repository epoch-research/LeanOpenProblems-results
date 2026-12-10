import Submission.CapFertileRobust
import Submission.CapFertileTailSelect

/-! Weighted robust tail. A cutoff on the *number of pairs* would not suffice:
we locate a dense relation inside a neighborhood by the weighted count itself. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

def frameWidth := Fintype.card ((Od ⊕ Fin 6) ⊕ Ev)

def tailRel (G : Graph n) (K : ℕ) (x y : Fin n) := K < code G x y ∧ RobustPair G x y

/-- Fill all even leaves from the rich center assigned to their group. Requiring the
same of the unconstrained free leaves is harmless since the cutoff can be arbitrary. -/
theorem copy_of_rich_rectangle (G : Graph n) (K : ℕ) (hK : graftSize ≤ K)
    (y : Od ↪ Fin n) (S : Finset (Fin n)) (c : Fin 6 ↪ Fin n)
    (hr : ∀ x ∈ S, ∀ j, tailRel G K x (y j)) (hc : ∀ j k, c j ≠ y k)
    (hm : ∀ j, frameWidth ≤ (S ∩ G.neighborFinset (c j)).card) : Nonempty (H.Copy G) := by
  classical
  have : Nonempty (Fin n) := ⟨c 0⟩
  let base := joinLabels y c (fun i j => Ne.symm (hc j i))
  let A (i : Ev) := S ∩ G.neighborFinset (c (starGroup i))
  obtain ⟨f,hb,hf⟩ := extend_with_fresh base A (fun i => hm (starGroup i))
  let x (i : Ev) := f (.inr i)
  have hxy (i j) : x i ≠ y j := by
    intro he; have he' := he.trans (hb (.inl j)).symm
    cases f.injective he'
  have hcx (j i) : c j ≠ x i := by
    intro he; have he' := (hb (.inr j)).trans he
    cases f.injective he'
  have hx : Function.Injective x := fun _ _ he => Sum.inr.inj (f.injective he)
  have hi : Function.Injective (rootPoint x y) := by
    intro p q he
    rcases split_position p with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases split_position q with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact congrArg Subtype.val (hx (by simpa using he))
    · exact (hxy i j (by simpa using he)).elim
    · exact (hxy j i (by simpa using he.symm)).elim
    · exact congrArg Subtype.val (y.injective (by simpa using he))
  let pos : Pos ↪ Fin n := ⟨rootPoint x y,hi⟩
  have cross (i : Ev) (j : Od) : tailRel G K (pos i.val) (pos j.val) := by
    change tailRel G K (rootPoint x y i.val) (rootPoint x y j.val)
    rw [root_even,root_odd]; exact hr _ (mem_inter.mp (hf i)).1 j
  apply nonempty_copy_of_robust pos c
  · intro j p; change c j ≠ rootPoint x y p
    rcases split_position p with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [root_even]; exact hcx j i
    · rw [root_odd]; exact hc j i
  · intro j p _; let i : Ev := ⟨starPos j p,even_star ..⟩
    change G.Adj (rootPoint x y i.val) (c j); rw [root_even,← group_star j p]
    exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hf i)).2).symm
  · intro z; exact hK.trans ((cross (bunchKey z).1 (bunchKey z).2).1.le.trans (pool_ge_code ..))
  · intro e; exact (cross (tieKey e).1 (tieKey e).2).2

/-- Completely finite weighted-embedding criterion. `B` is the required number of
robust ordered pairs inside one neighborhood and `s*d^#Od` is the common-source lower bound. -/
theorem copy_of_tail_weight (G : Graph n) (K : ℕ) (hK : graftSize ≤ K) (D B s d : ℝ)
    (hn : 0<n) (hB : 0<B) (hs : 0<s) (hd : 0<d) (hD : ∀ v, (G.degree v : ℝ) ≤ D)
    (hweight : n*B ≤ rootWeight G (tailRel G K)) (hden : 2*s*D ≤ B)
    (hmargin : d*D + Fintype.card Od ≤ s) (hK' : (6:ℝ) + Fintype.card Od ≤ K)
    (hgap : D*frameWidth ≤ ((K:ℝ)-(6+Fintype.card Od))*(s*d^Fintype.card Od)) : Nonempty (H.Copy G) := by
  classical
  obtain ⟨v,hv⟩ := dense_center_of_weight G (tailRel G K) B hn hweight
  let U := G.neighborFinset v
  have hU : U.Nonempty := by
    by_contra! he; change B ≤ ∑ p ∈ U, ∑ q ∈ U, _ at hv
    rw [he,sum_empty] at hv; exact hB.not_ge hv
  obtain ⟨y,S,hS,hr⟩ := dense_targets (J:=Od) U hU (tailRel G K) s d hs hd
    ((mul_le_mul_of_nonneg_left (hD v) (show 0 ≤ 2*s by positivity)).trans (hden.trans hv))
    ((add_le_add_left (mul_le_mul_of_nonneg_left (hD v) hd.le) _).trans hmargin)
  let j : Od := ⟨(0,1),by decide⟩
  let P := univ.image y
  have hP : size P = Fintype.card Od := by unfold size P; rw [card_image_of_injective _ y.injective,card_univ]
  have hSpos : 0<size S := (mul_pos hs (pow_pos hd _)).trans_le hS
  have hgap' : (G.degree (y j):ℝ)*frameWidth + ((6:ℝ)+size P)*size S ≤ K*size S := by
    have h₁ := mul_le_mul_of_nonneg_right (hD (y j)) (Nat.cast_nonneg (α:=ℝ) frameWidth)
    have h₂ := hgap.trans (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hK'))
    rw [hP]; linarith only [h₁,h₂]
  obtain ⟨c,hc⟩ := rich_centers_of_tail G S P (y j) 6 frameWidth K (fun z hz => (hr z hz j).1.le) hSpos hgap'
  exact copy_of_rich_rectangle G K hK y S c hr (fun i k he => (hc i).1 (he ▸ mem_image_of_mem _ (mem_univ k)))
    (fun i => (hc i).2)

/-- Choose the tail cutoff before the host order. All constants here are abstracted
from the actual position types, so no evaluation of the gigantic template order occurs. -/
private theorem tail_parameters (j m : ℕ) (δ b : ℝ) (hδ : 0<δ) (hb : 0<b) :
    ∃ K₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ K : ℕ, K₀ ≤ K → ∃ s d : ℝ, 0<s ∧ 0<d ∧
      2*s*(b*Real.sqrt n) ≤ δ*n ∧ d*(b*Real.sqrt n)+j ≤ s ∧
      (6:ℝ)+j ≤ K ∧ (b*Real.sqrt n)*m ≤ ((K:ℝ)-(6+j))*(s*d^j) := by
  let lam := δ/(2*b)
  have hlam : 0<lam := div_pos hδ (by positivity)
  let d := lam/(2*b)
  have hd : 0<d := div_pos hlam (by positivity)
  let α := lam*d^j
  have hα : 0<α := mul_pos hlam (pow_pos hd _)
  let k : ℝ := 6+j+b*m/α
  refine ⟨⌈k⌉₊,?_⟩
  filter_upwards [sqrt_eventually (lam/2) j (half_pos hlam),eventually_gt_atTop (0:ℕ)] with n hn hn0
  intro K hK; have hk : k ≤ K := (Nat.le_ceil k).trans (by exact_mod_cast hK)
  have hk' : (6:ℝ)+j ≤ K := (le_add_of_nonneg_right (div_nonneg (by positivity) hα.le)).trans hk
  let Q := Real.sqrt n; have hQ : 0<Q := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
  have h₂ : 2*lam*b = δ := by dsimp only [lam]; field_simp
  have h₃ : d*b = lam/2 := by dsimp only [d]; field_simp
  refine ⟨lam*Q,d,mul_pos hlam hQ,hd,?_,?_,hk',?_⟩
  · calc
      2*(lam*Q)*(b*Real.sqrt n) = (2*lam*b)*Q^2 := by dsimp only [Q]; ring
      _ ≤ _ := by rw [h₂,Real.sq_sqrt (Nat.cast_nonneg _)]
  · change d*(b*Q)+j ≤ lam*Q; rw [← mul_assoc,h₃]
    change (j:ℝ) < lam/2*Q at hn; linarith only [hn]
  · have h₄ : b*m/α ≤ (K:ℝ)-(6+j) := by dsimp only [k] at hk; linarith only [hk]
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hα).mp h₄) hQ.le
    dsimp only [α] at hh; change b*Q*m ≤ _; linarith only [hh]

/-- The robust tail *weight* is uniformly tight, with only an upper degree bound
and `H`-freeness. `K₀` may depend on δ and the template, but not on n. -/
theorem eventually_robust_tail (δ b : ℝ) (hδ : 0<δ) (hb : 0<b) :
    ∃ K₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n), H.Free G →
      (∀ v, G.degree v ≤ b*Real.sqrt n) → ∀ K, K₀ ≤ K → rootWeight G (tailRel G K) < δ*(n:ℝ)^2 := by
  obtain ⟨k,hk⟩ := tail_parameters (Fintype.card Od) frameWidth δ b hδ hb
  refine ⟨max graftSize k,?_⟩
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with n hn hpos
  intro G hfree hD K hK; apply lt_of_not_ge; intro hw
  obtain ⟨s,d,hs,hd,hden,hmargin,hK',hgap⟩ := hn K ((le_max_right ..).trans hK)
  exact hfree (copy_of_tail_weight G K ((le_max_left ..).trans hK) _ (δ*n) s d hpos
    (mul_pos hδ (by exact_mod_cast hpos)) hs hd hD (by linarith only [hw]) hden hmargin hK' hgap)

end
end Cap713.Sample
