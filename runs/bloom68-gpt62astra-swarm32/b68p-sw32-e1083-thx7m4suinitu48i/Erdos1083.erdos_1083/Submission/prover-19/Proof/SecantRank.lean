import FormalConjecturesUtil

/-! # Rank estimates for families of projective secants

The first inequalities are purely linear: deleting every individual block and getting at least
one anomalous rank loss forces a second loss on the joint tuple. They apply in particular to
subspaces spanned by blocks of Kähler differentials of site coordinates.
-/

namespace Erdos1083.SecantRank

open Module Finset
open scoped Finset

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]



theorem submodular_increment {U W : Submodule K V} (h : U ≤ W) (P : Submodule K V) :
    finrank K ↥(W ⊔ P) + finrank K U ≤ finrank K ↥(U ⊔ P) + finrank K W := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U P
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq W P
  have h3 := Submodule.finrank_mono (show U ⊓ P ≤ W ⊓ P from inf_le_inf_right _ h)
  omega



theorem rank_ge_card_mul_of_deletion_gaps [DecidableEq ι] (p : ι → Submodule K V)
    (S : Finset ι) (j : ℕ)
    (hg : ∀ i ∈ S, finrank K ↥((S.erase i).sup p) + j ≤ finrank K ↥(S.sup p)) :
    ∀ T ⊆ S, T.card * j ≤ finrank K ↥(T.sup p) := by
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro hT
    have hTS : T ⊆ S := (Finset.subset_insert i T).trans hT
    have his : i ∈ S := hT (by simp)
    have hTE : T ⊆ S.erase i := fun a ha => Finset.mem_erase.mpr ⟨fun h => hi (h ▸ ha), hTS ha⟩
    have hm := submodular_increment (Finset.sup_mono hTE (f:=p)) (p i)
    have he : (S.erase i).sup p ⊔ p i = S.sup p := by
      rw [sup_comm, ← Finset.sup_insert, Finset.insert_erase his]
    rw [he] at hm
    have hgi := hg i his
    have hf := ih hTS
    rw [card_insert_of_notMem hi, Finset.sup_insert, sup_comm (p i), Nat.add_mul, Nat.one_mul]
    omega



theorem rank_add_two_le_of_every_deletion [DecidableEq ι] (p : ι → Submodule K V)
    (S : Finset ι) (hS : S.Nonempty) (j : ℕ)
    (hbad : ∀ i ∈ S, finrank K ↥((S.erase i).sup p) < (S.card-1)*j) :
    finrank K ↥(S.sup p) + 2 ≤ S.card * j := by
  by_contra! h
  obtain ⟨a,ha⟩ := hS
  have hsize : (S.card - 1)*j + j = S.card*j := by
    rw [← Nat.succ_mul]; congr 1; have := Finset.card_pos.mpr ⟨a,ha⟩; omega
  have hg (i) (hi : i ∈ S) : finrank K ↥((S.erase i).sup p) + j ≤ finrank K ↥(S.sup p) := by
    have := hbad i hi
    omega
  have hh := rank_ge_card_mul_of_deletion_gaps p S j hg (S.erase a) (erase_subset _ _)
  rw [Finset.card_erase_of_mem ha] at hh
  exact (hbad a ha).not_ge hh

open Submodule LinearMap


def rad (B : LinearMap.BilinForm K V) (S : Submodule K V) : Submodule K V := S ⊓ B.orthogonal S



theorem finrank_le_rad_add_twice_codim (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    {S T : Submodule K V} (hST : S ≤ T) (hn : S ≤ B.orthogonal S) :
    finrank K T ≤ finrank K (rad B T) + 2 * (finrank K T - finrank K S) := by
  have hS := B.finrank_orthogonal hB S
  have hT := B.finrank_orthogonal hB T
  have hOT : B.orthogonal T ≤ B.orthogonal S := B.orthogonal_le hST
  have hu := finrank_mono (sup_le hn hOT)
  have hi := finrank_mono (show S ⊓ B.orthogonal T ≤ rad B T from inf_le_inf_right _ hST)
  have hD := Submodule.finrank_sup_add_finrank_inf_eq S (B.orthogonal T)
  have hSR := S.finrank_le
  have hTR := T.finrank_le
  have hSTr := finrank_mono hST
  omega


theorem finrank_rad_extend_le (B : LinearMap.BilinForm K V) (S : Submodule K V) (z : V) :
    finrank K (rad B (S ⊔ K ∙ z)) ≤ finrank K (rad B S) + 1 := by
  classical
  by_cases hz : z ∈ S
  · rw [sup_eq_left.mpr ((span_singleton_le_iff_mem z S).mpr hz)]
    omega
  let T := S ⊔ K ∙ z
  have h1 : S ≤ T := le_sup_left
  have h2 := finrank_mono (show rad B T ⊔ S ≤ T from sup_le inf_le_left h1)
  have h3 := finrank_mono (show rad B T ⊓ S ≤ rad B S from fun x hx => ⟨hx.2, B.orthogonal_le h1 hx.1.2⟩)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (rad B T) S
  have h5 : finrank K T = finrank K S + 1 := Submodule.finrank_sup_span_singleton hz
  change finrank K (rad B T) ≤ _
  omega

omit [FiniteDimensional K V] in


theorem rad_extend_eq_bot_of_line (B : LinearMap.BilinForm K V) (hB : B.IsSymm)
    (S : Submodule K V) (r z : V) (hr : rad B S = K ∙ r) (hz : B r z ≠ 0) :
    rad B (S ⊔ K ∙ z) = ⊥ := by
  let T := S ⊔ K ∙ z
  have hrS : r ∈ rad B S := hr ▸ mem_span_singleton_self r
  have hST : S ≤ T := le_sup_left
  have hzT : z ∈ T := Submodule.mem_sup_right (mem_span_singleton_self z)
  apply bot_unique
  intro x hx
  obtain ⟨s,hs,y,hy,hxy⟩ := Submodule.mem_sup.mp hx.1
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hpx := hx.2 r (hST hrS.1)
  have hps := hB.eq_iff.mp (hrS.2 s hs)
  have hzt : t = 0 := by
    rw [← hxy, map_add, map_smul, smul_eq_mul, hps, zero_add] at hpx
    exact (mul_eq_zero.mp hpx).resolve_right hz
  subst t
  simp only [zero_smul, add_zero] at hxy
  subst x
  have hsr : s ∈ rad B S := ⟨hs, B.orthogonal_le hST hx.2⟩
  rw [hr] at hsr
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hsr
  have hzx := hx.2 z hzT
  rw [← hc, map_smul, smul_eq_mul] at hzx
  have h2 : B z r ≠ 0 := hB.eq_iff.not.mpr hz
  have hc0 := (mul_eq_zero.mp hzx).resolve_right h2
  simpa [hc0] using hc.symm

end Erdos1083.SecantRank
