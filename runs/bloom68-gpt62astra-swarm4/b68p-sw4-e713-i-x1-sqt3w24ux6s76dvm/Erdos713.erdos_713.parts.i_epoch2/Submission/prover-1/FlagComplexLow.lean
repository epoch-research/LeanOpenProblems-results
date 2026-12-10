import Submission.FlagComplexBase

/-! # Pruning ordered squares with two low-codegree diagonals

All four flags of a surviving square must lie in the slice. The volume is the
ordered square count; its loss under deleting a flag is at most four times
the row at that flag. Codegrees are always tested in the original host.
-/

namespace FlagComplex
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The two labels are distinct and their ordinary codegree is strictly below `L`. -/
def Low (G : SimpleGraph V) (L : ℕ) (a b : V) : Prop := a ≠ b ∧ cd G a b < L

theorem low_comm (G : SimpleGraph V) (L : ℕ) (a b : V) : Low G L a b ↔ Low G L b a := by
  simp [Low, cd_comm G a b, ne_comm]

/-- `x,z` are the two point labels; `v,w` are the two line labels. -/
def LowQuad (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (x z v w : V) : Prop :=
  Low G L x z ∧ Low G L v w ∧ v ∈ supporters S x z ∧ w ∈ supporters S x z

private noncomputable def entry (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V))
    (x z v w : V) : ℕ := if LowQuad G L S x z v w then 1 else 0

private theorem entry_swap_points (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V))
    (x z v w : V) : entry G L S z x v w = entry G L S x z v w := by
  simp only [entry,LowQuad,low_comm G L z x,supporters_comm S z x]
  congr 1

private theorem entry_swap_lines (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V))
    (x z v w : V) : entry G L S x z w v = entry G L S x z v w := by
  simp only [entry,LowQuad,low_comm G L w v,and_comm (a := w ∈ supporters S x z)]
  congr 1

/-- Number of usable opposite flags of one flag in the current slice. -/
noncomputable def lowDegree (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (f : V × V) : ℕ :=
  ∑ g : V × V, entry G L S f.1 g.1 f.2 g.2

theorem lowDegree_eq_card (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (f : V × V) :
    lowDegree G L S f = (univ.filter (fun g : V × V => LowQuad G L S f.1 g.1 f.2 g.2)).card := by
  simp only [lowDegree,entry,card_filter]

private noncomputable def box (F : V → V → V → V → ℕ) : ℕ := ∑ x, ∑ z, ∑ v, ∑ w, F x z v w

private theorem box_swap_points (F : V → V → V → V → ℕ) :
    box (fun x z v w => F z x v w) = box F := Finset.sum_comm

private theorem box_swap_lines (F : V → V → V → V → ℕ) :
    box (fun x z v w => F x z w v) = box F :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm

private theorem box_pairs (F : V → V → V → V → ℕ) :
    box F = ∑ f : V × V, ∑ g : V × V, F f.1 g.1 f.2 g.2 := by
  simp only [box,Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

private theorem box_add (F F' : V → V → V → V → ℕ) :
    box (fun x z v w => F x z v w + F' x z v w) = box F + box F' := by
  simp only [box,sum_add_distrib]

private theorem box_mono {F F' : V → V → V → V → ℕ} (h : ∀ x z v w, F x z v w ≤ F' x z v w) :
    box F ≤ box F' := sum_le_sum fun x _ => sum_le_sum fun z _ =>
  sum_le_sum fun v _ => sum_le_sum fun w _ => h x z v w

/-- The ordered low/low square count surviving in a slice. -/
noncomputable def lowVolume (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) : ℕ :=
  box (entry G L S)

@[simp] theorem lowVolume_empty (G : SimpleGraph V) (L : ℕ) : lowVolume G L ∅ = 0 := by
  simp [lowVolume,box,entry,LowQuad]

theorem lowVolume_eq_sum_degree (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) :
    lowVolume G L S = ∑ f, lowDegree G L S f := box_pairs _

/-- Compatibility with the ordered inverse-counting convention, with factor one. -/
@[simp] theorem lowVolume_flags (G : SimpleGraph V) (L : ℕ) :
    lowVolume G L (flags G) = lowSquares G L := by
  unfold lowVolume box lowSquares
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro z _
  by_cases h : x ≠ z ∧ cd G x z < L
  · rw [if_pos h]
    rw [← univ_inter (co G x z), ← sum_ite_mem]; simp only [univ_inter]
    apply sum_congr rfl; intro v _
    by_cases hv : v ∈ co G x z
    · rw [if_pos hv, card_filter, ← univ_inter (co G x z), ← sum_ite_mem]
      apply sum_congr rfl; intro w _
      by_cases hw : w ∈ co G x z <;> simp [entry,LowQuad,supporters_flags,Low,h,hv,hw,ne_comm]
    · simp [entry,LowQuad,supporters_flags,hv]
  · simp [entry,LowQuad,Low,h]

private noncomputable def cost (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (f : V × V)
    (x z v w : V) : ℕ := if (x,v) = f then entry G L S x z v w else 0

private theorem box_cost (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (f : V × V) :
    box (cost G L S f) = lowDegree G L S f := by
  rw [box_pairs]; simp [cost, Finset.sum_ite_irrel,lowDegree]

private theorem entry_erase (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (f : V × V)
    (x z v w : V) :
    entry G L S x z v w ≤ entry G L (S.erase f) x z v w +
      (cost G L S f x z v w + cost G L S f z x v w +
       cost G L S f x z w v + cost G L S f z x w v) := by
  by_cases h : LowQuad G L S x z v w
  · have he : entry G L S x z v w = 1 := if_pos h
    by_cases hn : LowQuad G L (S.erase f) x z v w
    · rw [he,show entry G L (S.erase f) x z v w = 1 from if_pos hn]; omega
    · have hh : (x,v) = f ∨ (z,v) = f ∨ (x,w) = f ∨ (z,w) = f := by
        by_contra! hp
        rcases h with ⟨hx,hv,hm,hm'⟩
        exact hn ⟨hx,hv,mem_supporters.mpr
          ⟨mem_erase.mpr ⟨hp.1,(mem_supporters.mp hm).1⟩,
           mem_erase.mpr ⟨hp.2.1,(mem_supporters.mp hm).2⟩⟩,
          mem_supporters.mpr ⟨mem_erase.mpr ⟨hp.2.2.1,(mem_supporters.mp hm').1⟩,
           mem_erase.mpr ⟨hp.2.2.2,(mem_supporters.mp hm').2⟩⟩⟩
      simp only [cost, entry_swap_points G L S x z, entry_swap_lines G L S x z v w, he]
      rcases hh with hh|hh|hh|hh <;> rw [if_pos hh] <;> omega
  · rw [show entry G L S x z v w = 0 from if_neg h]; exact Nat.zero_le _

private theorem lowVolume_erase (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V)) (f : V × V) :
    lowVolume G L S ≤ lowVolume G L (S.erase f) + 4 * lowDegree G L S f := by
  let c := cost G L S f
  have h := box_mono (entry_erase G L S f)
  change lowVolume G L S ≤ box (fun x z v w => entry G L (S.erase f) x z v w +
    (c x z v w + c z x v w + c x z w v + c z x w v)) at h
  simp only [box_add] at h
  rw [box_swap_points c, box_swap_lines c,
    box_swap_points (fun x z v w => c x z w v), box_swap_lines c] at h
  change lowVolume G L S ≤ lowVolume G L (S.erase f) + (box c + box c + box c + box c) at h
  dsimp only [c] at h; rw [box_cost] at h; omega

/-- Thinning the ordered square count costs at most `4*D` per removed oriented flag. -/
theorem exists_low_slice (G : SimpleGraph V) (L D : ℕ) (hs : 4 * mass G * D < lowSquares G L) :
    ∃ S ⊆ flags G, S.Nonempty ∧ ∀ f ∈ S, D ≤ lowDegree G L S f := by
  apply exists_pruned (flags G) (lowVolume G L) _ (4*D) (lowVolume_empty ..)
  · intro S _ f _ hf
    exact (lowVolume_erase G L S f).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 4 (Nat.le_of_lt (not_le.mp hf))) _)
  · rwa [card_flags, lowVolume_flags, ← Nat.mul_assoc, Nat.mul_comm (mass G) 4]

private theorem row_first_le (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V))
    (hS : S ⊆ flags G) (f : V × V) (z : V) : ∑ w, entry G L S f.1 z f.2 w ≤ L := by
  by_cases hh : Low G L f.1 z
  · calc
      _ ≤ ∑ w, if w ∈ co G f.1 z then 1 else 0 := by
        apply sum_le_sum; intro w _; unfold entry
        split
        · rename_i h
          obtain ⟨hw,hw'⟩ := mem_supporters.mp h.2.2.2
          have hmem : w ∈ co G f.1 z := mem_co.mpr ⟨mem_flags.mp (hS hw),mem_flags.mp (hS hw')⟩
          rw [if_pos hmem]
        · exact Nat.zero_le _
      _ = cd G f.1 z := by simp only [sum_boole, filter_univ_mem, cd, Nat.cast_id]
      _ ≤ L := hh.2.le
  · simp [entry,LowQuad,hh]

private theorem row_second_le (G : SimpleGraph V) (L : ℕ) (S : Finset (V × V))
    (hS : S ⊆ flags G) (f : V × V) (w : V) : ∑ z, entry G L S f.1 z f.2 w ≤ L := by
  by_cases hh : Low G L f.2 w
  · calc
      _ ≤ ∑ z, if z ∈ co G f.2 w then 1 else 0 := by
        apply sum_le_sum; intro z _; unfold entry
        split
        · rename_i h
          have hz := mem_flags.mp (hS (mem_supporters.mp h.2.2.1).2)
          have hz' := mem_flags.mp (hS (mem_supporters.mp h.2.2.2).2)
          rw [if_pos (mem_co.mpr ⟨hz.symm,hz'.symm⟩)]
        · exact Nat.zero_le _
      _ = cd G f.2 w := by simp only [sum_boole, filter_univ_mem, cd, Nat.cast_id]
      _ ≤ L := hh.2.le
  · simp [entry,LowQuad,hh]

/-- On a nonempty slice with at least `D` usable squares at every flag, choose a
uniform incident square, then its opposite flag. -/
theorem exists_low_of_degree (G : SimpleGraph V) (L D : ℕ) (hD : 0 < D)
    (S : Finset (V × V)) (hS : S ⊆ flags G) (hne : S.Nonempty)
    (hd : ∀ f ∈ S, D ≤ lowDegree G L S f) :
    ∃ C : FlagWalk.Complex G, C.flags = S ∧ C.diffuse (2 * (L : ℝ) / D) := by
  apply exists_diffuse_of_flux G S hS hne (fun f g => (entry G L S f.1 g.1 f.2 g.2 : ℝ))
    (fun f => (lowDegree G L S f : ℝ))
  · intros; positivity
  · intro f g
    rw [entry_swap_points G L S f.1 g.1 g.2 f.2,entry_swap_lines G L S f.1 g.1 f.2 g.2]
  · intro f hf; exact_mod_cast hD.trans_le (hd f hf)
  · intro f _; simp [lowDegree]
  · intro f _ g hp
    by_cases h : LowQuad G L S f.1 g.1 f.2 g.2
    · obtain ⟨hv,hv'⟩ := mem_supporters.mp h.2.2.2
      exact ⟨hv',hv,(mem_supporters.mp h.2.2.1).2⟩
    · simp [entry,h] at hp
  · intro f hf z
    have h1 := row_first_le G L S hS f z
    have h2 := row_second_le G L S hS f z
    have hd' : (D : ℝ) ≤ lowDegree G L S f := by exact_mod_cast hd f hf
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD
    calc
      _ ≤ (2:ℝ) * L := by exact_mod_cast (show (∑ w, entry G L S f.1 z f.2 w) +
        (∑ x, entry G L S f.1 x f.2 z) ≤ 2 * L by omega)
      _ = 2 * (L : ℝ) / D * D := (div_mul_cancel₀ _ hD'.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)

/-- Numerical low/low pruning criterion, with all eight orientations counted. -/
theorem exists_low_complex (G : SimpleGraph V) (L D : ℕ) (hD : 0 < D)
    (hs : 4 * mass G * D < lowSquares G L) :
    ∃ C : FlagWalk.Complex G, C.diffuse (2 * (L : ℝ) / D) := by
  obtain ⟨S,hS,hne,hd⟩ := exists_low_slice G L D hs
  obtain ⟨C,_,hC⟩ := exists_low_of_degree G L D hD S hS hne hd
  exact ⟨C,hC⟩

theorem lowSquares_le_of_no_complex (G : SimpleGraph V) (L D : ℕ) (hD : 0 < D)
    (hno : ¬ ∃ C : FlagWalk.Complex G, C.diffuse (2 * (L : ℝ) / D)) :
    lowSquares G L ≤ 4 * mass G * D := le_of_not_gt (fun hs => hno (exists_low_complex G L D hD hs))

end FlagComplex
