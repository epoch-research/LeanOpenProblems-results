import Submission.D713LightCount

/-! Draw the seven rows one at a time. For each surviving column there are
still many choices after deleting the fibers of its earlier colors. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open Finset Function
open scoped Classical
noncomputable section
variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem rows (X Y : Finset V) (N : V → Finset V) (col : V → V → W) {k s b : ℕ}
    (xp : X.Nonempty) (sp : 0 < s) (ratio : X.card ≤ k*s)
    (sub : ∀ y ∈ Y, N y ⊆ X) (deg : ∀ y ∈ Y, s+7*b ≤ (N y).card)
    (xc : ∀ y ∈ Y, ∀ z, ((N y).filter fun x ↦ col x y = z).card ≤ b) :
    ∃ (x : Fin 7 → V) (H : Finset V), H ⊆ Y ∧ Y.card ≤ k^7 * H.card ∧
      ∀ y ∈ H, (∀ i, x i ∈ N y) ∧ Injective (fun i ↦ col (x i) y) := by
  classical
  have grow (h : ℕ) (hh : h ≤ 7) : ∃ (x : Fin h → V) (H : Finset V), H ⊆ Y ∧ Y.card ≤ k^h * H.card ∧
      ∀ y ∈ H, (∀ i, x i ∈ N y) ∧ Injective (fun i ↦ col (x i) y) := by
    induction h with
    | zero => exact ⟨Fin.elim0,Y,Subset.rfl,by simp,fun _ _ ↦ ⟨fun i ↦ i.elim0,fun i ↦ i.elim0⟩⟩
    | succ h ih =>
      obtain ⟨x,H,hH,mass,ok⟩ := ih (by omega)
      let ban y := univ.biUnion fun i : Fin h ↦ (N y).filter fun x' ↦ col x' y = col (x i) y
      let R y u := u ∈ N y \ ban y
      have lo y (hy : y ∈ H) : s ≤ (X.bipartiteAbove R y).card := by
        have eqn : X.bipartiteAbove R y = N y \ ban y := by
          ext u; rw [mem_bipartiteAbove]; exact and_iff_right_of_imp (fun hz ↦ sub y (hH hy) (mem_sdiff.mp hz).1)
        have cap := card_biUnion_le_card_mul univ (fun i : Fin h ↦ (N y).filter fun x' ↦ col x' y = col (x i) y) b (fun i _ ↦ xc y (hH hy) _)
        change (ban y).card ≤ _ at cap; simp only [card_univ,Fintype.card_fin] at cap
        rw [eqn]; have le := le_card_sdiff (ban y) (N y); have := deg y (hH hy); have := Nat.mul_le_mul_right b (by omega : h ≤ 7); omega
      obtain ⟨u,hu,top⟩ := X.exists_max_image (fun u ↦ (H.bipartiteBelow R u).card) xp
      let H' := H.bipartiteBelow R u
      have bound := card_nsmul_le_card_nsmul R lo top
      simp only [nsmul_eq_mul] at bound; change H.card*s ≤ X.card*H'.card at bound
      have next : H.card ≤ k*H'.card := Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_right_comm] using bound.trans (Nat.mul_le_mul_right H'.card ratio)) sp
      refine ⟨Fin.cons u x,H',(filter_subset ..).trans hH,mass.trans (by simpa [pow_succ,mul_assoc] using Nat.mul_le_mul_left (k^h) next),?_⟩
      intro y hy; obtain ⟨hy,yes⟩ := mem_filter.mp hy; obtain ⟨hz,no⟩ := mem_sdiff.mp yes
      refine ⟨Fin.forall_fin_succ.mpr ⟨hz,(ok y hy).1⟩,?_⟩
      have e : (fun i : Fin (h+1) ↦ col ((Fin.cons u x : Fin (h+1) → V) i) y) = Fin.cons (col u y) (fun i ↦ col (x i) y) := by funext i; cases i using Fin.cases <;> rfl
      rw [e]; apply Fin.cons_injective_of_injective _ (ok y hy).2
      rintro ⟨i,eqn⟩; exact no (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hz,eqn.symm⟩⟩)
  exact grow 7 le_rfl

/-- A list of eight pairwise disjoint marked objects from a pool with bounded
mark size and inverse multiplicity. -/
theorem freshColumns (H : Finset V) (T : V → Finset W) {d b : ℕ}
    (many : 8*(d*b) < H.card) (width : ∀ y ∈ H, (T y).card ≤ d)
    (freq : ∀ z, (H.filter (fun y ↦ z ∈ T y)).card ≤ b) :
    ∃ y : Fin 8 → V, (∀ j, y j ∈ H) ∧ ∀ j k, j ≠ k → Disjoint (T (y j)) (T (y k)) := by
  classical
  let C y := (T y).biUnion fun z ↦ H.filter fun v ↦ z ∈ T v
  have cap y (hy : y ∈ H) : (C y).card ≤ d*b := (card_biUnion_le_card_mul _ _ b (fun z _ ↦ freq z)).trans (Nat.mul_le_mul_right _ (width y hy))
  have grow (h : ℕ) (hh : h ≤ 8) : ∃ y : Fin h → V, (∀ j, y j ∈ H) ∧ ∀ j k, j ≠ k → Disjoint (T (y j)) (T (y k)) := by
    induction h with
    | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
    | succ h ih =>
      obtain ⟨y,hy,sep⟩ := ih (by omega)
      let S := univ.biUnion (fun i ↦ C (y i))
      have sz : S.card ≤ 8*(d*b) := (card_biUnion_le_card_mul _ _ _ (fun i _ ↦ cap _ (hy i))).trans (by simp; gcongr; omega)
      obtain ⟨v,hv,hv'⟩ := not_subset.mp (fun e : H ⊆ S ↦ (card_le_card e).not_gt (sz.trans_lt many))
      have off j : Disjoint (T (y j)) (T v) := Finset.disjoint_left.mpr fun ⦃z⦄ hz hz' ↦ hv' (mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨_,hz,mem_filter.mpr ⟨hv,hz'⟩⟩⟩)
      refine ⟨Fin.cons v y,Fin.forall_fin_succ.mpr ⟨hv,hy⟩,?_⟩
      intro i j ne; cases i using Fin.cases <;> cases j using Fin.cases
      · contradiction
      · exact (off _).symm
      · exact off _
      · exact sep _ _ fun e ↦ ne (congrArg Fin.succ e)
  exact grow 8 le_rfl
end
end D713.Pack.Light
