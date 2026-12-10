import Submission.Proof.FiberSweepLocal

/-! Passing the two *prescribed* graph names through a multiple tie. True
rational contact bounds and a concrete half-retention form of the finite
partition. No scalar coincidence count is accepted as a contact bound. -/
namespace Research104.FiberSweep
noncomputable section
open List Finset
open scoped Classical
set_option linter.unusedSimpArgs false

/-- In a multiple tie the left witness in the stored block may come from
either role. The output pair is still the nominated pair (not the first two
labels of the tie). The stored block can omit uninvolved extremities. -/
theorem nominate {G : Type*} {w row : List G} {a b : G} (hit : row <:+: w) (ha : a ∈ row) (hb : b ∈ row) (ne : a≠b) :
    ∃ m : Mark G, m.word=w ∧ ((m.a=a ∧ m.b=b) ∨ (m.a=b ∧ m.b=a)) ∧ m.block ⊆ row := by
  obtain ⟨before,after,hw⟩ := hit; obtain ⟨x,y,rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with front|back
  · obtain ⟨l,r,rfl⟩ := List.append_of_mem front
    let m : Mark G := ⟨before++l,b,r++[a],y++after,a,by simp⟩
    refine ⟨m,by simpa [m,Mark.word,Mark.block,List.append_assoc] using hw,Or.inr ⟨rfl,rfl⟩,?_⟩
    intro g hg; simp only [m,Mark.block,List.mem_cons,List.mem_append,List.mem_singleton] at hg ⊢; tauto
  · have h : b ∈ y := (List.mem_cons.mp back).resolve_left ne.symm
    obtain ⟨l,r,rfl⟩ := List.append_of_mem h
    let m : Mark G := ⟨before++x,a,l++[b],r++after,b,by simp⟩
    refine ⟨m,by simpa [m,Mark.word,Mark.block,List.append_assoc] using hw,Or.inl ⟨rfl,rfl⟩,?_⟩
    intro g hg; simp only [m,Mark.block,List.mem_cons,List.mem_append,List.mem_singleton] at hg ⊢; tauto

variable {G M X J : Type*} [Fintype G] [Fintype M] [Fintype X] [Fintype J]

omit [Fintype J] in
theorem Drawing.true_ties (T : Drawing G M X J) (f : G → Graph) (x : X → ℂ) (hx : Function.Injective x) (D : ℕ)
    (hd : ∀ i, (f i).num.natDegree ≤ D ∧ (f i).den.natDegree ≤ D) (ne : ∀ i j, i≠j → (f i).Distinct (f j))
    (ord : M → ℂ) (site : Function.Injective fun m => (T.whereAt m,ord m)) (proper : ∀ m, (T.mark m).a≠(T.mark m).b)
    (real : ∀ m i, i ∈ (T.mark m).block → (f i).den.eval (x (T.whereAt m))≠0 ∧ (f i).val (x (T.whereAt m))=ord m) :
    T.tieBill ≤ 2*D*Fintype.card G^2 := by
  let B (m : M) := (T.mark m).block.toFinset
  have cnt := contacts f x hx D hd ne T.whereAt ord site B (fun m i h => real m i (List.mem_toFinset.mp h))
  apply le_trans _ cnt; apply Finset.sum_le_sum; intro m _
  have nd : (T.mark m).word.Nodup := T.incoming m ▸ T.nodup _
  have sz := List.toFinset_card_of_nodup ((nodup_append'.mp (nodup_append'.mp nd).2.1).1)
  have rich : 1<(B m).card := Finset.one_lt_card.mpr ⟨_,List.mem_toFinset.mpr (List.mem_cons_self ..),_,List.mem_toFinset.mpr (T.mark m).witness,proper m⟩
  change (T.mark m).block.length ≤ _; rw [←sz]; exact Nat.le_mul_of_pos_right _ (by omega)

/-- A half-retention certificate for actual marks. `dense` is just the
explicit lower cutoff on `t`/density compared with the aggregated `n*r`
error. Window width is not multiplied by the number of vertical strands. -/
theorem dense_partition (T : Drawing G M X J) (f : G → Graph) (x : X → ℂ) (hx : Function.Injective x) (D : ℕ)
    (hd : ∀ i, (f i).num.natDegree ≤ D ∧ (f i).den.natDegree ≤ D) (ne : ∀ i j, i≠j → (f i).Distinct (f j))
    (ord : M → ℂ) (site : Function.Injective fun m => (T.whereAt m,ord m)) (proper : ∀ m, (T.mark m).a≠(T.mark m).b)
    (real : ∀ m i, i ∈ (T.mark m).block → (f i).den.eval (x (T.whereAt m))≠0 ∧ (f i).val (x (T.whereAt m))=ord m)
    (t r n C : ℕ) (ht : 0<t) (lo : n≤r*t) (hi : t*r≤2*n) (labels : Fintype.card G≤n) (deg : 2*D≤C)
    (dense : 8*(C*n*r+1) ≤ Fintype.card M) (width : ∀ j, (univ.filter fun z => T.window z=j).card ≤ t)
    (start : ∑ j, (T.movie j).stats.starts ≤ C*n*r) (stop : ∑ j, (T.movie j).stats.ends ≤ C*n*r)
    (swap : ∑ j, (T.movie j).stats.swaps ≤ C*n^2) (seam : ∑ j, (T.movie j).stats.seams ≤ C*r^2) :
    ∃ s : Bits G, Fintype.card M ≤ 2*(univ\T.lost s (3*t)).card ∧
      (∑ j, ∑ k, (T.labels s (3*t) j k).card) ≤ 16*C*n*r+2 ∧ ∀ j k, (T.bin s (3*t) j k).card ≤ 3*t^2 := by
  have ties := (T.true_ties f x hx D hd ne ord site proper real).trans (Nat.mul_le_mul deg (Nat.pow_le_pow_left labels 2))
  obtain ⟨s,l,v,cap,_⟩ := partition_at_scale T 3 t r n C ht lo hi width start stop swap seam ties
  have ep : Real.exp (-(3:ℝ)) ≤ 1/8 := by
    rw [Real.exp_neg,one_div]; apply inv_le_inv₀ (Real.exp_pos _) (by norm_num) |>.mpr
    have a : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    simpa only [←Real.exp_nat_mul,Nat.cast_ofNat,mul_one] using (show (8:ℝ)≤(Real.exp 1)^3 from by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) a 3])
  have filled := card_sdiff_add_card_eq_card (s := T.lost s (3*t)) (subset_univ _)
  rw [card_univ] at filled
  have dd : 8*(C*(n:ℝ)*r+1) ≤ Fintype.card M := by exact_mod_cast dense
  have fill : ((univ\T.lost s (3*t)).card:ℝ)+(T.lost s (3*t)).card=Fintype.card M := by exact_mod_cast filled
  norm_num only [Nat.cast_ofNat] at l
  have keep : (Fintype.card M:ℝ) ≤ 2*(univ\T.lost s (3*t)).card := by linarith [mul_le_mul_of_nonneg_left ep (Nat.cast_nonneg (Fintype.card M))]
  have vis : (∑ j, ((T.movie j).used s).card) ≤ 16*C*n*r+2 := by
    have e : (∑ j, (((T.movie j).used s).card : ℝ)) ≤ 16*C*n*r+2 := by linarith
    exact_mod_cast e
  exact ⟨s,by exact_mod_cast keep,(T.used_labels s _).trans vis,cap⟩

end
end Research104.FiberSweep
