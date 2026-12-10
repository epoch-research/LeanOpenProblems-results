import Submission.ThinFramesLedger

/-! # A cyclic frame for an even matching

Index the edges by `Fin n`. Odd positions reverse the bipartite orientation;
as `n` is even this also makes the wraparound gap stay in one class.
-/

namespace EG184.ThinFrames

private theorem next_parity {n : ℕ} (hn : 2 ∣ n) (i : Fin n) :
    (Frame.next i).val % 2 = (i.val + 1) % 2 := Nat.mod_mod_of_dvd _ hn

/-- Package an indexed collection of disjoint oriented edges. Each prescribed
vertex is the end of exactly one request, including across the last/first gap. -/
private theorem oriented_frame (g : Region) {n : ℕ} (hn : 0 < n) (hcap : n ≤ g.D)
    (a b : Fin n → ℕ) (hne : ∀ i, a i ≠ b i)
    (hd : ∀ ⦃i j⦄, i < j → [a i, b i].Disjoint [a j, b j])
    (joins : ∀ i, ∃ U ∈ g.us, b i ∈ U ∧ a (Frame.next i) ∈ U) :
    ∃ f : Frame, LocalFrame g f ∧ f.fixedEdges = ∑ i, {ed (a i) (b i)} ∧
      ∀ w, f.load w = incidence w f.fixedEdges := by
  let p := fun i => [a i, b i]
  have length_eq : (List.ofFn p).flatten.length = 2*n := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, p, Nat.mul_comm]
  let Q := Frame.Fragments.ofDisjoint (List.ofFn p) (by
      intro l hl; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; simp [p]) (by
      intro l hl; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; simp [p, hne])
    (List.pairwise_ofFn.mpr hd) (by omega)
  have qpaths : Q.paths = List.ofFn p := rfl
  have qn : Q.paths.length = n := List.length_ofFn
  let ix := finCongr qn
  have hp (i : Fin Q.paths.length) : Q.paths.get i = [a (ix i), b (ix i)] := List.get_ofFn p i
  have terminals {l : List ℕ} (hl : l ≠ []) {x y : ℕ} (eq : l = [x,y]) :
      l.getLast hl = y ∧ l.head hl = x := by subst l; exact ⟨rfl,rfl⟩
  have last (i : Fin Q.paths.length) : (Q.paths.get i).getLast (Q.nonempty _ (Q.paths.get_mem i)) = b (ix i) :=
    (terminals _ (hp i)).1
  have first (i : Fin Q.paths.length) : (Q.paths.get i).head (Q.nonempty _ (Q.paths.get_mem i)) = a (ix i) :=
    (terminals _ (hp i)).2
  have shift (i : Fin Q.paths.length) : ix (Frame.next i) = Frame.next (ix i) := by
    exact Fin.ext (congrArg ((i.val + 1) % ·) qn)
  have small (A : Finset ℕ) : (A ∩ (Frame.ofFragments Q).verts.toFinset).card ≤ 2*n :=
    (Finset.card_le_card Finset.inter_subset_right).trans ((List.toFinset_card_le _).trans_eq
      ((congrArg List.length (Frame.ofFragments_verts Q)).trans length_eq))
  have fixed : (Frame.ofFragments Q).fixedEdges = ∑ i, {ed (a i) (b i)} := by
    rw [Frame.ofFragments_fixedEdges, qpaths, List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨Frame.ofFragments Q, ?_, fixed, ?_⟩
  · refine ⟨Or.inr (Frame.ofFragments_gaps_nonempty Q), ?_, ?_, ?_, ?_⟩
    · intro gap; obtain ⟨i,rfl⟩ := Q.gapEquiv.surjective gap
      simpa only [Frame.Fragments.gapEquiv_apply, Frame.Fragments.gap_src, Frame.Fragments.gap_dst,
        last, first, shift] using joins (ix i)
    · rw [Frame.ofFragments_card_gaps, qn]; unfold Region.K; omega
    · intro U _; exact (small (g.R ∩ U)).trans (by unfold Region.K; omega)
    · exact (small g.R).trans (by unfold Region.K; omega)
  · intro w
    let mark (x : ℕ) := if x = w then 1 else 0
    change (∑ i : (Frame.ofFragments Q).Gap,
      (mark ((Frame.ofFragments Q).src i) + mark ((Frame.ofFragments Q).dst i))) = _
    rw [Frame.ofFragments_end_sum Q, fixed, map_sum, ← Finset.sum_add_distrib]
    trans ∑ i : Fin Q.paths.length, (mark (b (ix i)) + mark (a (ix i)))
    · exact Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (congrArg mark (last i)) (congrArg mark (first i))
    trans ∑ i, (mark (b i) + mark (a i))
    · exact ix.sum_comp fun i => mark (b i) + mark (a i)
    apply Finset.sum_congr rfl
    intro i _
    rw [incidence_singleton]
    simp only [mark, ed, Sym2.mem_iff]
    have := hne i
    split_ifs <;> grind

/-- A nonempty even matching of size at most `D`, all between the same two
classes, contributes exactly one frame (no payment). -/
theorem even_matching {g : Region} {U V : Finset ℕ} (hu : U ∈ g.us) (hv : V ∈ g.us)
    (hd : Disjoint U V) (S : Finset Edge) (hc : ∀ e ∈ S, Crosses U V e) (hm : Matching S)
    (hpos : 0 < S.card) (heven : 2 ∣ S.card) (hcap : S.card ≤ g.D) : Framed g S.val 1 := by
  classical
  let enum : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  choose x hx y hy he using fun i => hc (enum i) (enum i).prop
  let a (i : Fin S.card) := if i.val % 2 = 0 then x i else y i
  let b (i : Fin S.card) := if i.val % 2 = 0 then y i else x i
  have swap (i) : ed (a i) (b i) = (enum i).val := by
    rw [he]; unfold a b; split <;> first | rfl | exact Sym2.eq_swap
  have ends_mem (i) {w : ℕ} (hw : w ∈ [a i, b i]) : w ∈ (enum i).val := by
    rw [← swap]; simpa [ed] using hw
  obtain ⟨f, locals, fixed, ends⟩ := oriented_frame g hpos hcap a b (by
    intro i; have hi := Finset.disjoint_iff_ne.mp hd _ (hx i) _ (hy i)
    unfold a b; split <;> first | exact hi | exact hi.symm) (by
    intro i j hij w hi hj
    exact hm (enum i).prop (enum j).prop (fun H => hij.ne (enum.injective (Subtype.ext H)))
      ⟨w, ends_mem i hi, ends_mem j hj⟩) (by
    intro i
    by_cases hi : i.val % 2 = 0
    · have hj : (Frame.next i).val % 2 ≠ 0 := by rw [next_parity heven]; omega
      exact ⟨V, hv, by simpa [b,hi] using hy i, by simpa [a,hj] using hy (Frame.next i)⟩
    · have hj : (Frame.next i).val % 2 = 0 := by rw [next_parity heven]; omega
      exact ⟨U, hu, by simpa [b,hi] using hx i, by simpa [a,hj] using hx (Frame.next i)⟩)
  have eq : f.fixedEdges = S.val := calc
    _ = ∑ i, {(enum i).val} := by simpa only [swap] using fixed
    _ = ∑ e : S, {e.val} := enum.sum_comp fun e => ({e.val} : Multiset Edge)
    _ = _ := (Finset.sum_coe_sort S (fun e => ({e} : Multiset Edge))).trans (Finset.sum_multiset_singleton _)
  exact Framed.one f locals eq fun w => ((ends w).trans (congrArg (incidence w) eq)).le

end EG184.ThinFrames
