import Submission.ThinWalk
import Submission.ThinRouter

/-! Maximize the length of a chain of disjoint body paths linked through the
reserve. One final link closes the whole row, not each constituent path. -/
namespace EG.Thin
open SimpleGraph

private def CanLink (b : ℕ) (T U : VS) (R : ES) : Prop :=
  ∀ Z ⊆ U, Z.card ≤ b^14 → ∀ a ∈ T, ∀ c ∈ T, ∃ q : Full.Walk a c,
    q.IsPath ∧ q.length ≤ b^11 ∧ es q ⊆ R ∧ ∀ z ∈ vs q, z = a ∨ z = c ∨ z ∈ U \ Z

/-- A chain contains `paths` long body paths. Only links contribute to `mass`;
the total length bounds `paths`, even though individual body paths vary in length. -/
private structure Chain (b : ℕ) (S T U : VS) (R : ES) where
  a : ℕ
  c : ℕ
  p : Full.Walk a c
  simple : p.IsPath
  long : 1 < p.length
  start : a ∈ T
  stop : c ∈ T
  within : vs p ⊆ S
  edges : es p ⊆ R
  paths : ℕ
  blocks : paths*b^98 ≤ p.length
  bill : mass U p ≤ paths*b^12

private lemma linkBill {b a c : ℕ} {U : VS} (hb : 2000 ≤ b) {q : Full.Walk a c} (hl : q.length ≤ b^11) :
    mass U q ≤ b^12 := by
  have := coeff_pow (k := 11) (j := 12) (by omega : 1 ≤ b) (by omega : 3 ≤ b) (by decide)
  have := pow_pos (by omega : 0 < b) 11; exact (mass_le U q).trans (by omega)

private lemma Chain.small {b : ℕ} {S T U : VS} {R : ES} (d : Chain b S T U R)
    (hb : 2000 ≤ b) (hs : S.card ≤ b^100) : mass U d.p ≤ b^14 := by
  have hh := d.blocks.trans ((len_lt d.simple d.within).le.trans hs)
  rw [show b^100 = b^2*b^98 by ring] at hh
  have hc := Nat.le_of_mul_le_mul_right hh (pow_pos (by omega : 0 < b) _)
  exact d.bill.trans ((Nat.mul_le_mul_right _ hc).trans_eq (by ring))

private lemma Chain.link {b : ℕ} {S T U : VS} {R : ES} (d : Chain b S T U R)
    (hb : 2000 ≤ b) (hs : S.card ≤ b^100) (lk : CanLink b T U R) {v : ℕ} (hv : v ∈ T) :
    ∃ q : Full.Walk d.c v, q.IsPath ∧ q.length ≤ b^11 ∧ es q ⊆ R ∧
      ∀ z ∈ vs q, z = d.c ∨ z = v ∨ (z ∈ U ∧ z ∉ vs d.p) := by
  obtain ⟨q, hq, hl, he, hz⟩ := lk (vs d.p ∩ U) Finset.inter_subset_right
    (by have := d.small hb hs; unfold mass at this; omega) d.c d.stop v hv
  refine ⟨q, hq, hl, he, ?_⟩; intro z hzm; specialize hz z hzm
  rcases hz with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp h
    exact Or.inr (Or.inr ⟨hu, fun h ↦ hn (Finset.mem_inter.mpr ⟨h,hu⟩)⟩)

private lemma extendChain {b : ℕ} {S T U : VS} {R : ES} (hb : 2000 ≤ b) (hs : S.card ≤ b^100)
    (ht : T ⊆ S) (hu : U ⊆ S) (hd : Disjoint T U) (lk : CanLink b T U R) (d : Chain b S T U R)
    {u v : ℕ} (r : Full.Walk u v) (hr : r.IsPath) (hl : b^98 ≤ r.length) (hvs : vs r ⊆ T)
    (hdis : Disjoint (vs r) (vs d.p)) (he : es r ⊆ R) : ∃ f : Chain b S T U R, d.p.length < f.p.length := by
  have us := hvs (List.mem_toFinset.mpr r.start_mem_support)
  have vs' := hvs (List.mem_toFinset.mpr r.end_mem_support)
  obtain ⟨q, hq, hql, eqs, sq⟩ := d.link hb hs lk us
  have c_in : d.c ∈ vs d.p := List.mem_toFinset.mpr d.p.end_mem_support
  have h₁ : (d.p.append q).IsPath := joinPaths d.simple hq (by
    intro z hp hqz; rcases sq z hqz with h | rfl | hh
    · exact h
    · exact (Finset.disjoint_left.mp hdis (List.mem_toFinset.mpr r.start_mem_support) hp).elim
    · exact (hh.2 hp).elim)
  have h₂ : ((d.p.append q).append r).IsPath := joinPaths h₁ hr (by
    intro z hp hrz; rw [vs_append, Finset.mem_union] at hp; rcases hp with hp | hp
    · exact (Finset.disjoint_left.mp hdis hrz hp).elim
    rcases sq z hp with rfl | h | hh
    · exact (Finset.disjoint_left.mp hdis hrz c_in).elim
    · exact h
    · exact (Finset.disjoint_left.mp hd (hvs hrz) hh.1).elim)
  have hqS : Thin.vs q ⊆ S := by
    intro z hz; rcases sq z hz with rfl | rfl | hh
    · exact ht d.stop
    · exact ht us
    · exact hu hh.1
  have m₁ := mass_append U (d.p.append q) r
  have m₂ := mass_append U d.p q
  have m₃ := linkBill (U := U) hb hql
  have m₄ := mass_zero (p := r) (hd.mono_left hvs)
  have m₅ := d.bill; have bl := d.blocks; have ln := d.long
  have pos := pow_pos (by omega : 0 < b) 98
  refine ⟨⟨d.a, v, (d.p.append q).append r, h₂, by simp only [Walk.length_append]; omega,
    d.start, vs', ?_, ?_, d.paths+1, ?_, ?_⟩, by simp only [Walk.length_append]; omega⟩
  · simp only [vs_append]; exact Finset.union_subset (Finset.union_subset d.within hqS) (hvs.trans ht)
  · simp only [es_append]; exact Finset.union_subset (Finset.union_subset d.edges eqs) he
  · simp only [Nat.succ_mul, Walk.length_append]; omega
  · rw [Nat.succ_mul]; omega

/-- After closing a longest admissible chain, the body off its vertices cannot
contain too many edges: division would give another long disjoint body path
which could have extended the chain instead. The empty row is allowed. -/
private lemma maximalRow {b : ℕ} {S T U : VS} {R : ES} (hb : 2000 ≤ b) (hs : S.card ≤ b^100)
    (hv : Valid S R) (ht : T ⊆ S) (hu : U ⊆ S) (hd : Disjoint T U) (lk : CanLink b T U R) :
    ∃ C ⊆ R, (Cycle C ∨ C = ∅) ∧ (atV C U).card ≤ b^15 ∧ (onV R (T \ verts C)).card ≤ S.card*(16*b^98) := by
  classical
  let M := (Finset.range (S.card+1)).filter fun k ↦ ∃ d : Chain b S T U R, d.p.length = k
  have hmem (d : Chain b S T U R) : d.p.length ∈ M := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := len_lt d.simple d.within; omega), d, rfl⟩
  have hL : 3 ≤ b^98 := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 98); simpa using (show 3 ≤ b^1 from by simpa using (show 3 ≤ b by omega)).trans hh
  by_cases hM : M.Nonempty
  swap
  · refine ⟨∅, by simp, Or.inr rfl, by simp [atV], ?_⟩
    simp only [verts, Finset.biUnion_empty, Finset.sdiff_empty]; by_contra! hsmall
    obtain ⟨a,c,p,hp,hl,hvs,he⟩ := dense_path hv ht hL hsmall
    let d : Chain b S T U R := ⟨a,c,p,hp,by omega,hvs (List.mem_toFinset.mpr p.start_mem_support),
      hvs (List.mem_toFinset.mpr p.end_mem_support), hvs.trans ht, he, 1, by simpa using hl,
      by rw [mass_zero (hd.mono_left hvs)]; omega⟩
    exact hM ⟨_, hmem d⟩
  obtain ⟨k, hk, hmax⟩ := M.exists_max_image id hM
  obtain ⟨d, rfl⟩ := (Finset.mem_filter.mp hk).2
  obtain ⟨q, hq, hql, he, hz⟩ := d.link hb hs lk d.start
  have hc := closePaths d.simple hq d.long (by
    intro z hp hq'; rcases hz z hq' with h | h | hh
    · exact Or.inr h
    · exact Or.inl h
    · exact (hh.2 hp).elim)
  let C := es (d.p.append q)
  have hpc : vs d.p ⊆ verts C := by
    rw [← vs_eq_verts hc.not_nil, vs_append]; exact Finset.subset_union_left
  refine ⟨C, by dsimp [C]; rw [es_append]; exact Finset.union_subset d.edges he, Or.inl ⟨_, _, hc, rfl⟩, ?_, ?_⟩
  · have h₁ := mass_append U d.p q; have h₂ := linkBill (U := U) hb hql; have h₃ := d.small hb hs
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 12 ≤ 14)
    have := coeff_pow (k := 14) (j := 15) (by omega : 1 ≤ b) (by omega : 2 ≤ b) (by decide)
    unfold mass at h₁ h₂ h₃; change (atV (es (d.p.append q)) U).card ≤ _; omega
  · by_contra! hbig
    obtain ⟨u,v,r,hr,hl,hvs,he⟩ := dense_path hv (Finset.sdiff_subset.trans ht) hL hbig
    obtain ⟨f, hf⟩ := extendChain hb hs ht hu hd lk d r hr hl (hvs.trans Finset.sdiff_subset) (by
      apply Finset.disjoint_left.mpr; intro z hz hp; exact (Finset.mem_sdiff.mp (hvs hz)).2 (hpc hp)) he
    exact hf.not_ge (hmax _ (hmem f))

/-- One row in the current graph. The cut test and all reserve degrees are
measured against the original expanding piece, not a putative expanding residual. -/
lemma row {b : ℕ} {S U : VS} {E R : ES} (hb : 2000 ≤ b) (hs : S.card ≤ b^100) (hv : Valid S E)
    (hu : U ⊆ S) (hUc : U.card ≤ b^78) (router : Router b S E U) (hR : R ⊆ E)
    (spent : (atV (E \ R) U).card ≤ 4*S.card*b^15) :
    ∃ C ⊆ R, (Cycle C ∨ C = ∅) ∧ (atV C U).card ≤ b^15 ∧ (onV R (S \ verts C)).card ≤ S.card*b^99 := by
  -- Saturation counts only previously spent *reserve* edges, never body edges.
  let F := atV (E \ R) U
  let B := S.filter fun z ↦ b^60 ≤ deg F z
  let T := S \ (U ∪ B)
  have hb' : 1 ≤ b := by omega
  have hB : B.card ≤ b^59 := by
    have hsum : B.card*b^60 ≤ ∑ z ∈ B, deg F z := by
      simpa using Finset.sum_le_sum (s := B) (fun z hz ↦ (Finset.mem_filter.mp hz).2 : ∀ z ∈ B, b^60 ≤ deg F z)
    have all := Finset.sum_le_sum_of_subset_of_nonneg (f := deg F) (show B ⊆ S from Finset.filter_subset ..) (by intros; omega)
    have sF := degree_sum S F
    change F.card ≤ _ at spent
    have hh : 2*(4*S.card*b^15) ≤ b^59*b^60 := calc
      _ ≤ 2*(4*b^100*b^15) := by gcongr
      _ = 8*b^115 := by ring
      _ ≤ b^119 := coeff_pow hb' (by omega) (by decide)
      _ = _ := by ring
    apply Nat.le_of_mul_le_mul_right (c := b^60) (by omega) (pow_pos (by omega : 0 < b) _)
  have hTU : Disjoint T U := Finset.disjoint_left.mpr fun z hz hu ↦
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ hu)
  have lk : CanLink b T U R := by
    intro Z hz hc a ha c hcc
    let W := B ∪ Z
    have hW : W.card ≤ b^62 := by
      apply (Finset.card_union_le ..).trans
      have := Nat.pow_le_pow_right hb' (by decide : 14 ≤ 59)
      have := coeff_pow (k := 59) (j := 62) hb' (by omega : 2 ≤ b) (by decide); omega
    have good (v) (h : v ∈ T) : v ∉ W := by
      obtain ⟨_, hv⟩ := Finset.mem_sdiff.mp h
      exact fun hw ↦ (Finset.mem_union.mp hw).elim (fun h ↦ hv (Finset.mem_union_right _ h)) (fun h ↦ hv (Finset.mem_union_left _ (hz h)))
    obtain ⟨q, hq, hl, he, hsup⟩ := router F W hW (by
      intro z hs hw; by_contra! bad; exact hw (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, bad⟩)))
      a (Finset.mem_sdiff.mp ha).1 (good _ ha) c (Finset.mem_sdiff.mp hcc).1 (good _ hcc)
    refine ⟨q, hq, hl, ?_, ?_⟩
    · intro e hh; obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp (he e (List.mem_toFinset.mp hh))
      obtain ⟨he, hx⟩ := Finset.mem_filter.mp hm
      by_contra hn'; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he, hn'⟩, hx⟩)
    · intro z h; rcases hsup z (List.mem_toFinset.mp h) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, fun hz ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hz)⟩))
  obtain ⟨C, hC, hp, hc, hrest⟩ := maximalRow hb hs (validSub hv hR) (show T ⊆ S from Finset.sdiff_subset) hu hTU lk
  refine ⟨C, hC, hp, hc, ?_⟩
  have inc : onV R (S \ verts C) ⊆ onV R (T \ verts C) ∪ atV R (U ∪ B) := by
    intro e he; obtain ⟨he, hend⟩ := Finset.mem_filter.mp he
    by_cases h : ∃ z ∈ U ∪ B, z ∈ e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,h⟩)
    · apply Finset.mem_union_left; apply Finset.mem_filter.mpr; refine ⟨he, ?_⟩
      intro z hz; obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp (hend hz)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hs, fun h' ↦ h ⟨z,h',Sym2.mem_toFinset.mp hz⟩⟩, hn⟩
  have h₁ := (Finset.card_le_card inc).trans (Finset.card_union_le ..)
  have h₂ := card_atV (validSub hv hR) (U ∪ B)
  have h₃ := Finset.card_union_le U B
  have h₄ := Nat.pow_le_pow_right hb' (by decide : 59 ≤ 98)
  have h₅ := Nat.pow_le_pow_right hb' (by decide : 78 ≤ 98)
  have h₆ := coeff_pow (k := 98) (j := 99) hb' (by omega : 18 ≤ b) (by decide)
  have h₇ : 16*b^98+(U ∪ B).card ≤ b^99 := by omega
  nlinarith only [h₁,h₂,hrest,Nat.mul_le_mul_left S.card h₇]

end EG.Thin
