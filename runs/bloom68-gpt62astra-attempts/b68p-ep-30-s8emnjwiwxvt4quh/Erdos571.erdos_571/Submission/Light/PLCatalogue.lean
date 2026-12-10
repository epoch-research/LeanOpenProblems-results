import Submission.Light.PLRows
import Submission.Light.PLFinish

/-! # Closing the light induction from one local sieve per proper pin set

Only actual labelled rows and their restrictions occur.  In particular the
whole-page test is supplied by target exclusion, not as an inductive input.
-/
namespace PP.PL
open Finset Filter
noncomputable section
open Classical

set_option maxHeartbeats 700000
local instance catalogueFunDecEq {α β : Type} : DecidableEq (α → β) := fun _ _ => propDecidable _

variable {T : Page} {h : T.lo<T.hi} {K t : ℕ} {w : Host K}

private theorem count_rows (W : (P : Pin T) → Foot T P) (C : Pin T→ℕ)
    (S : Finset (Row T (Fin w.n))) (hs : S ⊆ pages T h w) (no : ¬Oriented T t w.G w.col w.b)
    (test : ∀ i, (W i).Hits (S.image (W i).proj) (C i)) :
    let m := t*(T.roots.card+T.vertices.card)+∑ i, C i
    S.card ≤ (1+T.vertices.card*m)^T.vertices.card*w.n^(T.p+1) := by
  let M₀ := t*(T.roots.card+T.vertices.card)
  let m := M₀ + ∑ i, C i
  let N := 1+T.vertices.card*m
  have hN : 1≤N := by dsimp [N]; omega
  have hC (i) : C i ≤ m := (single_le_sum (f := C) (by intros; omega) (mem_univ i)).trans (Nat.le_add_left _ _)
  have fibre (D : Finset Pos) (hR : T.roots ⊆ D) (hD : D⊆T.vertices)
      (F : Finset (Row T (Fin w.n))) (hF : F⊆S)
      (same : ∀ f∈F, ∀ g∈F, ∀ x∈D, read h f x=read h g x) : F.card ≤ N^(T.vertices.card-D.card) := by
    induction heq : T.vertices.card-D.card using Nat.strong_induction_on generalizing D F with
    | h e ih =>
      by_cases he : D=T.vertices
      · subst D; rw [Nat.sub_self] at heq; rw [← heq,pow_zero]
        apply card_le_one.mpr; intro a ha b hb; funext x; simpa using same a ha b hb x x.prop
      by_cases hem : F=∅
      · simp [hem]
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hem
      have hex : ∃ H : Finset (Fin w.n), H.card ≤ m ∧ ∀ f∈F, ∃ x∈T.vertices\D, read h f x∈H := by
        by_cases h₀ : D=T.roots
        · subst D; obtain ⟨H,hH,ht⟩ := root_hit no F (hF.trans hs) _ hp (fun f hf => same f hf p hp)
          exact ⟨H,by change H.card ≤ M₀ + _; change H.card ≤ M₀ at hH; omega,ht⟩
        let i : Pin T := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr hD,(Finset.ssubset_iff_subset_ne.mpr ⟨hR,Ne.symm h₀⟩),Finset.ssubset_iff_subset_ne.mpr ⟨hD,he⟩⟩⟩
        obtain ⟨H,hH,ht⟩ := test i ((W i).proj p) (mem_image_of_mem _ (hF hp))
        refine ⟨H,hH.trans (hC i),?_⟩
        intro f hf
        have agree : (W i).Agree ((W i).proj f) ((W i).proj p) := by
          intro x hx; have := same f hf p hp x ((W i).pinned hx)
          simpa [read,Foot.proj,(W i).sub x.prop] using this
        obtain ⟨x,hx,hh⟩ := ht _ (mem_image_of_mem _ (hF hf)) agree
        exact ⟨x,(W i).free (mem_sdiff.mpr ⟨x.prop,hx⟩),by simpa [read,(W i).sub x.prop,Foot.proj] using hh⟩
      obtain ⟨H,hH,ht⟩ := hex
      let I := (T.vertices\D) ×ˢ H
      let A (q : Pos × Fin w.n) := F.filter (fun f => read h f q.1=q.2)
      have hepos : 0<e := by have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hD,he⟩); omega
      have ha (q) (hq : q∈I) : (A q).card ≤ N^(e-1) := by
        obtain ⟨hy,hy'⟩ := mem_sdiff.mp (mem_product.mp hq).1
        apply ih (e-1) (by omega) (insert q.1 D) (hR.trans (subset_insert ..)) (insert_subset hy hD) _ ((filter_subset ..).trans hF)
        · intro f hf g hg x hx; rcases mem_insert.mp hx with rfl|h'
          · exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
          · exact same f (mem_filter.mp hf).1 g (mem_filter.mp hg).1 _ h'
        · rw [card_insert_of_notMem hy']; omega
      have hsub : F ⊆ I.biUnion A := by
        intro f hf; obtain ⟨x,hx,hy⟩ := ht _ hf
        exact mem_biUnion.mpr ⟨(x,read h f x),mem_product.mpr ⟨hx,hy⟩,mem_filter.mpr ⟨hf,rfl⟩⟩
      have hi : I.card ≤ N := by
        have := Nat.mul_le_mul (card_le_card (sdiff_subset (s := T.vertices) (t := D))) hH
        change ((T.vertices \ D) ×ˢ H).card ≤ 1+T.vertices.card*m; rw [card_product]; omega
      calc F.card ≤ _ := card_le_card hsub
           _ ≤ ∑ q∈I, (A q).card := card_biUnion_le
           _ ≤ I.card*N^(e-1) := sum_le_card_nsmul _ _ _ ha
           _ ≤ N*N^(e-1) := Nat.mul_le_mul_right _ hi
           _ = N^e := by conv_rhs => rw [← Nat.sub_add_cancel (show 1≤e from hepos),pow_succ'];
  let π (f : Row T (Fin w.n)) (x : T.roots) := read h f x
  have hπ (i) : (slice S π i).card ≤ N^T.vertices.card := by
    apply le_trans (fibre T.roots Subset.rfl subset_union_left _ (filter_subset ..) ?_) (Nat.pow_le_pow_right hN (Nat.sub_le ..))
    intro f hf g hg x hx; exact congrFun ((mem_slice.mp hf).2.trans (mem_slice.mp hg).2.symm) ⟨x,hx⟩
  have hsize : (S.image π).card ≤ w.n^(T.p+1) := by
    simpa [Fintype.card_fun,card_roots T h] using card_le_univ (S.image π)
  change S.card ≤ N^T.vertices.card*w.n^(T.p+1)
  calc _ ≤ _ := card_le_fibres S π (fun i _ => hπ i)
       _ ≤ w.n^(T.p+1)*N^T.vertices.card := Nat.mul_le_mul_right _ hsize
       _ = _ := Nat.mul_comm ..

/-- The remaining local-sieve input is exactly at the scale of the selected
witness, not the scale of whole pages. Only its fibre-hitting bound may depend
on B. Greedy counts and all pullbacks use the actual finite position maps. -/
theorem close_catalogue {β c : ℝ} (h : T.lo<T.hi) (hK : 1≤K) (hB : T.Budget β)
    (W : (i : Pin T) → Foot T i)
    (greedy : ∃ L : ℕ, ∀ᶠ w in regime β K, w.Dense c → w.n*w.d^T.e ≤ L*(pages T h w).card)
    (grow : ∀ (w : Host K) (i : Pin T) (y : (W i).dom → Fin w.n),
      (slice (pages T h w) (W i).proj y).card ≤ (K*w.d)^(T.e-(W i).f))
    (sieve : ∀ i (q : ℕ), ∃ C : ℕ→ℕ, ∀ᶠ w in regime β K, w.Dense c → ¬Oriented T t w.G w.col w.b →
      ∃ keep lost : Finset ((W i).dom→Fin w.n), (pages T h w).image (W i).proj ⊆ keep∪lost ∧
        (W i).Hits keep (C w.B) ∧ q*lost.card ≤ w.n*w.d^(W i).f) :
    ∀ᶠ w in regime β K, w.Dense c → Oriented T t w.G w.col w.b := by
  let cert (i : Pin T) (w : Host K) (S : Finset (Row T (Fin w.n))) (m : ℕ) := (W i).Hits (S.image (W i).proj) m
  apply finish_tests h hB (pages T h) cert (fun _ _ _ _ _ h H => H.anti (image_subset_image h)) greedy
  · intro i q; obtain ⟨C,hC⟩ := sieve i (q*K^T.e); refine ⟨C,?_⟩
    filter_upwards [hC] with w hw
    intro hd no; obtain ⟨keep,lost,hcov,hk,hl⟩ := hw hd no
    obtain ⟨S,hs,hkeep,hm⟩ := pull_test (pages T h w) (W i).proj keep lost (W i).edges_le hK
      (fun _ hx => hcov (mem_image_of_mem _ hx)) (fun y _ => grow w i y) hl
    exact ⟨S,hs,hk.anti (by intro v hv; obtain ⟨x,hx,rfl⟩ := mem_image.mp hv; exact hkeep _ hx),hm⟩
  · intro C
    exact ⟨_,fun _ S hS no hh => count_rows W C S hS no hh⟩

end
end PP.PL
