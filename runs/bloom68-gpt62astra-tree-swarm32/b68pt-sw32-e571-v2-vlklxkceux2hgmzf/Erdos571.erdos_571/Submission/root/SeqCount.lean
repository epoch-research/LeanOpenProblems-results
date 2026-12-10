import Submission.Seq

/-! Upper and lower elementary counts for paths in graphs of bounded degrees. -/

namespace Erdos571.Seq

open Finset Function SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V}
variable {l L : ℕ}

private def initWord (p : Word V (l+1)) : Word V l := p ∘ Fin.castSucc

private theorem init_valid {p : Word V (l+1)} (hp : Valid G p) : Valid G (initWord p) := by
  refine ⟨fun i ↦ hp.1 i.castSucc, hp.2.comp (Fin.castSucc_injective _)⟩

private theorem lst_init_adj {p : Word V (l+1)} (hp : Valid G p) : G.Adj (lst (initWord p)) (lst p) := by
  exact hp.1 (Fin.last l)

private theorem init_lst_ext {p q : Word V (l+1)} (h : initWord p = initWord q)
    (h' : lst p = lst q) : p = q := by
  funext i
  induction i using Fin.lastCases with
  | last => exact h'
  | cast i => exact congrFun h i

variable [Fintype V] [DecidableRel G.Adj]

private lemma card_init_filter_le (q : Word V l) :
    ({p ∈ paths G (l+1) | initWord p = q}).card ≤ G.degree (lst q) := by
  rw [← G.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn lst ?_ ?_
  · intro p hp
    obtain ⟨hp,hpq⟩ := mem_filter.mp hp
    exact (G.mem_neighborFinset _ _).2 (hpq ▸ lst_init_adj (mem_paths.mp hp))
  · intro p hp r hr he
    exact init_lst_ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) he

theorem card_paths_start_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (x : V) :
    ({p ∈ paths G l | fst p = x}).card ≤ D ^ l := by
  classical
  induction l with
  | zero =>
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    ext i
    rw [show i = 0 from Fin.ext (by have := i.2; omega)]
    exact h
  | succ l ih =>
    let A := {p ∈ paths G (l+1) | fst p = x}
    let B := {p ∈ paths G l | fst p = x}
    have hsum := sum_card_fiberwise_eq_card_filter A B initWord
    have hAB : A.filter (fun p ↦ initWord p ∈ B) = A := by
      apply filter_true_of_mem
      intro p hp
      obtain ⟨hp,hx⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_paths.mpr (init_valid (mem_paths.mp hp)), hx⟩
    change A.card ≤ D ^ (l+1)
    rw [← hAB, ← hsum]
    calc ∑ q ∈ B, (filter (fun p ↦ initWord p = q) A).card
       ≤ ∑ _q ∈ B, D := by
            apply sum_le_sum
            intro q _
            calc _ ≤ ({p ∈ paths G (l+1) | initWord p = q}).card := by
                    apply card_le_card
                    intro p hp
                    obtain ⟨hp,hq⟩ := mem_filter.mp hp
                    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hq⟩
                 _ ≤ _ := (card_init_filter_le q).trans (hD _)
      _ = B.card * D := by simp
      _ ≤ D ^ (l+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right D ih

private theorem card_paths_end_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (x : V) :
    ({p ∈ paths G l | lst p = x}).card ≤ D^l := by
  apply le_trans _ (card_paths_start_le D hD l x)
  refine card_le_card_of_injOn reverse ?_ ?_
  · intro p hp
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_paths.mpr (mem_paths.mp hp).reverse, (fst_reverse _).trans hx⟩
  · intro p _ q _ h; simpa only [reverse_reverse] using congrArg reverse h

/-- Fixing one contiguous segment leaves at most `D^(L-l)` extensions to a simple ordered path. -/
theorem card_paths_fixed_segment_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (off len : ℕ) (h : off + len ≤ L) (q : Word V len) :
    ({p ∈ paths G L | sub p off len h = q}).card ≤ D^(L-len) := by
  classical
  let A := {u ∈ paths G off | lst u = fst q}
  let B := {u ∈ paths G (L-(off+len)) | fst u = lst q}
  let S := {p ∈ paths G L | sub p off len h = q}
  let f (p : Word V L) := (sub p 0 off (by omega), sub p (off+len) (L-(off+len)) (by omega))
  have hS : S.card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      have hv := mem_paths.mp hp
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_paths.mpr (hv.sub _ _ (by omega)), ?_⟩,
              mem_filter.mpr ⟨mem_paths.mpr (hv.sub _ _ (by omega)), ?_⟩⟩
      · simp [f, lst, fst, sub, ← hq]
      · simp [f, lst, fst, sub, ← hq]
    · intro p hp r hr he
      have hae : (sub p off len h) = sub r off len h :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
      funext i
      by_cases h0 : i.val ≤ off
      · have h' := congrFun (congrArg Prod.fst he) (⟨i.val,by omega⟩ : Fin (off+1))
        simpa [f,sub] using h'
      by_cases h1 : i.val ≤ off+len
      · have h' := congrFun hae (⟨i.val-off,by omega⟩ : Fin (len+1))
        have e : off + (i.val-off) = i.val := by omega
        simpa [sub,e] using h'
      have h' := congrFun (congrArg Prod.snd he)
        (⟨i.val-(off+len),by have := i.isLt;omega⟩ : Fin (L-(off+len)+1))
      have e : (off+len)+(i.val-(off+len)) = i.val := by omega
      simpa [f,sub,e] using h'
  calc S.card ≤ _ := hS
       _ = A.card * B.card := card_product _ _
       _ ≤ D^off * D^(L-(off+len)) :=
        Nat.mul_le_mul (card_paths_end_le D hD _ _) (card_paths_start_le D hD _ _)
       _ = D^(L-len) := by rw [← pow_add]; congr 1; omega

/-- The number of paths carrying any of the specified ordered segments at the indicated position. -/
theorem card_paths_segment_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D)
    (off len : ℕ) (h : off+len ≤ L) (S : Finset (Word V len)) :
    ({p ∈ paths G L | sub p off len h ∈ S}).card ≤ S.card * D^(L-len) := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter]
  simpa using (sum_le_sum (s := S) fun q _ ↦ card_paths_fixed_segment_le D hD off len h q)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem valid_snoc {p : Word V l} (hp : Valid G p) {v : V} (hv : v ∉ Set.range p)
    (ha : G.Adj (lst p) v) : Valid G (Fin.snoc p v : Word V (l+1)) := by
  refine ⟨?_, Fin.snoc_injective_of_injective hp.2 hv⟩
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [lst, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last] using ha
  | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp.1 i

private lemma init_extensions_lower {d : ℕ} (hd : ∀ v, d ≤ G.degree v) {p : Word V l}
    (hp : Valid G p) : d - (l+1) ≤ ({q ∈ paths G (l+1) | initWord q = p}).card := by
  classical
  let T : Finset V := univ.image p
  let N := G.neighborFinset (lst p)
  have hT : T.card ≤ l+1 := by simpa [T] using (card_image_le (s := univ) (f := p))
  have hN : d ≤ N.card := (hd _).trans_eq (G.card_neighborFinset_eq_degree _).symm
  calc d - (l+1) ≤ N.card - T.card := by omega
       _ ≤ (N \ T).card := le_card_sdiff T N
       _ ≤ _ := by
        refine card_le_card_of_injOn (fun x ↦ (Fin.snoc p x : Word V (l+1))) ?_ ?_
        · intro x hx
          obtain ⟨hx,hr⟩ := mem_sdiff.mp hx
          have hr' : x ∉ Set.range p := fun ⟨i,hi⟩ ↦ hr (mem_image.mpr ⟨i,mem_univ _,hi⟩)
          exact mem_filter.mpr ⟨mem_paths.mpr (valid_snoc hp hr' ((G.mem_neighborFinset _ _).mp hx)),
            funext (fun i ↦ Fin.snoc_castSucc (α := fun _ : Fin (l+2) ↦ V) x p i)⟩
        · exact (Fin.snoc_right_injective (α := fun _ : Fin (l+2) ↦ V) p).injOn

/-- A minimum degree bound gives many ordered paths of every prescribed length. -/
theorem le_card_paths (d : ℕ) (hd : ∀ v, d ≤ G.degree v) (l : ℕ) :
    Fintype.card V * (d - l)^l ≤ (paths G l).card := by
  classical
  induction l with
  | zero =>
    rw [Nat.sub_zero,pow_zero,mul_one,← Finset.card_univ]
    refine card_le_card_of_injOn (fun v (_ : Fin (0+1)) ↦ v) ?_ ?_
    · intro v _; refine mem_paths.mpr ⟨fun i ↦ i.elim0, fun i j _ ↦ ?_⟩
      exact Fin.ext (by have := i.isLt; have := j.isLt;omega)
    · intro x _ y _ he; exact congrFun he 0
  | succ l ih =>
    have hf := sum_card_fiberwise_eq_card_filter (paths G (l+1)) (paths G l) initWord
    have hcard : ∑ p ∈ paths G l, ({q ∈ paths G (l+1) | initWord q = p}).card ≤
        (paths G (l+1)).card := hf.le.trans (card_filter_le ..)
    have hpow : (d-(l+1))^l ≤ (d-l)^l := Nat.pow_le_pow_left (by omega) _
    calc Fintype.card V * (d-(l+1))^(l+1)
         = (Fintype.card V * (d-(l+1))^l) * (d-(l+1)) := by rw [pow_succ,mul_assoc]
         _ ≤ (paths G l).card * (d-(l+1)) := by gcongr; exact (Nat.mul_le_mul_left _ hpow).trans ih
         _ = ∑ _p ∈ paths G l, (d-(l+1)) := by simp
         _ ≤ _ := (sum_le_sum (fun p hp ↦ init_extensions_lower hd (mem_paths.mp hp))).trans hcard

end Erdos571.Seq
