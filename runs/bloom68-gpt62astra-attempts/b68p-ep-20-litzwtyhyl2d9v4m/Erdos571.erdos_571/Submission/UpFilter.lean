import Submission.UpHeavySpec

/-! Filtering long paths one factor length at a time. A step that is too costly yields a
heavy family of short paths, with all its proper factors already flat. -/
namespace E571.Up
noncomputable section
open Function Finset SimpleGraph
open scoped Classical

def Abundant (P : Pattern) (k K m : ℕ) : Prop := ∃ A B d₀ : ℕ,
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → ¬ P.qgraph k ⊑ G →
    ∃ (s : Finset (Word V (k+3))) (c : V → ℕ), (∀ p ∈ s, Arc G p) ∧ Layer c s ∧ Flat s m A ∧
      Fintype.card V * d^(k+3) ≤ B * s.card

private theorem flat_one {V : Type} {l : ℕ} (s : Finset (Word V l)) : Flat s 1 1 := by
  intro r i _ hi xy; apply card_le_one.mpr; intro p hp q hq
  have he := (mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm
  apply word_ext; intro z hz; by_cases h0 : z = 0
  · subst z; exact congrArg Prod.fst he
  · have h : z = i := by omega
    subst z; exact congrArg Prod.snd he

theorem abundant_one (P : Pattern) (k K : ℕ) : Abundant P k K 1 := by
  let l := k+3
  refine ⟨1,2^l*(l+1)^(l+1),2*l+1,?_⟩
  intro V _ G _ d _ hd hdg _
  let δ := d-l
  have hl := paths_lower G l d δ (by dsimp [δ]; omega) (fun v => (hdg v).1)
  obtain ⟨c,hc⟩ := color_family (paths G l) (fun _ hp => (mem_paths.mp hp).2) (id : Fin (l+1) → Fin (l+1))
  let s := (paths G l).filter (fun p => ∀ i, c (p i) = i)
  have hc' : (paths G l).card ≤ (l+1)^(l+1) * s.card := by
    simp only [Fintype.card_fin] at hc
    convert hc using 2
    congr 1; ext p; simp [s]
  refine ⟨s,fun v => c v,fun p hp => (mem_paths.mp (mem_filter.mp hp).1).1,?_,flat_one s,?_⟩
  · intro p hp i hi; have hh := (mem_filter.mp hp).2 (⟨i,by omega⟩ : Fin (l+1)); exact_mod_cast (by simpa [val,min_eq_left hi] using congrArg Fin.val hh : (c (val p i)).val = i)
  · change Fintype.card V * d^l ≤ _
    calc Fintype.card V * d^l ≤ Fintype.card V * (2*δ)^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [δ]; omega) _)
         _ = 2^l * (Fintype.card V * δ^l) := by rw [mul_pow]; ring
         _ ≤ 2^l * ((l+1)^(l+1) * s.card) := Nat.mul_le_mul_left _ (hl.trans hc')
         _ = _ := by simp [mul_assoc]

theorem abundant_step {P : Pattern} {k K j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ k+1)
    (old : Abundant P k K (j-1)) (heavy : ∀ A B, Heavy P k j K A B) : Abundant P k K j := by
  obtain ⟨A,B,d₁,hold⟩ := old
  let T := k+3
  let H := B * (2*(T+1)) * K^(T-j)
  obtain ⟨M,d₂,hheavy⟩ := heavy A H
  refine ⟨max A M,B*2,max (max d₁ d₂) 1,?_⟩
  intro V _ G _ d hn hd hdeg hfree
  have hd₁ : d₁ ≤ d := by omega
  have hd₂ : d₂ ≤ d := by omega
  have hdpos : 0 < d := by omega
  obtain ⟨s,c,hw,hl,hf,hdense⟩ := hold V G d hn hd₁ hdeg hfree
  let pool (r : ℕ) := s.image (seg r j)
  let bad (r : ℕ) := s.filter (fun p => r+j ≤ T ∧ M < (fib (pool r) ends (ends (seg r j p))).card)
  let W := (range (T+1)).biUnion bad
  let t := s \ W
  have hsub : W ⊆ s := by intro p hp; obtain ⟨r,_,hr⟩ := mem_biUnion.mp hp; exact (mem_filter.mp hr).1
  have ht : t ⊆ s := sdiff_subset
  have hsize : s.card ≤ 2*t.card := by
    by_contra! hsmall
    have hsum : t.card + W.card = s.card := card_sdiff_add_card_eq_card hsub
    obtain ⟨r,_,hmax⟩ := (range (T+1)).exists_max_image (fun r => (bad r).card) (by simp)
    have hW : W.card ≤ (T+1)*(bad r).card := card_biUnion_le.trans (by simpa using sum_le_card_nsmul (range (T+1)) _ _ hmax)
    have hsbad : s.card ≤ (2*(T+1))*(bad r).card := by rw [mul_assoc]; omega
    have hbr : 0 < (bad r).card := by
      by_contra! hh
      have he : (bad r).card=0 := by omega
      rw [he,mul_zero] at hsbad; omega
    obtain ⟨p,hp⟩ := card_pos.mp hbr
    have hr : r+j ≤ T := (mem_filter.mp hp).2.1
    let u := (bad r).image (seg r j)
    have hus : u ⊆ pool r := image_subset_image (filter_subset ..)
    have hu (q) (hq : q ∈ u) : M < (fib u ends (ends q)).card := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; obtain ⟨_,_,h⟩ := mem_filter.mp hp
      refine lt_of_lt_of_le h (card_le_card ?_); intro a ha
      obtain ⟨haa,heq⟩ := mem_fib.mp ha; obtain ⟨v,hv,rfl⟩ := mem_image.mp haa
      exact mem_fib.mpr ⟨mem_image_of_mem _ (show v ∈ bad r from mem_filter.mpr ⟨hv,hr,heq ▸ h⟩),heq⟩
    have hcnt : (bad r).card ≤ u.card * (K*d)^(T-j) := by
      refine fibers_le (f := seg r j) (fun _ hp => mem_image_of_mem _ hp) (fun q _ => ?_)
      exact factor_count (fun v => (hdeg v).2) _ (fun p hp => hw _ (mem_filter.mp (mem_fib.mp hp).1).1) _ _ hr _ (fun _ hp => (mem_fib.mp hp).2)
    apply hfree (hheavy V G d hn hd₂ (fun v => (hdeg v).2) u (fun v => c v - r)
      (fun q hq => by obtain ⟨p,hp,rfl⟩ := mem_image.mp (hus hq); exact (hw _ hp).seg hr)
      ((hl.seg hr).mono hus) (hf.seg hus hr) ?_ hu)
    apply Nat.le_of_mul_le_mul_right (c := d^(T-j)) _ (pow_pos hdpos _)
    calc Fintype.card V * d^j * d^(T-j) = Fintype.card V * d^T := by rw [mul_assoc,← pow_add,show j+(T-j)=T by omega]
         _ ≤ B * ((2*(T+1))*(u.card * (K*d)^(T-j))) := hdense.trans (Nat.mul_le_mul_left _ (hsbad.trans (Nat.mul_le_mul_left _ hcnt)))
         _ = _ := by dsimp only [H]; rw [mul_pow]; ring
  refine ⟨t,c,fun _ hp => hw _ (ht hp),hl.mono ht,?_,hdense.trans ((Nat.mul_le_mul_left B hsize).trans_eq (by ring))⟩
  intro r i hri hi xy
  by_cases he : i = j
  · subst i
    by_cases hn : (fib (t.image (seg r j)) ends xy).Nonempty
    · obtain ⟨q,hq⟩ := hn; obtain ⟨him,hxy⟩ := mem_fib.mp hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp him
      have hM : (fib (pool r) ends xy).card ≤ M := by
        by_contra! hh; exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),mem_filter.mpr ⟨ht hp,hri,hxy ▸ hh⟩⟩)
      exact (card_le_card (fib_mono (image_subset_image ht) _ _)).trans (hM.trans (le_max_right _ _))
    · simp [not_nonempty_iff_eq_empty.mp hn]
  · exact ((hf.mono ht) r i hri (by omega) xy).trans (le_max_left _ _)

theorem abundant_of_heavy {P : Pattern} {k K : ℕ}
    (heavy : ∀ j, 2 ≤ j → j ≤ k+1 → ∀ A B, Heavy P k j K A B) : Abundant P k K (k+1) := by
  suffices h : ∀ j ≤ k, Abundant P k K (j+1) from h k le_rfl
  intro j hj; induction j with
  | zero => exact abundant_one ..
  | succ j ih => exact abundant_step (by omega) (by omega) (ih (by omega)) (heavy _ (by omega) (by omega))

end
end E571.Up
