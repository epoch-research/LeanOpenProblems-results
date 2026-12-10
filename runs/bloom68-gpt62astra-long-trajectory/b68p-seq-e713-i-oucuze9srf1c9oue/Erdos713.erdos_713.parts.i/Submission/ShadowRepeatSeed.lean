import Submission.ShadowRepeatFrame

/-! The deterministic finite seed lemma. No compactness or limiting linear
space is used: all multiplicity losses are counted in one common label pool. -/
namespace Shadow713.Trace.Repeat
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

/-- Inside a red ten-set, pin a pair. Each of the eight remaining entries
costs at most `2 δ k` of its labels. -/
theorem seed_pool {k δ : ℝ} (h : T.AtScale k δ) {X L : Finset P} (hc : Clean T X)
    (hl : L ⊆ X) (hn : L.card = 10) (hr : RedClique T L) :
    (1-17*δ)*k ≤ (T.mult L : ℝ) := by
  obtain ⟨p,hp⟩ := pick (s := L) (n := 3) (by omega)
  let a := p 0; let b := p 1
  have hab : a ≠ b := p.injective.ne (by decide)
  have hpair : {a,b} ⊆ L := insert_subset (hp 0) (singleton_subset_iff.mpr (hp 1))
  have hpair' : T.pool {p 0,p 1,p 2} ⊆ T.pool {a,b} := pool_anti T (by simp [a,b])
  have hlo : (1-δ)*k ≤ ((T.pool {a,b}).card : ℝ) :=
    (clique_high T h hc hl hn hr p p.injective hp).trans (by exact_mod_cast card_le_card hpair')
  have hmiss (x) (hx : x ∈ L \ {a,b}) : ((misses T (T.pool {a,b}) x).card : ℝ) ≤ 2*δ*k := by
    obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
    simp only [mem_insert,mem_singleton,not_or] at hout
    let z : Fin 3 → P := ![a,b,x]
    have hz : Injective z := inj_three hab (Ne.symm hout.1) (Ne.symm hout.2)
    have hzl (i) : z i ∈ L := by fin_cases i; exacts [hp 0,hp 1,hx]
    exact misses_le T h hab Subset.rfl (clique_high T h hc hl hn hr z hz hzl)
  have hb := pool_lower T (s := L) hmiss (by
    intro l hm hall x hx
    by_cases he : x ∈ ({a,b} : Finset P)
    · exact mem_pool.mp hm he
    · exact hall x (mem_sdiff.mpr ⟨hx,he⟩))
  rw [card_sdiff_of_subset hpair,card_pair hab,hn] at hb
  norm_num at hb; linarith only [hb,hlo]

/-- With at most two exceptions, every `s` of the clean sample has large
common multiplicity. Taking `s = X \\ E` gives the full simultaneous pool;
taking `|s| = 3` only incurs the constant loss `23 δ k`. -/
theorem seed_collapse {k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (h : T.AtScale k δ)
    {X L : Finset P} (hc : Clean T X) (hl : L ⊆ X) (hn : L.card = 10) (hr : RedClique T L) :
    ∃ E : Finset P, E.card ≤ 2 ∧ ∀ s ⊆ X \ E,
      (1-(17+2*(s.card : ℝ))*δ)*k ≤ T.mult s := by
  let E := X.filter fun x ↦ 2*δ*k < ((misses T (T.pool L) x).card : ℝ)
  have out (x) (hx : x ∈ E) : x ∉ L := by
    intro hxl
    have hz : misses T (T.pool L) x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro l hl
      obtain ⟨hl,hm⟩ := mem_filter.mp hl; exact hm (mem_pool.mp hl hxl)
    have := (mem_filter.mp hx).2; rw [hz,card_empty,Nat.cast_zero] at this
    exact this.not_ge (by positivity)
  have he : E.card ≤ 2 := by
    by_contra! hh
    obtain ⟨z,hz⟩ := pick (s := E) (show 3 ≤ E.card by omega)
    have hx (i) := (mem_filter.mp (hz i)).1
    choose F hf hmiss using fun i ↦ weak_cover T h hc hl hn hr (hx i) (out _ (hz i)) (mem_filter.mp (hz i)).2
    exact no_three_weak T hc hl hn z hx (fun i ↦ out _ (hz i)) F hf hmiss
  refine ⟨E,he,?_⟩
  intro s hs
  have hmiss (x) (hx : x ∈ s) : ((misses T (T.pool L) x).card : ℝ) ≤ 2*δ*k := by
    obtain ⟨hx',hn⟩ := mem_sdiff.mp (hs hx)
    exact le_of_not_gt fun hlt ↦ hn (mem_filter.mpr ⟨hx',hlt⟩)
  have hh := pool_lower T (s := s) hmiss (fun _ _ h ↦ h)
  have hpool := seed_pool T h hc hl hn hr
  unfold Trace.mult at hpool
  linarith only [hh,hpool]

end
end Shadow713.Trace.Repeat
