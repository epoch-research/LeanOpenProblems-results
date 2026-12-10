import Submission.Construction.PBase

/-! # Induction order, budget inheritance, and the first oriented light bound -/
namespace PP.PL
open Finset SimpleGraph
noncomputable section
open Classical

theorem budget_sub {T : Page} {β : ℝ} (hB : T.Budget β) {i j : ℕ}
    (h₁ : T.lo ≤ i) (h₂ : j ≤ T.hi) : (T.sub i j).Budget β :=
  fun u v hu huv hv => hB u v (le_trans h₁ hu) huv (le_trans hv h₂)

theorem p_sub_lt {T : Page} {i j : ℕ} (h₁ : T.lo ≤ i) (hij : i < j)
    (h₂ : j ≤ T.hi) (h₃ : T.lo < i ∨ j < T.hi) : (T.sub i j).p < T.p := by
  have hs : (T.sub i j).hubs ⊆ T.hubs := Ico_subset_Ico h₁ h₂
  have := sum_le_sum_of_subset_of_nonneg (f := T.m) hs (by intros; omega)
  change j-i-1 + ∑ x ∈ (T.sub i j).hubs, T.m x < T.hi-T.lo-1 + ∑ x ∈ T.hubs, T.m x
  omega

def dropArm (T : Page) (g : ℕ) : Page := { T with m := fun i => if i = g then T.m i-1 else T.m i }

private theorem arm_sums (T : Page) (g : ℕ) (hm : 0 < T.m g) (S : Finset ℕ) :
    (∑ i ∈ S, (dropArm T g).m i) + (if g ∈ S then 1 else 0) = ∑ i ∈ S, T.m i := by
  classical
  have hi (i) : (dropArm T g).m i + (if i=g then 1 else 0) = T.m i := by
    by_cases h : i=g
    · subst i; simp [dropArm]; omega
    · simp [dropArm,h]
  simpa [sum_add_distrib] using Finset.sum_congr (s₁ := S) rfl (fun i _ => hi i)

theorem dropArm_p (T : Page) {g : ℕ} (hg : g ∈ T.hubs) (hm : 0 < T.m g) :
    (dropArm T g).p + 1 = T.p := by
  have h := arm_sums T g hm T.hubs
  simp only [if_pos hg] at h
  change T.hi-T.lo-1 + (∑ i ∈ T.hubs, (dropArm T g).m i) + 1 = _
  rw [Nat.add_assoc,h]; rfl

theorem budget_dropArm {T : Page} {β : ℝ} (hB : T.Budget β) (hkβ : β * T.k ≤ 1)
    {g : ℕ} (hm : 0 < T.m g) : (dropArm T g).Budget β := by
  intro i j hlo hij hhi
  have h := hB i j hlo hij hhi
  let U := T.sub i j
  let W := (dropArm T g).sub i j
  change (W.p : ℝ) ≤ β * W.e
  change (U.p : ℝ) ≤ β * U.e at h
  have he : W.e = j-i + T.k*W.p := rfl
  have he' : U.e = j-i + T.k*U.p := rfl
  rw [he] ; rw [he'] at h
  by_cases hg : g ∈ U.hubs
  · have hp : W.p+1 = U.p := dropArm_p U hg hm
    rw [← hp] at h
    push_cast at h ⊢; nlinarith only [h,hkβ]
  · have hh := arm_sums T g hm U.hubs
    simp only [if_neg hg,add_zero] at hh
    have hp : W.p = U.p := congrArg (fun a => j-i-1 + a) hh
    rwa [hp]

/-- Summing only on the centre side: no loss of a factor or unprescribed orientation. -/
theorem high_degree_side {n t : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : Proper G col) (b : Bool) (h : n*t < G.edgeFinset.card) :
    ∃ z, col z = b ∧ t ≤ G.degree z := by
  let L := univ.filter (fun x => col x = b)
  let R := univ.filter (fun x => col x ≠ b)
  have bip : G.IsBipartiteWith L R := by
    constructor
    · exact Set.disjoint_left.mpr (by simp [L,R])
    · intro x y hxy
      have hc := hcol hxy
      simp only [L,R,mem_coe,mem_filter,mem_univ,true_and]
      cases eb : b <;> cases ex : col x <;> cases ey : col y <;> simp_all
  by_contra! H
  have hl : ∑ x ∈ L, G.degree x ≤ L.card*t :=
    (sum_le_card_nsmul L _ t fun x hx => (H x (mem_filter.mp hx).2).le)
  rw [isBipartiteWith_sum_degrees_eq_card_edges bip] at hl
  have hLn : L.card ≤ n := by simpa using card_le_univ L
  exact (not_lt_of_ge (hl.trans (Nat.mul_le_mul_right t hLn))) h

/-- In the no-link case the page power is an oriented star. -/
theorem light_zero (T : Page) (hlo : T.lo<T.hi) (hp : T.p=0) (β : ℝ) (hb : 0≤β) :
    LightBound T β := by
  have hhi : T.hi=T.lo+1 := by have := hp; unfold Page.p at this; omega
  have H : T.hubs={T.lo} := by ext x; simp [Page.hubs,hhi]
  have hm : T.m T.lo = 0 := by simpa [Page.p,H,hhi] using hp
  have hlink : T.links=∅ := by simp [Page.links,hhi,H,hm]
  have hV : T.vertices = {Pos.direct T.lo, Pos.hub T.lo} := by
    simp [Page.vertices,Page.roots,Page.interiors,H,hm,hlink]
  have hE : T.edges = {(Pos.hub T.lo,Pos.direct T.lo)} := by simp [Page.edges,H,hlink]
  intro t ht K _ c hc
  let C := ((t:ℝ)+1)/c
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨1,one_pos,fun B => ⟨C,hC,1,?_⟩⟩
  intro n hn d hd G col hproper _ hden _ b
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnβ := Real.one_le_rpow hn' hb
  have hCd : C ≤ d := (le_mul_of_one_le_right hC.le hnβ).trans hd
  have hcC : c*C = (t:ℝ)+1 := by dsimp [C]; field_simp
  have hv := mul_le_mul_of_nonneg_left hCd hc.le
  rw [hcC] at hv
  have hed : n*t < G.edgeFinset.card := by
    exact_mod_cast (show (n:ℝ)*t < G.edgeFinset.card by nlinarith only [hden,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n),hn'])
  obtain ⟨z,hz,hdeg⟩ := high_degree_side G col hproper (!b) hed
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t) (β := ↥(G.neighborFinset z)) (by simpa only [Fintype.card_fin,Fintype.card_coe,G.card_neighborFinset_eq_degree] using hdeg)
  have adj (i : Fin t) : G.Adj z (f i).val := (G.mem_neighborFinset _ _).mp (f i).prop
  let g (i : Fin t) (x : Pos) := if x = .hub T.lo then (f i).val else z
  have gi (i j : Fin t) : (f i).val = (f j).val ↔ i=j :=
    ⟨fun h => f.injective (Subtype.ext h),fun h => h ▸ rfl⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i e he
    have heq : e=(Pos.hub T.lo, Pos.direct T.lo) := by simpa [hE] using he
    simpa [heq,g] using (adj i).symm
  · intro i j x hx y hy
    simp only [hV,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      simp [g,gi,(adj i).ne.symm,(adj j).ne]
  · intro i
    have hc' := hproper (adj i)
    cases b <;> cases h : col (f i).val <;> simp_all [g]

end
end PP.PL
