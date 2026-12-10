import Submission.GridSubset
import Submission.RealGridTouch
import Submission.RadiusFibers
import Submission.GridIncidence

/-! # Uniform trace summation across all proper, regular circle correspondences -/
noncomputable section
open Polynomial Finset Classical
namespace Erdos104.RadiusPair

private lemma heavy_reps {α β : Type*} [DecidableEq β] (S : Finset α) (k : α→β) (w : α→ℕ) (M : ℕ)
    (h : ∀c, (S.filter (k · = c)).card≤M) : ∃T⊆S, Set.InjOn k ↑T ∧ (∑ u∈S,w u)≤M*(∑u∈T,w u) := by
  classical
  obtain h0|⟨d,hd⟩ := S.eq_empty_or_nonempty; · exact ⟨∅,empty_subset _,by simp,by simp [h0]⟩
  let U := S.image k
  let Q x := S.filter (k · = x)
  have hne x (hx:x∈U) : (Q x).Nonempty := by obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; exact ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  let f x := if H : x∈U then ((Q x).exists_max_image w (hne x H)).choose else d
  have H x (hx:x∈U) : f x ∈ Q x ∧ ∀u∈Q x,w u≤w (f x) := by simp only [f,dif_pos hx]; exact ((Q x).exists_max_image w (hne x hx)).choose_spec
  have hf {x} (hx:x∈U) : k (f x) = x := (mem_filter.mp (H x hx).1).2
  refine ⟨U.image f,?_,?_,?_⟩
  · intro v hv; obtain ⟨x,hx,rfl⟩ := mem_image.mp hv; exact (mem_filter.mp (H _ hx).1).1
  · intro v hv W hW hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hv; obtain ⟨y,hy',rfl⟩ := mem_image.mp hW
    rw [hf hx,hf hy'] at hy; rw [hy]
  · have hfinj : Set.InjOn f U := fun a ha b hb h => (hf ha).symm.trans ((congrArg k h).trans (hf hb))
    rw [sum_image hfinj,Finset.mul_sum,←sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem k hu) w]
    apply sum_le_sum; intro x hx
    exact (sum_le_sum ((H x hx).2)).trans (by simpa [Q] using Nat.mul_le_mul_right (w (f x)) (h x))

/-- Interface realized by a half-angle chart. -/
def Chart (A : Finset ℂ) := ∃e:ℂ→ℝ,Set.InjOn e A ∧ ∀s q:Site, ∃W:ℝ[X][X], W≠0 ∧ W.natDegree≤8 ∧ (Bivariate.swap W).natDegree≤8 ∧
    ∀x∈A,∀y∈A, (s.H q).evalEval x y=0 → W.evalEval (e x) (e y)=0

namespace Site
variable {A : Finset ℂ}

private lemma distinct_traces (hcA : Chart A) (hA : ∀x∈A,x≠0) (S : Finset (Site×Site)) (b : ℕ) (hb:0<b)
    (hir : ∀u∈S,Irreducible ((u.1.H u.2).map π₀)) (hc:Set.InjOn code S) :
    (∑u∈S,(trace A u).card) ≤ S.card * ((A.card/b+1)*9216) * 128 + (A.card/b+1)^2*((b^2)^129*b^2) := by
  classical
  obtain ⟨e,he,W⟩ := hcA
  let B := A.image e
  let G := RankGrid.partition B b hb
  let bin (v:ℂ × ℂ) := (G.bin (e v.1),G.bin (e v.2))
  let I := G.I ×ˢ G.I
  have hb0 (v) (hv:v∈A×ˢA) : bin v∈I := by obtain ⟨h1,h2⟩ := mem_product.mp hv; exact mem_product.mpr ⟨G.index _ (mem_image_of_mem _ h1),G.index _ (mem_image_of_mem _ h2)⟩
  have Gsmall (i) (hi:i∈I) : ((A×ˢA).filter (bin · = i)).card≤b^2 := by
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    let Q j := B.filter (G.bin · =j)
    have hq (j) (hj:j∈G.I) := G.small j hj
    apply (card_le_card_of_injOn (fun v:ℂ × ℂ => (e v.1,e v.2)) (t:=Q i.1 ×ˢ Q i.2) ?_ ?_).trans
      (by simpa only [card_product,sq] using Nat.mul_le_mul (hq _ hi) (hq _ hj))
    · intro v hv; obtain ⟨hv,hb⟩ := mem_filter.mp hv; obtain ⟨hx,hy⟩ := mem_product.mp hv
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem e hx,congrArg Prod.fst hb⟩,mem_filter.mpr ⟨mem_image_of_mem e hy,congrArg Prod.snd hb⟩⟩
    · intro v hv w hw h; obtain ⟨hv₁,hv₂⟩ := mem_product.mp (mem_filter.mp hv).1; obtain ⟨hw₁,hw₂⟩ := mem_product.mp (mem_filter.mp hw).1
      exact Prod.ext (he hv₁ hw₁ (congrArg Prod.fst h)) (he hv₂ hw₂ (congrArg Prod.snd h))
  have ht (u) (_:u∈S) : ((trace A u).image bin).card≤G.I.card*9216 := by
    obtain ⟨f,hf,hy,hx,hfP⟩ := W u.1 u.2
    have H := RankGrid.touch_bound G 8 hf hy (fun i => (RankGrid.deg_coeff f i).trans hx)
    rw [show G.I.card*9216=G.I.card*(4*(8+8)+2*(8+8)^2)*(8+8) by ring]
    apply (card_le_card ?_).trans H
    intro j hj; obtain ⟨w,hw,rfl⟩ := mem_image.mp hj; obtain ⟨hAB,z,_,h1,h2⟩ := mem_trace.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hAB
    exact mem_filter.mpr ⟨hb0 _ hAB,e w.1,G.supports _ (mem_image_of_mem _ hx),e w.2,G.supports _ (mem_image_of_mem _ hy),hfP _ hx _ hy (u.1.eqn_zero u.2 h1 h2)⟩
  have htr (u) (_:u∈S) : trace A u ⊆ A×ˢA := fun w hw => (mem_trace.mp hw).1
  have hover (u) (hu:u∈S) (v) (hv:v∈S) (h:u≠v) := trace_overlap hA u v (hir _ hu) (hir _ hv) (fun eq => h (hc hu hv eq))
  apply (gridIncidence_subset_bound (A×ˢA) S I bin (trace A) 128 (b^2) (G.I.card*9216) hb0 Gsmall htr ht hover).trans
  have hI : G.I.card≤A.card/b+1 := G.card_le.trans (Nat.add_le_add_right (Nat.div_le_div_right card_image_le) _)
  dsimp only [I]; rw [card_product,sq (A.card/b+1)]; gcongr

private lemma trace_le (hA : ∀x∈A,x≠0) (u:Site×Site) : (trace A u).card≤A.card*4 := by
  have H (x) (hx:x∈A) : (row A u.1 x ×ˢ row A u.2 x).card≤4 := by rw [card_product]; exact Nat.mul_le_mul (u.1.row_le_two A (hA _ hx)) (u.2.row_le_two A (hA _ hx))
  exact card_biUnion_le.trans (by simpa using sum_le_sum H)

/-- Proper regular site compositions; the exceptional discriminant coincidences are linear in the number of sites. -/
lemma trace_total (hcA : Chart A) (hA : ∀x∈A,x≠0) (B : Finset Site) (b:ℕ) (hb:0<b)
    (hD:∀s∈B,∀q∈B,s.R=q.R) (hP:∀s∈B,s.p*s.P+s.R≠2) (hk:Set.InjOn Site.p B) :
    (∑u∈B.offDiag,(trace A u).card)≤ 4*B.card * (A.card*4) + 128*(B.card^2 * ((A.card/b+1)*9216) * 128 + (A.card/b+1)^2*((b^2)^129*b^2)) := by
  classical
  let good (u:Site×Site) := delta u.1.R u.1.p u.1.P u.2.p≠0
  let S := B.offDiag.filter good
  let T := B.offDiag.filter (fun u => ¬good u)
  have hsub (u) (hu : u∈S) := mem_offDiag.mp (mem_filter.mp hu).1
  have hir (u) (hu:u∈S) := u.1.irreducible_H u.2 (hD _ (hsub u hu).1 _ (hsub u hu).2.1) (mem_filter.mp hu).2 (hP _ (hsub u hu).2.1)
  have hcode (c) : (S.filter (code · = c)).card≤128 := by
    apply code_fiber
    · intro u hu v hv he; have H := hsub _ (mem_filter.mp hu).1; have V := hsub _ (mem_filter.mp hv).1
      exact Prod.ext (hk H.1 V.1 (congrArg Prod.fst he)) (hk H.2.1 V.2.1 (congrArg Prod.snd he))
    · intro u hu; exact hir u (mem_filter.mp hu).1
    · intro u hu v hv; exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  obtain ⟨V,hV,hi,hsum⟩ := heavy_reps S code (fun u => (trace A u).card) 128 hcode
  have hcard : V.card≤B.card^2 := by
    refine (card_le_card hV).trans ((card_filter_le ..).trans ?_)
    apply (card_le_card (t:=B×ˢB) (fun u hu => mem_product.mpr ⟨(mem_offDiag.mp hu).1,(mem_offDiag.mp hu).2.1⟩)).trans (by simp [sq])
  have hS := hsum.trans (Nat.mul_le_mul_left _ (distinct_traces hcA hA V b hb (fun u hu => hir u (hV hu)) hi))
  have hT : T.card≤4*B.card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) (fun u hu => (mem_offDiag.mp (mem_filter.mp hu).1).1) 4
    intro s hs
    apply (card_le_card_of_injOn (fun u:Site×Site => u.2.p) ?_ ?_).trans (s.delta_roots (B.image Site.p))
    · intro u hu; obtain ⟨h,he⟩ := mem_filter.mp hu; obtain ⟨h,hb⟩ := mem_filter.mp h
      have hh : delta u.1.R u.1.p u.1.P u.2.p=0 := not_ne_iff.mp hb
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_offDiag.mp h).2.1,he ▸ hh⟩
    · intro u hu v hv h; obtain ⟨hu,he⟩ := mem_filter.mp hu; obtain ⟨hv,he'⟩ := mem_filter.mp hv
      exact Prod.ext (he.trans he'.symm) (hk (mem_offDiag.mp (mem_filter.mp hu).1).2.1 (mem_offDiag.mp (mem_filter.mp hv).1).2.1 h)
  have hTb : (∑u∈T,(trace A u).card)≤4*B.card*(A.card*4) := (sum_le_sum (fun u (_:u∈T) => trace_le hA u)).trans (by simpa using Nat.mul_le_mul_right (A.card*4) hT)
  have H := sum_filter_add_sum_filter_not (s:=B.offDiag) (p:=good) (fun u => (trace A u).card)
  rw [←H,add_comm]; apply Nat.add_le_add hTb (hS.trans ?_); gcongr

end Site
end Erdos104.RadiusPair
