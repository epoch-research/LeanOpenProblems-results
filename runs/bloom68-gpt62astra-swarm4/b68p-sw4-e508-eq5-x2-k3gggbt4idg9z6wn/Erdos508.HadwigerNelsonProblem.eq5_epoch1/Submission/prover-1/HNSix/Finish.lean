import Submission.HNSix.Collapse
import Submission.HNSix.DiskPacking
import Submission.HNSix.Fill
import Submission.HNSix.FinishDefs

/-! The final degree argument, retaining names of cluster vertices across different marks. -/
namespace HNSix.Degree
noncomputable section
open Set Metric MeasureTheory
open scoped Classical

private lemma complement_pair {s t : Finset H} (hs : s.card = 3) (ht : t.card = 3)
    {a b : H} (hn : a ≠ b) (has : a ∈ s) (hat : a ∈ t) (hbs : b ∈ s) (hbt : b ∈ t) :
    ∃ i, i ∉ s ∧ i ∉ t := by
  have hp : ({a,b} : Finset H) ⊆ s ∩ t := by
    intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [*]
  have hh := Finset.card_le_card hp
  have hu := Finset.card_union_add_card_inter s t
  have hu' : s ∪ t ≠ Finset.univ := by
    intro he; rw [he,hs,ht] at hu; simp [hn,H] at hh hu; omega
  contrapose! hu'; ext i; simp; tauto

private lemma touching_core {a b δ : ℝ} {x y : ℂ} (hx : x ∈ Core a) (hd : dist x y ≤ δ)
    (h : b + δ ≤ a) : y ∈ Core b := by
  rw [Complex.dist_eq] at hd
  have hr := abs_le.mp <| (Complex.abs_re_le_norm (x-y)).trans hd
  have hi := abs_le.mp <| (Complex.abs_im_le_norm (x-y)).trans hd
  simp only [Complex.sub_re] at hr; simp only [Complex.sub_im] at hi
  simp only [Core,Complex.mem_reProdIm,mem_Icc] at hx ⊢
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hx
  exact ⟨⟨by linarith [hr.2],by linarith [hr.1]⟩,by linarith [hi.2],by linarith [hi.1]⟩

private lemma coeff_gives_triangle {C : Lens.Chain} {a b : H} (h : Lens.coeff C a b ≠ 0) :
    ∃ t ∈ C, a ≠ b ∧ a ∈ t ∧ b ∈ t := by
  obtain ⟨t,ht,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ t ∈ C,
    (if a ≠ b ∧ a ∈ t ∧ b ∈ t then (1:Bit) else 0) ≠ 0 from h)
  exact ⟨t,ht,by by_contra hh; simp [hh] at hc⟩

variable {I : Type*} [Fintype I] {K : I → Set ℂ} {hue : I → H} {p : I → ℂ} {W : ℂ → H → H → Prop} {F : H → Set ℂ}

private theorem chooseFaces (m : RawMesh I K hue p W) (D : FinishData K hue p F W) :
    ∃ C : ℂ → Lens.Chain, ∀ x ∈ m.marks,
      (∀ t ∈ C x, t.card = 3) ∧ (∀ i j, Lens.coeff (C x) i j = m.edge x i j) ∧
        (x ∈ Core 1 → ∀ t ∈ C x, GoodFace F W x t) := by
  classical
  have build (x : ℂ) (hx : x ∈ m.marks) :
      ∃ C : Lens.Chain, (∀ t ∈ C, t.card = 3) ∧ (∀ i j, Lens.coeff C i j = m.edge x i j) ∧
        (x ∈ Core 1 → ∀ t ∈ C, GoodFace F W x t) := by
    by_cases hd : x ∈ Core 1
    · obtain ⟨C,hC,he⟩ := D.localFill x (m.edge x) (m.edge_symm x) (m.edge_diag x) (m.edge_even D.uniqueHue hx) (by
        intro a b hab
        obtain ⟨i,j,hi,hj,rfl,rfl,hij,-,-⟩ := m.edge_spec hab
        have hne : hue i ≠ hue j := by
          intro h; have := D.uniqueHue x i j hi hj h; subst j; exact hij (m.diag x i)
        exact ⟨D.clusterHue i hi,D.clusterHue j hj,hne,m.noWeak x hx hd i j hij⟩)
      refine ⟨C,fun t ht => (hC t ht).1,he,fun _ t ht => ⟨(hC t ht).1,?_,?_⟩⟩
      · intro a ha; obtain ⟨b,hb,hn⟩ := Finset.exists_mem_ne (show 1 < t.card by rw [(hC t ht).1]; decide) a
        exact ((hC t ht).2 a ha b hb hn.symm).1
      · exact fun i hi j hj hne => ((hC t ht).2 i hi j hj hne).2.2.2
    · obtain ⟨C,hC,he⟩ := fills_full_active (Finset.univ : Finset H) (m.edge x) (m.edge_symm x)
          (m.edge_diag x) (m.edge_even D.uniqueHue hx) (fun i j h => ⟨Finset.mem_univ _,Finset.mem_univ _,
            fun e => h (e ▸ m.edge_diag x j)⟩)
      exact ⟨C,fun t ht => (hC t ht).1,he,fun h => (hd h).elim⟩
  exact ⟨fun x => if hx : x ∈ m.marks then (build x hx).choose else ∅,
    fun x hx => by simpa only [dif_pos hx] using (build x hx).choose_spec⟩

private lemma pos_near (D : FinishData K hue p F W) (x : ℂ) (a : H) :
    dist (position K hue p x a) x ≤ 0.578 := by
  cases h : locate K hue x a with
  | none => norm_num [position,h]
  | some i => simpa [position,h] using D.near i x (locate_spec h).1

/-- The perimeter of a coupled excision cannot carry square degree one under the strong face,
component, and spacing conditions. This is a contradiction, not just a bound on an isolated chain. -/
theorem finish_impossible (m : RawMesh I K hue p W) (D : FinishData K hue p F W) : False := by
  classical
  obtain ⟨C,hC⟩ := chooseFaces m D
  let r := position K hue p
  let region (x : ℂ) := Lens.oddRegion (C x) (r x)
  let charged (x : ℂ) := Lens.charged (C x)
  let centers := m.marks.filter (fun x => x ∈ Core 4 ∧ (C x).Nonempty)
  have spec {x} (hx : x ∈ centers) := Finset.mem_filter.mp hx
  have crowded {x y : ℂ} (h : dist x y ≤ 2) (hx : x ∈ Core 4) : y ∈ Core 1 := touching_core hx h (by norm_num)
  have faces {x} (hx : x ∈ centers) {t : Finset H} (ht : t ∈ C x) : GoodFace F W x t :=
    (hC x (spec hx).1).2.2 (crowded (by simp) (spec hx).2.1) t ht
  apply packing_impossible (s := centers) (q := charged) (A := region)
  · exact fun x hx => m.inSquare x (spec hx).1
  · intro i x hx y hy hne hi hj
    obtain ⟨t,ht,hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨s,hs,hj⟩ := Finset.mem_biUnion.mp hj
    exact D.sep x y hne t s (faces hx ht) (faces hy hs) ⟨i,Finset.mem_compl.mp hi,Finset.mem_compl.mp hj⟩
  · intro q hq
    obtain ⟨x,hx,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((m.degreeOne q hq).trans_ne one_ne_zero)
    rw [← m.edge_ray D.uniqueHue hx q] at hs
    have bit : ∀ z : Bit, z ≠ 0 → z = 1 := by decide
    have hr : q ∈ region x := (mem_oddRegion_ray (C x) (r x) q).mpr (by
      simpa only [(hC x hx).2.1] using bit _ hs)
    have hball : q ∈ closedBall x (0.578 : ℝ) := by
      apply convexHull_min (𝕜 := ℝ) (s := (r x) '' (Lens.oddGraph (C x)).support) _ (convex_closedBall x _)
        (Lens.oddRegion_subset_hull (hC x hx).1 (r x) hr)
      exact fun z ⟨i,_,h⟩ => h ▸ mem_closedBall.mpr (pos_near D x i)
    have he : (C x).Nonempty := by
      by_contra h
      have hh := Finset.not_nonempty_iff_eq_empty.mp h
      have falseEq := (mem_oddRegion_ray (C x) (r x) q).mp hr
      simp [hh,Lens.coeff] at falseEq
    exact mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,touching_core hq (mem_closedBall.mp hball) (by norm_num),he⟩,hr⟩
  · intro x hx
    obtain ⟨hxm,hxd,hne⟩ := spec hx
    refine (Lens.chargedOddRegion_volume (x := x) (p := r x) (hC x hxm).1 hne ?_).le
    refine ⟨pos_near D x,?_⟩
    intro a b hab
    have hab' : Lens.coeff (C x) a b ≠ 0 := (show Lens.coeff (C x) a b = 1 from hab).trans_ne one_ne_zero
    obtain ⟨t,ht,habne,ha,hb⟩ := coeff_gives_triangle hab'
    rw [(hC x hxm).2.1] at hab'
    obtain ⟨i,j,hix,hjx,ei,ej,hij,rea,reb⟩ := m.edge_spec hab'
    obtain ⟨y,hy,hneq,hiyj⟩ := m.cancel x hxm hxd i j hij
    obtain ⟨hiy,hjy⟩ := m.incident y hy i j hiyj
    have dy : dist x y ≤ 2 := by
      have d1 := D.near i x hix; have d2 := D.near i y hiy; rw [dist_comm] at d1
      linarith [dist_triangle x (p i) y]
    have hed : Lens.coeff (C y) a b ≠ 0 := by
      rw [(hC y hy).2.1,← ei,← ej,m.edge_inc D.uniqueHue hiy hjy]; exact hiyj
    obtain ⟨s,hs,-,has,hbs⟩ := coeff_gives_triangle hed
    have qx := faces hx ht
    have qy := (hC y hy).2.2 (crowded dy hxd) s hs
    obtain ⟨z,hzt,hzs⟩ := complement_pair qx.1 qy.1 habne ha has hb hbs
    have hu := D.sameCluster i x hix y hiy ⟨t,qx⟩ ⟨s,qy⟩
    have hl := D.sep x y hneq.symm t s qx qy ⟨z,hzt,hzs⟩
    exact ⟨y,hu.antisymm hl,by simpa only [r,rea] using D.near i y hiy,by simpa only [r,reb] using D.near j y hjy⟩

end
end HNSix.Degree
