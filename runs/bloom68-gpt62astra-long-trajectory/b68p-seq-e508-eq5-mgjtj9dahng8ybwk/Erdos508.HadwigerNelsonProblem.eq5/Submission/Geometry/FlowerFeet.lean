import Submission.Geometry.FlowerBasic

/-! # The six exact triples at the feet of a switch flower

Two independent choices on the parent rim put the sum of the two directions
in transverse shadows of both parent bits. Upper semicontinuity then gives a
third name at the limiting sum.
-/

namespace Erdos508.Geometry.Flower
open Set Filter Topology

variable {C : Cover} {x : ℂ} {a b : Fin 5}

private theorem third_at_sum (hs : C.Shadows) (hb : C.BinaryLaw) (hab : a ≠ b)
    (hp : C.PairAt a b x) {q r : Circle} (ha : Hit C x q a) (hb' : Hit C x r b)
    (hqr : (star (q : ℂ) * (r : ℂ)).im ≠ 0) :
    ∃ c ∈ C.L (x + (q : ℂ) + (r : ℂ)), c ≠ a ∧ c ≠ b := by
  have csum : Continuous (fun z : Circle × Circle => x + (z.1 : ℂ) + (z.2 : ℂ)) := by fun_prop
  have cdet : Continuous (fun z : Circle × Circle => (star (z.1 : ℂ) * (z.2 : ℂ)).im) := by fun_prop
  have hup : ∀ᶠ z : Circle × Circle in 𝓝 (q,r),
      C.L (x + (z.1 : ℂ) + (z.2 : ℂ)) ⊆ C.L (x + (q : ℂ) + (r : ℂ)) :=
    (csum.tendsto (q,r)).eventually (C.upper (x + (q : ℂ) + (r : ℂ)))
  have htr : ∀ᶠ z : Circle × Circle in 𝓝 (q,r), (star (z.1 : ℂ) * (z.2 : ℂ)).im ≠ 0 :=
    (cdet.tendsto (q,r)).eventually_ne hqr
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp (hup.and htr)
  have htrue : ∀ᶠ _s in residual Circle, True := .of_forall fun _ => trivial
  obtain ⟨s, ⟨_, _, hsa⟩, hsS⟩ := ((hb.approx hab hp q ha _ htrue).and_eventually
    (show ∀ᶠ s in 𝓝 q, s ∈ S from hS)).exists
  obtain ⟨t, ⟨_, _, htb⟩, htT⟩ := ((hb.approx hab.symm hp.symm r hb' _ htrue).and_eventually
    (show ∀ᶠ t in 𝓝 r, t ∈ T from hT)).exists
  obtain ⟨hl, ht⟩ := hST (show (s,t) ∈ S ×ˢ T from ⟨hsS,htT⟩)
  have ht' : (star (t : ℂ) * (s : ℂ)).im ≠ 0 := by
    intro he
    apply ht
    change (star (s : ℂ) * (t : ℂ)).im = 0
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at he ⊢
    linarith
  obtain ⟨c, hc⟩ := C.nonempty (x + (s : ℂ) + (t : ℂ))
  refine ⟨c, hl hc, ?_, ?_⟩
  · intro hca; subst a
    exact hs x s t c hsa (Circle.norm_coe t) ht hc
  · intro hcb; subst b
    exact hs x t s c htb (Circle.norm_coe s) ht' (by rwa [add_right_comm])

/-- All feet contain the exterior pair of the parent and exactly one more name. -/
theorem foot_lists (hs : C.Shadows) (hb : C.BinaryLaw) (ht : C.TripleRims)
    (hcap : ∀ y, (C.L y).card ≤ 3) {u : Circle} (h : C.FlipsAt x u) :
    ∃ a b : Fin 5, a ≠ b ∧ ∃ c : Fin 6 → Fin 5, ∀ i,
      c i ≠ a ∧ c i ≠ b ∧ C.L (foot x u i) = {a,b,c i} := by
  obtain ⟨a,b,hab,hcomp⟩ := exterior_pair h.1
  have hp := ht hab hcomp
  have habsub : ({a,b} : Mask) ⊆ C.L (x + (u : ℂ)) := hcomp ▸ h.2
  have hall (i : Fin 6) := both_hex hb hab hp (u := u) ⟨habsub (by simp), habsub (by simp)⟩ i
  refine ⟨a,b,hab, ?_⟩
  have hextra (i : Fin 6) : ∃ c ∈ C.L (foot x u i), c ≠ a ∧ c ≠ b := by
    rw [← foot_sum]
    exact third_at_sum hs hb hab hp (hall (i+5)).1 (hall (i+1)).2 (trans_neighbors u i)
  choose c hc hca hcb using hextra
  refine ⟨c, fun i => ⟨hca i, hcb i, ?_⟩⟩
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · exact Finset.insert_subset (hall i).1 (Finset.insert_subset (hall i).2
      (Finset.singleton_subset_iff.mpr (hc i)))
  · simpa [hab, (hca i).symm, (hcb i).symm] using hcap (foot x u i)

end Erdos508.Geometry.Flower
