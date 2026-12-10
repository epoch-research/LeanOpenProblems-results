import Submission.NearGeomSignature

/-! A global finite signature count. Fixing the two outside fields already fixes
the target tag on every hidden common factor; the product uses the size of the
physical table alphabet at ONE tag, without a product of label radices. -/
noncomputable section
namespace Erdos66.Geom.Layout
open Finset
variable {A : Layout} {s t : ℕ}

def sigEnds (A : Layout) (s t n : ℕ) := (n % P A.M (A.sigLo s t), n / P A.M (A.sigHi s t))

open Classical in
theorem signature_image_card_le (near : A.Near s t) (S : Finset ℕ) (B : ℕ → ℕ)
    (hc : ∀ f ∈ Ico (A.sigLo s t) (A.sigHi s t), ∀ h < A.K f,
      ((range (A.M f)).image (A.tab f h)).card ≤ B f) :
    (S.image (A.signature s t)).card ≤ (S.image (A.sigEnds s t)).card *
      ∏ f ∈ Ico (A.sigLo s t) (A.sigHi s t), B f := by
  let L := A.sigLo s t; let H := A.sigHi s t; let I := Ico L H
  let T := fun b f => (range (A.M f)).image (A.tab f (digit A.K f b))
  let C := fun (b : ℕ) => I.pi (T b)
  let render := fun (v : ℕ × ℕ) (u : ∀ f ∈ I, Table) => (v.1,v.2,fun f =>
    if h : f ∈ I then u f h else fun _ _ _ => 0)
  let bucket := fun v => (C v.1).image (render v)
  let E := S.image (A.sigEnds s t)
  have hsub : S.image (A.signature s t) ⊆ E.biUnion bucket := by
    intro σ hσ; obtain ⟨n,hn,rfl⟩ := mem_image.mp hσ
    let u : ∀ f ∈ I, Table := fun f _ => A.tab f (digit A.K f n) (digit A.M f n)
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ hn,mem_image.mpr ⟨u,mem_pi.mpr ?_,?_⟩⟩
    · intro f hf
      obtain ⟨hl,hh⟩ := mem_Ico.mp hf
      have active := near.hidden_common ((le_max_left ..).trans hl) (hh.trans_le (min_le_left ..))
      have hlf : min (A.lo s) (A.lo t) ≤ L := le_trans (min_le_left ..) (le_trans
        (show A.lo s ≤ A.lowEd s by have := near.ws; unfold lowEd; omega) (le_max_left ..))
      have hd := near.tag_dvd (active.1.2.trans_le (le_max_left ..)) hlf
      have tagEq : digit A.K f (A.sigEnds s t n).1 = digit A.K f n := digit_eq_of_mod hd (Nat.mod_mod ..)
      exact mem_image.mpr ⟨_,mem_range.mpr (show digit A.M f n < A.M f from Nat.mod_lt _ (A.hM _)),
        congrArg (fun h => A.tab f h (digit A.M f n)) tagEq⟩
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rfl
      · rfl
      funext f
      dsimp only [render,signature]; by_cases hf : f ∈ I
      · rw [dif_pos hf,if_pos (mem_Ico.mp hf)]
      · rw [dif_neg hf,if_neg (fun h => hf (mem_Ico.mpr h))]
  have bound (v : ℕ × ℕ) : (bucket v).card ≤ ∏ f ∈ I, B f := by
    apply card_image_le.trans
    rw [show (C v.1).card = ∏ f ∈ I, (T v.1 f).card from card_pi ..]
    exact prod_le_prod' (fun f hf => hc f hf _ (Nat.mod_lt _ (A.hK f)))
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ v ∈ E, (bucket v).card := card_biUnion_le
    _ ≤ _ := by simpa [nsmul_eq_mul] using E.sum_le_card_nsmul _ _ (fun v _ => bound v)

open Classical in
theorem signature_range_card_le (near : A.Near s t) (N : ℕ) (B : ℕ → ℕ)
    (hc : ∀ f ∈ Ico (A.sigLo s t) (A.sigHi s t), ∀ h < A.K f,
      ((range (A.M f)).image (A.tab f h)).card ≤ B f) :
    ((range N).image (A.signature s t)).card ≤ P A.M (A.sigLo s t) * (N / P A.M (A.sigHi s t) + 1) *
       ∏ f ∈ Ico (A.sigLo s t) (A.sigHi s t), B f := by
  apply (signature_image_card_le near _ _ hc).trans; apply Nat.mul_le_mul_right
  have sub : (range N).image (A.sigEnds s t) ⊆
      (range (P A.M (A.sigLo s t))) ×ˢ (range (N/P A.M (A.sigHi s t)+1)) := by
    intro v hv; obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (P_pos A.hM _)),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp hn).le))⟩
  simpa only [card_product,card_range] using card_le_card sub
end Erdos66.Geom.Layout
