import Submission.Proof.Endpoint29QE
import Submission.Proof.Work.GermPartition6

/-! .                                                              

                                                                                   
                                                                                   
                                                                                  
                                                                                  
-/

namespace Erdos1083.RegularClean6
open Strat RealRank GermPartition6 RQE Finset MvPolynomial
open scoped Topology Classical
noncomputable section

private abbrev E (n : ℕ) := Fin n → ℝ

private def Family {X : Type*} (S : Set X) (N : ℕ) (p : Set X → Prop) : Prop :=
  ∃ T : Finset (Set X), T.card ≤ N ∧ (∀ x, x ∈ S ↔ ∃ U ∈ T, x ∈ U) ∧ ∀ U ∈ T, p U

private theorem weaken {X : Type*} {S : Set X} {N B : ℕ} {p q : Set X → Prop}
    (H : Family S N p) (hb : N ≤ B) (h : ∀ U, U ⊆ S → p U → q U) : Family S B q := by
  obtain ⟨T,ht,hx,hp⟩ := H
  exact ⟨T,ht.trans hb,hx,fun U hu ↦ h U (fun x hm ↦ (hx x).2 ⟨U,hu,hm⟩) (hp U hu)⟩

private theorem merge {X : Type*} {S : Set X} {N B : ℕ} {p q : Set X → Prop}
    (H : Family S N p) (h : ∀ U, U ⊆ S → p U → Family U B q) : Family S (N * B) q := by
  obtain ⟨T,hT,hx,hp⟩ := H
  choose L hc he hm using fun U : T ↦ h U.1 (fun x h' ↦ (hx x).2 ⟨U.1,U.2,h'⟩) (hp U.1 U.2)
  refine ⟨univ.biUnion L,?_,?_,?_⟩
  · calc
      _ ≤ ∑ U : T, (L U).card := card_biUnion_le
      _ ≤ ∑ _ : T, B := sum_le_sum fun u _ ↦ hc u
      _ ≤ _ := by simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] using Nat.mul_le_mul_right B hT
  · intro x
    constructor
    · intro hs
      obtain ⟨U,hU,hx'⟩ := (hx x).1 hs
      obtain ⟨V,hV,hy⟩ := (he ⟨U,hU⟩ x).1 hx'
      exact ⟨V,mem_biUnion.mpr ⟨_,mem_univ _,hV⟩,hy⟩
    · rintro ⟨V,hV,hy⟩
      obtain ⟨U,_,hU⟩ := mem_biUnion.mp hV
      exact (hx x).2 ⟨U.1,U.2,(he U x).2 ⟨V,hU,hy⟩⟩
  · intro V hV
    obtain ⟨U,_,hU⟩ := mem_biUnion.mp hV
    exact hm U V hU

private theorem singleton {X : Type*} {S : Set X} {p : Set X → Prop} {k : ℕ}
    (h : p S) (hk : 1 ≤ k) : Family S k p := ⟨{S},by simpa using hk,by simp,by simpa using h⟩

private theorem fmt_up {n a b : ℕ} {S : Set (E n)} (h : HasFormat (RingHom.id ℝ) S a)
    (hl : a ≤ b) : HasFormat (RingHom.id ℝ) S b := by
  obtain ⟨T,HT⟩ := h
  exact ⟨T,HT.card_le.trans hl,fun p hp ↦ (HT.degree_le p hp).trans hl, HT.controls⟩

private theorem dim_le {n : ℕ} {U V : Set (E n)} (h : U ⊆ V) : dim U ≤ dim V :=
  sup_mono (active_mono h)

/-- .                                                                                  
                                                                             -/
theorem restrict_clean {n q : ℕ} {U V : Set (Fin n → ℝ)} (h : PolyClean q V) (hUV : U ⊆ V)
    (hd : dim V ≤ dim U) : PolyClean q U := by
  intro p hp
  rcases h p hp with h | h
  · exact Or.inl fun x hx ↦ h x (hUV hx)
  · right
    intro J hj hm
    apply h J (hd.trans hj)
    exact mem_active.mp <| (active_mono (show {x | x∈U ∧ eval x p=0} ⊆
      {x | x∈V ∧ eval x p=0} from fun _ hx ↦ ⟨hUV hx.1,hx.2⟩)) (mem_active.mpr hm)

/-- .                                 -/
private def Reg {n : ℕ} (U : Set (E n)) (B : ℕ) : Prop := U.Nonempty ∧
  ∃ b : Block (Fin n) ℝ, b.guardedComplexity ≤ B ∧ ∀ x∈U, b.PatchAt (RingHom.id ℝ) U x

private theorem reg_up {n a b : ℕ} {U : Set (E n)} (h : Reg U a) (hl : a ≤ b) : Reg U b := by
  obtain ⟨hn,k,hk,hp⟩ := h
  exact ⟨hn,k,hk.trans hl,hp⟩

/-- .                                                                         -/
private theorem regular (n f : ℕ) : ∃ B : ℕ, ∀ S : Set (E n), HasFormat (RingHom.id ℝ) S f →
    Family S B (fun U ↦ HasFormat (RingHom.id ℝ) U B ∧ Reg U B) := by
  let ν := RingHom.id ℝ
  let root := Block.start (Fin n) ℝ
  let A := Block.supportBound (Fin n) f
  obtain ⟨F,atlas⟩ := Block.uniform_supportAtlas.{0} n f
  refine ⟨max A F, ?_⟩
  intro S hS
  have hminor : root.minor = 1 := Matrix.det_isEmpty (n := Fin 0)
  have hr : root.guardedComplexity ≤ f := by
    rw [Block.guardedComplexity,hminor]
    simp [root,Block.complexity,Block.start]
  obtain ⟨L,hL,hfmt⟩ := atlas ℝ ν root S hr hS
  let piece (b : Block (Fin n) ℝ) := b.patchSet ν S
  refine ⟨L.image piece, Finset.card_image_le.trans (hL.card_le.trans (le_max_left A F)), ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨b,hb,hp⟩ := hL.cover x hx (Block.start_valid ν x)
      exact ⟨piece b,mem_image_of_mem _ hb,hp⟩
    · rintro ⟨_,hU,hx⟩
      obtain ⟨b,_,rfl⟩ := mem_image.mp hU
      exact (show b.PatchAt ν S x from hx).mem
  · intro U hU
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hU
    obtain ⟨x,hx,_⟩ := hL.witness b hb
    refine ⟨fmt_up (hfmt b hb) (le_max_right ..),⟨x,hx⟩,b,(hL.complexity_le b hb).trans (le_max_left ..),?_⟩
    intro y hy
    change b.PatchAt ν S y at hy
    exact ⟨hy.1,hy.1.eventually_valid.and (eventually_mem_nhdsWithin_iff.2 hy.2)⟩

private theorem layer (n q f : ℕ) : ∃ B : ℕ, ∀ S : Set (E n), HasFormat (RingHom.id ℝ) S f →
    Family S B (fun U ↦ HasFormat (RingHom.id ℝ) U B ∧ Reg U B ∧
      (PolyClean q U ∨ dim U < dim S)) := by
  obtain ⟨C,clean⟩ := uniform_polynomial_cover (Fin n) f q
  obtain ⟨R,reg⟩ := regular n C
  let B := max (C*R) R
  refine ⟨B,?_⟩
  intro S hs
  have hc : Family S C (fun V ↦ HasFormat (RingHom.id ℝ) V C ∧ PolyClean q V) := clean S hs
  refine weaken (merge (B := R) hc ?_) (show C*R ≤ B from le_max_left ..) fun _ _ h ↦ h
  intro V hVS hv
  refine weaken (reg V hv.1) le_rfl ?_
  intro U hUV hu
  refine ⟨fmt_up hu.1 (le_max_right ..),reg_up hu.2 (le_max_right ..),?_⟩
  by_cases hd : dim V ≤ dim U
  · exact Or.inl (restrict_clean hv.2 hUV hd)
  · exact Or.inr (lt_of_lt_of_le (Nat.lt_of_not_ge hd) (dim_le hVS))

private def Ready {n : ℕ} (q B : ℕ) (U : Set (E n)) : Prop :=
  HasFormat (RingHom.id ℝ) U B ∧ Reg U B ∧ PolyClean q U

private theorem ready_up {n q a b : ℕ} {U : Set (E n)} (h : Ready q a U) (hl : a ≤ b) :
    Ready q b U := ⟨fmt_up h.1 hl,reg_up h.2.1 hl,h.2.2⟩

/-- .                                                                                        
                                                                                           
                                                                                -/
theorem uniform_atlas (n f q : ℕ) : ∃ B : ℕ, ∀ S : Set (Fin n → ℝ), HasFormat (RingHom.id ℝ) S f →
    ∃ T : Finset (Set (Fin n → ℝ)), T.card ≤ B ∧ (∀x, x∈S ↔ ∃U∈T, x∈U) ∧
    ∀ U∈T, U.Nonempty ∧ HasFormat (RingHom.id ℝ) U B ∧ PolyClean q U ∧
      ∃ b : Block (Fin n) ℝ, b.guardedComplexity ≤ B ∧ ∀ x∈U, b.PatchAt (RingHom.id ℝ) U x := by
  have aux (h : ℕ) : ∀ f, ∃ B : ℕ, ∀ S : Set (E n), HasFormat (RingHom.id ℝ) S f →
      dim S ≤ h → Family S B (Ready q B) := by
    induction h with
    | zero =>
      intro f
      obtain ⟨A,run⟩ := layer n q f
      refine ⟨A,fun S hs hd ↦ weaken (run S hs) le_rfl ?_⟩
      intro U _ hu
      exact ⟨hu.1,hu.2.1,hu.2.2.resolve_right (by omega)⟩
    | succ h ih =>
      intro f
      obtain ⟨A,run⟩ := layer n q f
      obtain ⟨B,sub⟩ := ih A
      let k := max B 1
      let C := max (A*k) (max A B)
      refine ⟨C,?_⟩
      intro S hs hd
      refine weaken (merge (B := k) (run S hs) ?_) (show A*k ≤ C from le_max_left ..) fun _ _ h ↦ h
      intro U _ hu
      rcases hu.2.2 with hh | hh
      · refine singleton (ready_up (show Ready q A U from ⟨hu.1,hu.2.1,hh⟩) ?_) (le_max_right ..)
        exact (le_max_left A B).trans (le_max_right ..)
      · exact weaken (sub U hu.1 (by omega)) (le_max_left ..) fun _ _ hr ↦
          ready_up hr ((le_max_right A B).trans (le_max_right ..))
  obtain ⟨B,H⟩ := aux n f
  refine ⟨B,?_⟩
  intro S hs
  have hd : dim S ≤ n := Finset.sup_le fun J _ ↦ (card_le_univ J).trans_eq (Fintype.card_fin n)
  obtain ⟨T,hT,hx,hr⟩ := H S hs hd
  exact ⟨T,hT,hx,fun U hu ↦ ⟨(hr U hu).2.1.1,(hr U hu).1,(hr U hu).2.2,(hr U hu).2.1.2⟩⟩

end
end Erdos1083.RegularClean6
