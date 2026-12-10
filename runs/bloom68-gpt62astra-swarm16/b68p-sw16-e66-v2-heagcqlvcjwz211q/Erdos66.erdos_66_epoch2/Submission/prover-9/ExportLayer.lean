import Submission.LayerDef
import Submission.E66Layer

/-! # Export of the concrete graph block as a local digit design -/
namespace Erdos66.PrimeCell

open Finset
variable {p t : ℕ} [Fact p.Prime] {C : Type*}

private lemma roots_le_two {a b : ZMod p} (hp : p%2=1) (ha : a≠0) (hb : b≠0) (hs : a+b≠0)
    (u v : ZMod p) : Aux.curveCount a b u v ≤ 2 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hcnt := Aux.curveCount_eq hc ha hb hs u v
  let z := (a+b)*v-u^2
  change _ = 1+_*quadraticChar _ z at hcnt
  by_cases hz : z=0
  · rw [hz,MulChar.map_zero,mul_zero] at hcnt; omega
  · rcases quadraticChar_dichotomy ha with h|h <;> rw [h] at hcnt
      <;> rcases quadraticChar_dichotomy hb with h|h <;> rw [h] at hcnt
      <;> rcases quadraticChar_dichotomy hz with h|h <;> rw [h] at hcnt <;> omega

lemma allPairs_le_four (D E : Data p Unit) (hp : p%2=1) (ha : D.a ≠ 0) (hb : E.a ≠ 0)
    (hs : D.a+E.a ≠ 0) (n : ℕ) (c e : Fin 2) : (allPairs D E n c e).card ≤ 4 := by
  classical
  let u : ZMod p := ↑(n%p) - (c.val:ZMod p) - D.dx - E.dx
  let v (q : ℕ) : ZMod p := ↑(n/p) - q - D.dy - E.dy
  let rr (q : ℕ) := univ.filter fun x : ZMod p ↦ x^2/D.a+(u-x)^2/E.a = v q
  have map : (allPairs D E n c e).card ≤ (rr 0 ∪ rr 1).card := by
    apply card_le_card_of_injOn (fun ij : ℕ×ℕ ↦ recover D ij.1)
    · intro ij hij
      let k := maskAt (fun (_ : ZMod p) ↦ ()) D ij.1
      let l := maskAt (fun (_ : ZMod p) ↦ ()) E ij.2
      let D' := setMask D k
      let E' := setMask E l
      have h : ij ∈ pairs (fun _ ↦ ()) D' E' n c e := by
        rw [pairs_setMask_eq]; exact mem_filter.mpr ⟨hij,rfl⟩
      obtain ⟨hu,hv,_⟩ := root_of_pair hp h
      let q := carry D'.px E'.px c.val (n%p)
      change recover D ij.1+recover E ij.2=u at hu
      change (recover D ij.1)^2/D.a+(recover E ij.2)^2/E.a = v q at hv
      have hval : recover D ij.1 ∈ rr q := mem_filter.mpr ⟨mem_univ _,by rwa [←hu,add_sub_cancel_left]⟩
      have hq : q < 2 := Nat.mod_lt _ (by decide)
      rcases (by omega : q=0 ∨ q=1) with he|he
      · exact mem_union_left _ (he ▸ hval)
      · exact mem_union_right _ (he ▸ hval)
    · rintro ⟨a,b⟩ hi ⟨a',b'⟩ hj he
      obtain ⟨hij,h₁⟩ := mem_filter.mp hi
      obtain ⟨h'ij,h₂⟩ := mem_filter.mp hj
      have hA := code_recover (mem_product.mp hij).1
      have h'A := code_recover (mem_product.mp h'ij).1
      have e₁ : a = a' := hA.symm.trans ((congrArg (code D) he).trans h'A)
      dsimp only at h₁ h₂
      exact Prod.ext e₁ (by omega)
  have hm (q : ℕ) : (rr q).card ≤ 2 := roots_le_two hp ha hb hs u (v q)
  have := card_union_le (rr 0) (rr 1)
  have h₀ := hm 0
  have h₁ := hm 1
  omega

namespace Layer

variable [Fintype C] [Nonempty C]

/-- Concrete hues and parities encoded as a single `Fin K` mask. -/
noncomputable abbrev asFamily (L : Layer p C t) (ht : 0<t) : Erdos66.Layer.Family where
  p := p
  t := t
  K := Fintype.card (Palette C)
  hp := (Fact.out : p.Prime).two_le
  ht := ht
  hK := Fintype.card_pos
  raw := L.untrim
  raw_lt _ _ h := L.mem_untrim_lt h
  mark k z := Fintype.equivFin _ (L.mark k z)

local notation "κ" => Fintype.equivFin (Palette C)

lemma asFamily_cell (L : Layer p C t) (ht : 0<t) (r : Fin t) (k : Fin (Fintype.card (Palette C))) :
    (L.asFamily ht).cell r k = L.allowed r ((κ).symm k) := by
  classical
  ext z
  rw [Erdos66.Layer.Family.mem_cell,allowed_eq,mem_filter]
  exact and_congr_right (fun _ ↦ (Equiv.eq_symm_apply _).symm)

lemma asFamily_rawCount (L : Layer p C t) (ht : 0<t) (r s : Fin t) (n : ℕ) (i o : Fin 2) :
    (L.asFamily ht).rawCount r s n i o = (allPairs (L.D r) (L.D s) n i o).card := by
  symm
  rw [allPairs,card_filter,sum_product]
  rfl

lemma asFamily_trimCount (L : Layer p C t) (ht : 0<t) (r s : Fin t) (k l : Fin (Fintype.card (Palette C)))
    (n : ℕ) (i o : Fin 2) : (L.asFamily ht).trimCount r s k l n i o =
        (pairs L.H (setMask (L.D r) ((κ).symm k)) (setMask (L.D s) ((κ).symm l)) n i o).card := by
  rw [Erdos66.Layer.Family.trimCount,asFamily_cell,asFamily_cell,pairs,card_filter,sum_product]
  rfl

theorem asFamily_one_out (L : Layer p C t) (ht : 0<t) (hp : p%2=1)
    (r s : Fin t) (k l : Fin (Fintype.card (Palette C))) (n : ℕ) (i o o' : Fin 2)
    (h : 0 < (L.asFamily ht).trimCount r s k l n i o) (h' : 0 < (L.asFamily ht).trimCount r s k l n i o') : o=o' := by
  rw [asFamily_trimCount] at h h'
  obtain ⟨w,hw⟩ := card_pos.mp h
  obtain ⟨w',hw'⟩ := card_pos.mp h'
  exact Fin.ext ((root_of_pair hp hw).2.2.trans (root_of_pair hp hw').2.2.symm)

lemma asFamily_marked (L : Layer p C t) (ht : 0<t) (hp : p%2=1) (r s : Fin t) (n : ℕ) (i o : Fin 2) :
    (L.asFamily ht).marked r s n i o = heavy L.H (L.D r) (L.D s) n i o := by
  have hf (k l : Fin (Fintype.card (Palette C))) : (L.asFamily ht).trimCount r s k l n i o > 0 →
          (L.asFamily ht).trimRow r s k l n i = (L.asFamily ht).trimCount r s k l n i o := by
    intro h
    apply sum_eq_single o
    · intro e _ he
      by_contra hn
      exact he (L.asFamily_one_out ht hp r s k l n i e o (Nat.pos_of_ne_zero hn) h)
    · simp
  have he (k : Fin (Fintype.card (Palette C))) (l : Fin (Fintype.card (Palette C))) :
      (if 1 < (L.asFamily ht).trimRow r s k l n i then (L.asFamily ht).trimCount r s k l n i o else 0) =
      (if 1 < (L.asFamily ht).trimCount r s k l n i o then (L.asFamily ht).trimCount r s k l n i o else 0) := by
    by_cases hz : (L.asFamily ht).trimCount r s k l n i o=0
    · simp [hz]
    · rw [hf k l (Nat.pos_of_ne_zero hz)]
  unfold Erdos66.Layer.Family.marked heavy
  simp_rw [he]
  simp_rw [asFamily_trimCount]
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_equiv (κ).symm _ _ (fun k ↦ Fintype.sum_equiv (κ).symm _ _ (fun l ↦ rfl))

/-- All the non-averaged fields in `Good` hold automatically; this constructor
leaves only the complete complementary-tag mean estimates as hypotheses. -/
theorem asFamily_good (L : Layer p C t) (ht : 0<t) (hp : p%2=1) (err rare : ℝ)
    (hf : ∀ h n i, n<p^2 →
       |(∑ a : Fin t, ∑ o, (allPairs (L.D a) (L.D (h-a)) n i o).card : ℕ) - (t:ℝ)| ≤ err*t)
    (hr : ∀ h n i, n<p^2 →
       ((∑ a : Fin t, ∑ o, heavy L.H (L.D a) (L.D (h-a)) n i o : ℕ):ℝ) ≤ rare*t) :
    (L.asFamily ht).Good err rare where
  card_raw := L.card_untrim
  rowY := L.card_high_fiber
  raw_count r s n i o := by
    rw [asFamily_rawCount]
    exact allPairs_le_four _ _ hp (L.nonzero _) (L.nonzero _) (L.sum_ne r s) n i o
  trim_row r s k l n i := by
    unfold Erdos66.Layer.Family.trimRow
    simp_rw [asFamily_trimCount]
    exact row_le_two (D:=setMask (L.D r) ((κ).symm k)) (E:=setMask (L.D s) ((κ).symm l)) (H:=L.H) hp (L.nonzero r) (L.nonzero s) (L.sum_ne r s) n i
  one_out := L.asFamily_one_out ht hp
  flat h n i hn := by simp_rw [asFamily_rawCount]; exact hf h n i hn
  few_double h n i hn := by simp_rw [asFamily_marked _ _ hp]; exact hr h n i hn

end Layer
end Erdos66.PrimeCell
