import Submission.EG.PaletteSeed
import Submission.EG.PaletteMatching
import Submission.EG.Selector

/-! Comparison of a sampled bad cut with its threshold fingerprint. Wrong-side
vertices are charged either to crossing edges or to selector columns at the
forbidden vertices. -/
namespace EG.Palette
noncomputable section
open Finset Selector

private theorem list_cut {V H A D : Vs} {E : Ed} {P : ℕ → Vs} {t d : ℕ}
    (sel : IsSelection V V (nbr E V) (fun _ => t) d P)
    (hA : A ⊆ H) (hD : D ⊆ H) (h : Disjoint A D) :
    ∑ x ∈ A, (P x ∩ D).card ≤ (cross (inside E H) A D).card := by
  rw [← card_incidences]
  let U := incidences A (fun x => P x ∩ D)
  have sides (p) (hp : p ∈ U) : p.1 ∈ A ∧ p.2 ∈ D :=
    ⟨(mem_incidences.mp hp).1,(mem_inter.mp (mem_incidences.mp hp).2).2⟩
  apply card_le_card_of_injOn (fun p => s(p.1,p.2)) _ (pair_edge_inj h sides)
  intro p hp
  have ha := sides p hp
  exact adj_cross.mpr ⟨adj_inside.mpr ⟨sel.edge_mem (mem_inter.mp (mem_incidences.mp hp).2).1,
    hA ha.1,hD ha.2⟩,.inl ha⟩

private theorem cross_symm (E : Ed) (S T : Vs) : cross E T S = cross E S T := by
  ext e; induction e using Sym2.inductionOn with
  | _ x y => rw [adj_cross,adj_cross]; tauto

def errors (S T Z X : Vs) := (S \ X).card + (T ∩ X).card + 2*Z.card

/-- Data associated to any putative deficient sampled cut. `m * |I| ≤ 8 vol`
is a test on the seed alone, so no adaptive event will be used in the union bound. -/
theorem cut_certificate {V H S Z : Vs} {E : Ed} {P : ℕ → Vs} {m q b b' w : ℕ}
    (hb : 0 < b) (hm : 0 < m) (hq : 0 < q)
    (sel : IsSelection V V (nbr E V) (fun _ => 100*(m*q)) (3*b*(100*(m*q))) P)
    (hH : H ⊆ V) (hrow : ∀ x ∈ V, 20*(m*q) ≤ (P x ∩ H).card)
    (hS : S ⊆ H) (hk : 0 < S.card) (hhalf : 2*S.card ≤ H.card) (_hZ : Z ⊆ H \ S)
    (hz : b'*Z.card < S.card) (T : Vs) (ht : T = H \ (S ∪ Z))
    (hbad : (cross (inside E H) S T).card < w*S.card)
    (hw : 2048*b*w ≤ m*q) (hden : 1024*b*(300*b+2) ≤ b')
    (hbudget : 2*(V.card : ℝ)*Real.exp (-(q : ℝ)/8) ≤ 1/2) :
    ∃ I ⊆ V, 0 < I.card ∧ m*I.card ≤ 8*vol V (shadow V P q I) ∧
      S.card ≤ 2*vol V (shadow V P q I) ∧ 512*b*errors S T Z (shadow V P q I) ≤ S.card := by
  obtain ⟨I,his,hisize,hhi,hlo⟩ := exists_seed V S P hm hq hk hbudget
  let X := shadow V P q I
  let A := S \ X
  let D := T ∩ X
  let d := m*q
  let e := (cross (inside E H) S T).card
  have hTV : T ⊆ H := ht ▸ sdiff_subset
  have hAS : A ⊆ S := sdiff_subset
  have hDT : D ⊆ T := inter_subset_left
  have hST : Disjoint S T := disjoint_left.mpr fun _ hs ht' =>
    (mem_sdiff.mp (ht ▸ ht')).2 (mem_union_left _ hs)
  have hl' : ∑ x ∈ S, (P x ∩ T).card ≤ e := list_cut sel hS hTV hST
  have hr' : ∑ x ∈ T, (P x ∩ S).card ≤ e := (list_cut sel hTV hS hST.symm).trans_eq
    (congrArg card (cross_symm _ _ _))
  have hz' : ∑ x ∈ A, (P x ∩ Z).card ≤ Z.card*(3*b*(100*d)) := by
    rw [← sum_incoming]
    exact (sum_le_sum (fun y (_ : y ∈ Z) => (incoming_mono (hAS.trans (hS.trans hH))
      (fun _ _ => Subset.rfl) y).trans (sel.incoming_le y))).trans_eq (by simp [d])
  have hmiss (x) (hx : x ∈ A) : d ≤ (P x ∩ T).card + (P x ∩ Z).card := by
    have hxV := hH (hS (hAS hx))
    have hsm : (P x ∩ S).card < 8*d := lt_of_not_ge fun hh => (mem_sdiff.mp hx).2 (hhi x hxV hh)
    have hsub : P x ∩ H ⊆ (P x ∩ S ∪ P x ∩ T) ∪ P x ∩ Z := by
      intro y hy; simp only [ht,mem_inter,mem_sdiff,mem_union] at hy ⊢; tauto
    have := (card_le_card hsub).trans (card_union_le ..)
    have := card_union_le (P x ∩ S) (P x ∩ T)
    have := hrow x hxV
    change 20*d ≤ _ at this
    omega
  have ha : d*A.card ≤ e + Z.card*(3*b*(100*d)) := calc
    _ = ∑ _x ∈ A, d := by simp [mul_comm]
    _ ≤ _ := sum_le_sum hmiss
    _ = _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add ((sum_le_sum_of_subset hAS).trans hl') hz'
  have hd : d*D.card ≤ e := calc
    _ = ∑ _x ∈ D, d := by simp [mul_comm]
    _ ≤ ∑ x ∈ D, (P x ∩ S).card := sum_le_sum fun x hx => le_of_not_ge fun hh =>
      hlo x (hH (hTV (hDT hx))) hh (mem_inter.mp hx).2
    _ ≤ _ := (sum_le_sum_of_subset hDT).trans hr'
  let err := errors S T Z X
  have he : d*err ≤ 2*e + d*(300*b+2)*Z.card := by
    change d*(A.card+D.card+2*Z.card) ≤ _; nlinarith only [ha,hd]
  have herr : 512*b*err ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left (c := 2*d) _ (by dsimp [d]; positivity)
    have hcost := Nat.mul_le_mul_right d ((Nat.mul_le_mul_right Z.card hden).trans hz.le)
    nlinarith only [Nat.mul_le_mul_left (1024*b) he, Nat.mul_le_mul_left (2048*b)
      (show e ≤ w*S.card from hbad.le),Nat.mul_le_mul_right S.card (show 2048*b*w ≤ d from hw),hcost]
  have hsmall : 2*err ≤ S.card := (Nat.mul_le_mul_right err (show 2 ≤ 512*b by omega)).trans herr
  have hvol : S.card ≤ 2*vol V X := by
    have hl := card_le_card_sdiff_add_card (s := S) (t := X)
    have hsub : H \ S ⊆ (V \ X) ∪ (D ∪ Z) := by
      intro x hx
      have hxV := hH (mem_sdiff.mp hx).1
      simp only [D,ht,mem_sdiff,mem_union,mem_inter] at hx ⊢; tauto
    have hr := (card_le_card hsub).trans (card_union_le ..)
    have hr' := card_union_le D Z
    have ht' := card_sdiff_add_card_eq_card hS
    change 2*((S \ X).card + D.card + 2*Z.card) ≤ S.card at hsmall
    dsimp only [vol]; omega
  have hI : 0 < I.card := by
    by_contra! h
    have h0 : I = ∅ := card_eq_zero.mp (by omega)
    have hX0 : X = ∅ := by simp [X,shadow,h0,Nat.ne_of_gt hq]
    simp [err,errors,hX0] at hsmall
    omega
  exact ⟨I,his.trans (hS.trans hH),hI,hisize.trans (show 4*S.card ≤ 8*vol V X by omega),hvol,herr⟩

/-- Passing the fixed-seed tests in every lane rules out all bad sampled cuts. -/
theorem robust_of_certificates {V H : Vs} {E : Ed} {P : ℕ → Vs} {m q b b' w l : ℕ}
    (hb : 0 < b) (hm : 0 < m) (hq : 0 < q)
    (sel : IsSelection V V (nbr E V) (fun _ => 100*(m*q)) (3*b*(100*(m*q))) P)
    (hH : H ⊆ V) (hrow : ∀ x ∈ V, 20*(m*q) ≤ (P x ∩ H).card)
    (hw : 2048*b*w ≤ m*q) (hden : 1024*b*(300*b+2) ≤ b')
    (hbudget : 2*(V.card : ℝ)*Real.exp (-(q : ℝ)/8) ≤ 1/2)
    (hl : 320*b*w ≤ l) (L : Fin l → Ed) (hL : univ.biUnion L = E)
    (hd : (Set.univ : Set (Fin l)).PairwiseDisjoint L)
    (M : Vs → Fin l → Pairs)
    (hwit : ∀ I a, Witness V (shadow V P q I) (L a) (M I a))
    (hsize : ∀ I a, vol V (shadow V P q I) ≤ 4*b*(M I a).card)
    (htest : ∀ I ⊆ V, 0 < I.card → m*I.card ≤ 8*vol V (shadow V P q I) →
      ∀ a, (M I a).card ≤ 20*(retained (M I a) H).card) : Robust H (inside E H) b' w := by
  classical
  intro S hS hk hhalf Z hZ hz
  let T := H \ (S ∪ Z)
  by_contra! hbad
  obtain ⟨I,hi,hip,hiv,hv,he⟩ := cut_certificate hb hm hq sel hH hrow hS hk hhalf hZ hz T rfl
    hbad hw hden hbudget
  let F (a : Fin l) := cross (inside (L a) H) S T
  have hf (a : Fin l) : F a ⊆ L a := (filter_subset ..).trans (filter_subset ..)
  have hc (a : Fin l) : S.card ≤ 320*b*(F a).card := by
    have cmp := (hwit I a).compare (H := H) (S := S) (Z := Z) T rfl
    change _ ≤ (F a).card + errors S T Z (shadow V P q I) at cmp
    have h1 := (hsize I a).trans (Nat.mul_le_mul_left (4*b) (htest I hi hip hiv a))
    have h2 := hv.trans (Nat.mul_le_mul_left 2 h1)
    nlinarith only [h2,Nat.mul_le_mul_left (160*b) cmp,he,
      Nat.zero_le (b*errors S T Z (shadow V P q I))]
  have hsub : univ.biUnion F ⊆ cross (inside E H) S T := by
    intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    have hle : L a ⊆ E := hL ▸ subset_biUnion_of_mem L (mem_univ a)
    exact cross_mono (cross_mono hle Subset.rfl Subset.rfl) Subset.rfl Subset.rfl ha
  have hsum := card_le_card hsub
  rw [card_biUnion (fun a _ c _ h => (hd (Set.mem_univ _) (Set.mem_univ _) h).mono (hf a) (hf c))] at hsum
  have hcut : l*S.card ≤ 320*b*(cross (inside E H) S T).card := calc
    _ = ∑ _a : Fin l, S.card := by simp
    _ ≤ _ := sum_le_sum fun a _ => hc a
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
  have hr := (Nat.mul_le_mul_right S.card hl).trans hcut
  rw [Nat.mul_assoc] at hr
  exact hbad.not_ge (Nat.le_of_mul_le_mul_left hr (by positivity))

end
end EG.Palette
