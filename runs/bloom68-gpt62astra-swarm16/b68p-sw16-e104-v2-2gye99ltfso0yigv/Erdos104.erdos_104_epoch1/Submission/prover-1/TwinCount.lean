import Submission.TwinPacket
import Submission.TwinMenu
import Submission.TwinFiveCover
import Submission.TwinBoxes
/-! Paired circumcircles. -/
namespace Erdos104.TwinCount
open Finset TwinRows TwinPacket TwinFiveCover MvPolynomial
attribute [local instance low] Classical.propDecidable
noncomputable section
abbrev P := Pt ℂ
abbrev xy (a : P) : Fin 2 → ℂ := ![a.1,a.2]
def H : ℕ := Classical.choose TwinFiveCover.uniform_cover
def S : ℕ := (H+1)^2
private theorem first_hits {I : Type*} {c : Fin 5 → I} (_hc : Function.Injective c) {p f : I → P}
    (hz : ∀ i, p (c i) ≠ f (c i)) (hp : ∀ i j : Fin 5, i ≠ j → Disjoint ({p (c i), f (c i)} : Finset P) {p (c j),f (c j)})
    (U : Finset P) (hu : ∀ i : Fin 5, p (c i)∈U ∧ f (c i)∈U) (hI : Set.InjOn Prod.fst (U : Set P)) :
    Function.Injective (fun j : Fin 5×Bool => (firstPin (p ∘ c) (f ∘ c) j).1) := by
  let t j := firstPin (p ∘ c) (f ∘ c) j
  have ht (j : Fin 5×Bool) : t j ∈ ({p (c j.1),f (c j.1)} : Finset P) := by
    rcases j with ⟨i,b⟩; cases b <;> simp [t,firstPin]
  have htU (j : Fin 5×Bool) : t j ∈ U := by
    rcases j with ⟨i,b⟩; cases b; exact (hu i).1; exact (hu i).2
  intro i j he
  have eq := hI (htU i) (htU j) he
  have eq' : i.1=j.1 := by
    by_contra hn
    exact Finset.disjoint_left.mp (hp _ _ hn) (ht i) (eq ▸ ht j)
  rcases i with ⟨i,a⟩; rcases j with ⟨j,b⟩; change i=j at eq'; subst j
  cases a <;> cases b
  · rfl
  · exact (hz _ eq).elim
  · exact (hz _ eq.symm).elim
  · rfl
theorem pin_bound (T : Finset (P×P)) (C : Finset P) (f : P→P) (U : Finset P)
    (hf : Set.InjOn f C) (hn : ∀ c∈C, f c ≠ c) (hu : ∀ c∈C, c∈U ∧ f c∈U) (hi : Set.InjOn Prod.fst (U : Set P))
    (sep : ∀ p : MvPolynomial (Fin 2) ℂ, p≠0 → p.totalDegree ≤ H → ∃ r∈T, eval (xy r.1) p ≠ 0)
    (good : ∀ c∈C, ∃g : P, ∀r∈T, Passes r.1 r.2 c (f c) g (f g)) : C.card ≤ 19 := by
  by_contra! hc
  obtain ⟨Q,hQ,hsize,-,hd⟩ := TwinMenu.exists_disjoint_mates (s:=5) hf (fun c h => (hn c h).symm) (by omega)
  let e : Fin 5 ≃ Q := (Q.equivFinOfCardEq hsize).symm
  let c i := (e i).val
  have hc i : c i∈C := hQ (e i).property
  have ci : Function.Injective c := Subtype.val_injective.comp e.injective
  have hd' (i j : Fin 5) (h : i≠j) : Disjoint ({c i,f (c i)} : Finset P) {c j, f (c j)} := hd (e i).property (e j).property (ci.ne h)
  have hj : Function.Injective (fun j => (firstPin c (f ∘ c) j).1) := first_hits (p:=id) ci (fun i => (hn _ (hc i)).symm) hd' U (fun i => hu _ (hc i)) hi
  choose g hg using fun i : Fin 5 => good (c i) (hc i)
  obtain ⟨p,hp,hd,hcov⟩ := (Classical.choose_spec TwinFiveCover.uniform_cover) c (f ∘ c) g (f ∘ g) hj
  obtain ⟨r,hr,hn⟩ := sep _ hp hd
  exact hn (hcov r.1 r.2 (fun i => hg i r hr))
variable {E I : Type*} {D : Diagram E ℂ}
theorem passes_of_row {s : Finset E} (h : D.Actual s) {r : P×P} {c g : P} (hr : r∈D.rows s (c,g)) :
    Passes r.1 r.2 c (D.mate c) g (D.mate g) := by
  rcases r with ⟨a,a'⟩
  obtain ⟨i,hi,j,hj,eq,hclean,rfl,rfl,rfl,rfl⟩ := D.mem_rows.mp hr
  refine ⟨D.b i,(h.star i hi).fits,eq ▸ (h.star j hj).fits,hclean,h.ac i hi,h.ac' i hi,h.ac j hj,h.ac' j hj,(h.ab i hi).symm,eq ▸ (h.ab j hj).symm,h.bc i hi,h.bc' i hi,eq ▸ h.bc j hj,eq ▸ h.bc' j hj⟩
theorem family_bound (X : Finset I) {s : Finset E} (act : D.Actual s) (σ : I → Finset E) (sub : ∀i∈X,σ i⊆s)
    (F : Finset (Finset P)) (W : I → Finset P) (hW : ∀i∈X,W i ∈ F)
    (hA : ∀i∈X,(σ i).image D.a ⊆ W i) (hT : ∀ i∈X, Nonempty (D.Tester (σ i) xy H))
    (J : ℕ) (hov : ∀ e∈s, (X.filter fun i => e∈σ i).card ≤ J)
    (hinj : Set.InjOn D.mate (s.image D.c)) (hn : ∀v∈s.image D.c, D.mate v ≠ v)
    (hreal : Set.InjOn Prod.fst (↑(s.image D.c ∪ (s.image D.c).image D.mate) : Set P)) :
    X.card ≤ J*2*S*19*∑ W∈F,(1+W.card^2)^S := by
  classical
  let t (i : I) (hi : i∈X) := (hT i hi).some
  let mask i := if hi:i∈X then (t i hi).mask else ∅
  let pin i := if hi:i∈X then (t i hi).pin₀ else 0
  have hm {i} (hi : i∈X) : mask i=(t i hi).mask := dif_pos hi
  have hp {i} (hi : i∈X) : pin i=(t i hi).pin₀ := dif_pos hi
  apply TwinMenu.ChargeBounds.packet_bound (P:=X) (G:=s) (tester:=mask) (pin:=pin) (selected:=σ) (aLabel:=D.a) (cLabel:=D.c) _ hW
  · intro i hi; rw [hm hi]; exact (t i hi).support.trans (product_subset_product (hA i hi) (hA i hi))
  · intro i hi; rw [hm hi]; exact (t i hi).small
  · apply TwinMenu.ChargeBounds.of_uniform_overlap _ _ act.ac_two hov
    · intro T hT'
      let B := TwinMenu.pinsFor X mask pin T
      have rep {c} (hc : c∈B) : ∃i, ∃ h:i∈X, (t i h).mask=T ∧ (t i h).pin₀=c := by
        obtain ⟨i,hi,hi'⟩ := mem_image.mp hc
        obtain ⟨hi,e⟩ := mem_filter.mp hi
        exact ⟨i,hi,(hm hi).symm.trans e,(hp hi).symm.trans hi'⟩
      have isPin {c} (hc : c∈B) : c∈s.image D.c := by
        obtain ⟨i,hi,_,rfl⟩ := rep hc
        obtain ⟨j,hj,_,hj'⟩ := (t i hi).charge
        exact mem_image.mpr ⟨j,sub i hi hj,hj'⟩
      apply pin_bound T B D.mate _ (hinj.mono (fun _ hc => isPin hc)) (fun _ hc => hn _ (isPin hc)) (fun c hc => ⟨mem_union_left _ (isPin hc), mem_union_right _ (mem_image_of_mem _ (isPin hc))⟩) hreal
      · obtain ⟨i,hi,he⟩ := mem_image.mp hT'
        rw [← he,hm hi]; exact (t i hi).separates
      · intro c hc; obtain ⟨i,hi,rfl,rfl⟩ := rep hc
        exact ⟨_,fun r hr => passes_of_row (act.mono (sub i hi)) ((t i hi).matched hr)⟩
    · intro i hi
      obtain ⟨e,he,ha,hc⟩ := (t i hi).charge
      exact ⟨e,sub i hi he,he,(hm hi) ▸ ha,(hp hi) ▸ hc⟩
end
end Erdos104.TwinCount
