import Submission.Graph11

/-! # Recursive assembly and estimation of rooted forest copies -/

namespace Erdos548.Proof11
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} (T : SimpleGraph V) (G : SimpleGraph W)

/-- A rooted injection of the target domain `A` into a reservoir `S` plus one root. -/
def Fit (A : Finset V) (r : V) (u : W) (S : Finset W) : Prop :=
  ∃ f : V → W, f r = u ∧ (∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j) ∧
    (∀ i ∈ A, ∀ j ∈ A, T.Adj i j → G.Adj (f i) (f j)) ∧
    (∀ i ∈ A, i ≠ r → f i ∈ S)

lemma fit_mono {A r u} : Monotone (Fit T G A r u) := by
  intro S S' hS h
  obtain ⟨f, hf, hi, he, hs⟩ := h
  exact ⟨f,hf,hi,he,fun i ha hn => hS (hs i ha hn)⟩

lemma fit_point (r : V) (u : W) (S : Finset W) : Fit T G {r} r u S := by
  refine ⟨fun _ => u,rfl,?_,?_,?_⟩ <;> simp

/-- Plant a fresh parent at `u`, connecting it to the old subtree root. -/
def Plant (B : Finset V) (s : V) (u : W) (D : Finset W) : Prop :=
  ∃ v ∈ D, G.Adj u v ∧ Fit T G B s v D

lemma plant_mono {B s u} : Monotone (Plant T G B s u) := by
  intro D D' hd
  rintro ⟨v,hv,huv,hh⟩
  exact ⟨v,hd hv,huv,fit_mono T G hd hh⟩

lemma mass_plant [Fintype W] (B : Finset V) (s : V) :
    mass G (Plant T G B s) ≤ Fintype.card W + mass G (Fit T G B s) := by
  apply mass_unary _ (fun u => plant_mono T G)
  intro u v huv D _ hD
  exact ⟨v,mem_insert_self ..,huv,fit_mono T G (subset_insert ..) hD⟩

/-- Glue two disjoint domains along their unique allowed cross edge; all the new images,
including the old root `s`, are drawn from the second reservoir. -/
lemma fit_glue {A B : Finset V} {r s : V} {u : W} {D C : Finset W}
    (hr : r ∈ A) (hdis : Disjoint A B)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∧ y = s)
    (hC : C ⊆ D) (hu : u ∉ D)
    (hA : Fit T G A r u C) (hB : Plant T G B s u (D \ C)) : Fit T G (A ∪ B) r u D := by
  classical
  obtain ⟨f, hfr, hfi, hfe, hfs⟩ := hA
  obtain ⟨v, hv, huv, g, hgs, hgi, hge, hgm⟩ := hB
  let F (a : V) := if a ∈ A then f a else g a
  have hfa {a} (ha : a ∈ A) : F a = f a := if_pos ha
  have hfb {a} (ha : a ∈ B) : F a = g a := if_neg (fun hx => Finset.disjoint_left.mp hdis hx ha)
  have hins {a} (ha : a ∈ B) : g a ∈ D \ C := by
    by_cases h : a = s
    · simpa [h, hgs] using hv
    · exact hgm a ha h
  have icross {a b} (ha : a ∈ A) (hb : b ∈ B) : f a ≠ g b := by
    intro h
    obtain ⟨hd, hn⟩ := mem_sdiff.mp (h ▸ hins hb : f a ∈ D \ C)
    by_cases ha' : a = r
    · exact hu (by simpa [ha', hfr] using hd)
    · exact hn (hfs a ha ha')
  have ecross {a b} (ha : a ∈ A) (hb : b ∈ B) (e : T.Adj a b) : G.Adj (F a) (F b) := by
    obtain ⟨h₁,h₂⟩ := hcross a ha b hb e
    rw [hfa ha, hfb hb, h₁, h₂, hfr, hgs]; exact huv
  refine ⟨F, (hfa hr).trans hfr, ?_, ?_, ?_⟩
  · intro i hi j hj he
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact hfi i hi j hj (by simpa [hfa hi,hfa hj] using he)
    · exact ((icross hi hj) (by simpa [hfa hi,hfb hj] using he)).elim
    · exact ((icross hj hi) (by simpa [hfa hj,hfb hi] using he.symm)).elim
    · exact hgi i hi j hj (by simpa [hfb hi,hfb hj] using he)
  · intro i hi j hj he
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · simpa [hfa hi,hfa hj] using hfe i hi j hj he
    · exact ecross hi hj he
    · exact (ecross hj hi he.symm).symm
    · simpa [hfb hi,hfb hj] using hge i hi j hj he
  · intro i hi hn
    rcases mem_union.mp hi with ha|hb
    · simpa [hfa ha] using hC (hfs i ha hn)
    · simpa [hfb hb] using (mem_sdiff.mp (hins hb)).1

lemma exists_split (hT : T.IsAcyclic) (S : Finset V) (r : V) (hr : r ∈ S) (hn : S ≠ {r}) :
    ∃ (A B : Finset V) (s : V), r ∈ A ∧ s ∈ B ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ x ∈ A, ∀ y ∈ B, T.Adj x y → x = r ∧ y = s := by
  classical
  by_cases h : ∃ s ∈ S, T.Adj r s
  · obtain ⟨s, hs, hrs⟩ := h
    let D := T.deleteEdges {s(r,s)}
    let B := S.filter (D.Reachable s)
    let A := S \ B
    have hB : B ⊆ S := Finset.filter_subset _ _
    have hsep : ¬D.Reachable r s := isBridge_iff.mp
      ((isAcyclic_iff_forall_adj_isBridge.mp hT) hrs)
    have hrA : r ∈ A := Finset.mem_sdiff.mpr ⟨hr, fun hbr =>
      hsep (Finset.mem_filter.mp hbr).2.symm⟩
    have hsB : s ∈ B := Finset.mem_filter.mpr ⟨hs, Reachable.refl _⟩
    refine ⟨A, B, s, hrA, hsB, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hB, ?_⟩
    intro x hx y hy hxy
    have heq : s(x,y) = s(r,s) := by
      by_contra hne
      have ha : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, by simpa using hne⟩
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_filter.mp hy).2.trans ha.symm.reachable⟩)
    rcases Sym2.eq_iff.mp heq with h | ⟨hx',_⟩
    · exact h
    · exact False.elim ((Finset.mem_sdiff.mp hx).2 (hx' ▸ hsB))
  · obtain ⟨s, hs, hsne⟩ : ∃ s ∈ S, s ≠ r := by
      by_contra! hall
      exact hn (Finset.ext fun x => by simpa [Finset.mem_singleton] using
        (show x ∈ S ↔ x = r from ⟨hall x, fun e => e ▸ hr⟩))
    refine ⟨{r}, S.erase r, s, by simp, Finset.mem_erase.mpr ⟨hsne,hs⟩, by simp,
      by simp [hr], ?_⟩
    intro x hx y hy hxy
    have : x = r := Finset.mem_singleton.mp hx
    exact (h ⟨y, (Finset.mem_erase.mp hy).2, this ▸ hxy⟩).elim

lemma mass_bound [Fintype W] (hT : T.IsAcyclic) (S : Finset V) (r : V) (hr : r ∈ S) :
    mass G (Fit T G S r) ≤ (S.card - 1 : ℚ) * Fintype.card W := by
  classical
  by_cases h : S = {r}
  · subst S
    rw [mass_zero G (fun u v _ D _ => fit_point T G r u D)]
    simp
  obtain ⟨A, B, s, hrA, hsB, hd, hu, hcross⟩ := exists_split T hT S r hr h
  have he : S.card = A.card+B.card := hu ▸ Finset.card_union_of_disjoint hd
  have h₁ : A.card < S.card := by have := card_pos.mpr ⟨s,hsB⟩; omega
  have h₂ : B.card < S.card := by have := card_pos.mpr ⟨r,hrA⟩; omega
  have hA := mass_bound hT A r hrA
  have hB := mass_bound hT B s hsB
  have hp := mass_plant T G B s
  have hm := mass_merge G (P := Fit T G A r) (Q := Plant T G B s) (R := Fit T G (A ∪ B) r)
    (fun u v _ D hD C hC => fit_glue T G hrA hd hcross hC (fun hu => by simpa [ground] using hD hu))
  rw [hu] at hm
  have he' : (S.card : ℚ) = (A.card : ℚ)+(B.card : ℚ) := by exact_mod_cast he
  nlinarith
termination_by S.card

end
end Erdos548.Proof11
