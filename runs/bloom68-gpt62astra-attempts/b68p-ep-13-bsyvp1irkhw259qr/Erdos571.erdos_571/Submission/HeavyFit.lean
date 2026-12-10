import Submission.HeavyPack

/-! Assemble private paths, poles and both short anchors into a colored stretch fit. -/
namespace T571.HeavyAux
open Finset SimpleGraph
open scoped Classical
variable {X : Type} {G : SimpleGraph X} {c : X → Bool}

noncomputable def budget (D : Diagram) (m : ℕ) :=
  Fintype.card D.V + 2 + Fintype.card D.E*(m+2)

/-- Glue paths already oriented from `src` to `dst`. -/
theorem glue (D : Diagram) (m : ℕ) (hc : Proper G c) (u : Bool) (pole : D.V → X)
    (root : Bool → X) (Z : Finset X) (p : D.E → Seq X (m+1))
    (hpi : Function.Injective pole) (hri : Function.Injective root)
    (hpr : ∀ v b, pole v ≠ root b) (hP : ∀ v, pole v ∈ Z) (hA : ∀ b, root b ∈ Z)
    (hs : ∀ v, G.Adj (pole v) (root (D.col v)))
    (hpc : ∀ v, c (pole v) = (poleCol m (D.col v) ^^ u))
    (hrc : ∀ b, c (root b) = (!(poleCol m b) ^^ u))
    (hp : ∀ e, Realizes G Z (pole (D.src e)) (pole (D.dst e)) (p e))
    (hm : Function.Injective (fun ei : D.E × Fin m ↦ p ei.1 (inside ei.2))) :
    (stretch D m).Fits G c := by
  let midF (ei : D.E × Fin m) := p ei.1 (inside ei.2)
  let f : SV D m → X := Sum.elim (Sum.elim pole midF) root
  have hfresh (ei : D.E × Fin m) : midF ei ∉ Z := (hp ei.1).inside_fresh ei.2
  have hf : Function.Injective f := by
    apply Sum.elim_injective.mpr
    refine ⟨Sum.elim_injective.mpr ⟨hpi,hm,?_⟩,hri,?_⟩
    · intro v ei h
      exact hfresh ei (h ▸ hP v)
    · rintro (v|ei) b h
      · exact hpr v b h
      · change midF ei = root b at h
        exact hfresh ei (h.symm ▸ hA b)
  have hpos (e : D.E) (i : Fin (m+1+1)) : f (pos D m e i.val) = p e i := by
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact (hp e).start.symm
    | succ i =>
      by_cases h : i < m
      · simp [pos,h,mid,f,midF,inside]
      · have he : i = m := by omega
        subst i
        have eq : (⟨m+1,hi⟩ : Fin (m+1+1)) = Fin.last (m+1) := Fin.ext rfl
        simpa [pos,old,f,eq] using (hp e).stop.symm
  refine ⟨⟨f,hf⟩,?_,u,?_⟩
  · rintro (⟨e,i⟩|v)
    · change G.Adj (f (pos D m e i.castSucc.val)) (f (pos D m e i.succ.val))
      rw [hpos,hpos]
      exact (hp e).path.2 i
    · exact hs v
  · rintro ((v|⟨e,i⟩)|b)
    · exact hpc v
    · change c (p e (inside i)) = ((poleCol m (D.col (D.src e)) ^^ decide (i.val%2=0)) ^^ u)
      rw [path_color hc (hp e).path,(hp e).start,hpc]
      have eq : (inside i).val % 2 = 1 ↔ i.val%2=0 := by dsimp [inside]; omega
      simp only [eq]; exact Bool.xor_right_comm ..
    · exact hrc b

/-- Embed any finite diagram, including one with repeated endpoint pairs,
from sufficiently many mutually robustly linked left and right poles. -/
theorem rectangle_fit [Nonempty X] (D : Diagram) (m : ℕ) (hc : Proper G c)
    (w v : X) (hwv : w ≠ v) (I J : Finset X)
    (hi : Fintype.card D.V < I.card) (hj : Fintype.card D.V < J.card)
    (hIZ : Disjoint I {w,v}) (hJZ : Disjoint J {w,v}) (hIJ : Disjoint I J)
    (hw : ∀ x ∈ I, G.Adj w x) (hv : ∀ y ∈ J, G.Adj v y)
    (hlink : ∀ x ∈ I, ∀ y ∈ J, Link G (m+1) (budget D m) x y) : (stretch D m).Fits G c := by
  classical
  obtain ⟨il⟩ := Function.Embedding.nonempty_of_card_le (α := D.V) (β := ↥I) (by simpa using hi.le)
  obtain ⟨ir⟩ := Function.Embedding.nonempty_of_card_le (α := D.V) (β := ↥J) (by simpa using hj.le)
  let l (a : D.V) := (il a : X)
  let r (a : D.V) := (ir a : X)
  have hl (a) : l a ∈ I := (il a).property
  have hr (a) : r a ∈ J := (ir a).property
  have hli : Function.Injective l := fun _ _ h ↦ il.injective (Subtype.ext h)
  have hri : Function.Injective r := fun _ _ h ↦ ir.injective (Subtype.ext h)
  have hne {x y : X} (hx : x ∈ I) (hy : y ∈ J) : x ≠ y := fun eq ↦ disjoint_left.mp hIJ hx (eq ▸ hy)
  let pole (a : D.V) := if D.col a then r a else l a
  let root (b : Bool) := if b then v else w
  have hpI : Function.Injective pole := by
    intro a b eq
    cases ha : D.col a <;> cases hb : D.col b
    · exact hli (by simpa [pole,ha,hb] using eq)
    · exact False.elim (hne (hl a) (hr b) (by simpa [pole,ha,hb] using eq))
    · exact False.elim (hne (hl b) (hr a) (by simpa [pole,ha,hb] using eq.symm))
    · exact hri (by simpa [pole,ha,hb] using eq)
  have hrI : Function.Injective root := by
    intro a b eq
    cases a <;> cases b <;> simp_all only [root,Bool.false_eq_true,if_false,if_true,ne_eq,eq_comm]
  have hroot (b : Bool) : root b ∈ ({w,v} : Finset X) := by cases b <;> simp [root]
  have hpr (a b) : pole a ≠ root b := by
    cases ha : D.col a
    · intro eq
      exact disjoint_left.mp hIZ (hl a) ((show l a = root b by simpa [pole,ha] using eq) ▸ hroot b)
    · intro eq
      exact disjoint_left.mp hJZ (hr a) ((show r a = root b by simpa [pole,ha] using eq) ▸ hroot b)
  have hshort (a) : G.Adj (pole a) (root (D.col a)) := by
    cases ha : D.col a
    · simpa [pole,root,ha] using (hw _ (hl a)).symm
    · simpa [pole,root,ha] using (hv _ (hr a)).symm
  let u := !(c w)
  have hcI (x) (hx : x ∈ I) : c x = u := Bool.eq_not_of_ne (hc (hw x hx)).symm
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hi)
  obtain ⟨y₀,hy₀⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hj)
  have hcJ (y) (hy : y ∈ J) : c y = (poleCol m true ^^ u) := by
    obtain ⟨p,hp⟩ := hlink x hx y hy (hne hx hy) ∅ (by simp)
    have h := path_color hc hp.path (Fin.last (m+1))
    rw [hp.start,hp.stop,hcI x hx] at h
    have he : (m+1)%2=1 ↔ m%2=0 := by omega
    by_cases hpar : m%2=0 <;> simpa [poleCol,he,hpar] using h
  have hcP (a) : c (pole a) = (poleCol m (D.col a) ^^ u) := by
    cases ha : D.col a
    · simpa [pole,ha,poleCol] using hcI (l a) (hl a)
    · simpa [pole,ha] using hcJ (r a) (hr a)
  have hcA (b) : c (root b) = (!(poleCol m b) ^^ u) := by
    cases b
    · simp [root,poleCol,u]
    · have h := Bool.eq_not_of_ne (hc (hv y₀ hy₀))
      simpa only [root,if_true,hcJ y₀ hy₀,Bool.not_xor] using h
  have edgeLink (e : D.E) : Link G (m+1) (budget D m) (pole (D.src e)) (pole (D.dst e)) := by
    have hh := D.proper e
    cases ha : D.col (D.src e) <;> cases hb : D.col (D.dst e)
    · exact False.elim (hh (ha.trans hb.symm))
    · simpa [pole,ha,hb] using hlink _ (hl (D.src e)) _ (hr (D.dst e))
    · simpa [pole,ha,hb] using (hlink _ (hl (D.dst e)) _ (hr (D.src e))).symm
    · exact False.elim (hh (ha.trans hb.symm))
  let Z := univ.image pole ∪ univ.image root
  have hZ : Z.card ≤ Fintype.card D.V + 2 := (card_union_le ..).trans (Nat.add_le_add
    (by simpa using (card_image_le (s := univ) (f := pole)))
    (by simpa using (card_image_le (s := univ) (f := root))))
  obtain ⟨p,hp,hm⟩ := pack m (budget D m) Z (pole ∘ D.src) (pole ∘ D.dst)
    (Nat.add_le_add_right hZ _) (fun e eq ↦ D.proper e (congrArg D.col (hpI eq))) edgeLink
  exact glue D m hc u pole root Z p hpI hrI hpr
    (fun a ↦ mem_union_left _ (mem_image_of_mem _ (mem_univ a)))
    (fun b ↦ mem_union_right _ (mem_image_of_mem _ (mem_univ b))) hshort hcP hcA hp hm

end T571.HeavyAux
