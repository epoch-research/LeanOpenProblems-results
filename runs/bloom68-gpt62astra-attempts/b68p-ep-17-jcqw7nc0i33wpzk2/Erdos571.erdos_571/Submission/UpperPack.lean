import Submission.UpperLift
import Submission.UpperColor

namespace E571.UpperProof
open Finset

/-- Greedy packing in a relation with bounded conflict neighborhoods. -/
theorem pack {α : Type*} (S : Finset α) (bad : α → α → Prop) (refl : ∀ a, bad a a) (sym : Symmetric bad) (N : ℕ)
    (hb : ∀ a∈S, ∀ R⊆S, (∀ x∈R, bad a x) → R.card≤N) :
    ∃ I⊆S, S.card ≤ I.card*N ∧ ∀ a∈I, ∀ b∈I, a≠b → ¬bad a b := by
  classical
  let good (I : Finset α) := ∀ a∈I, ∀ b∈I, a≠b → ¬bad a b
  let all := S.powerset.filter good
  have h₀ : ∅∈all := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good]⟩
  obtain ⟨I,hI,hm⟩ := all.exists_max_image card ⟨_,h₀⟩
  obtain ⟨hs,hg⟩ := mem_filter.mp hI; have his := mem_powerset.mp hs
  refine ⟨I,his,?_,hg⟩
  apply count_cover (fun a => S.filter (bad a)) _ (fun a ha => hb _ (his ha) _ (filter_subset ..) (fun x hx => (mem_filter.mp hx).2))
  intro x hx; by_contra! hn
  have hnot (a) (ha : a∈I) : ¬bad a x := fun h => hn _ ha (mem_filter.mpr ⟨hx,h⟩)
  have hx' : x∉I := fun h => hnot _ h (refl _)
  have hnew : insert x I ∈ all := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx his),?_⟩
    intro a ha b hb hn; rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · contradiction
    · exact fun h => hnot _ hb' (sym h)
    · exact hnot _ ha'
    · exact hg _ ha' _ hb' hn
  have hcard := hm _ hnew; simp [card_insert_of_notMem hx'] at hcard

def body {W : Type} {k : ℕ} (p : Tuple W (k+3)) := slice p 1 (k+1) (by omega)

theorem body_inj {W : Type} {k : ℕ} {p q : Tuple W (k+3)} (h₀ : first p=first q) (h₁ : last p=last q) (he : body p=body q) : p=q := by
  funext i; by_cases h : i.val=0
  · have hi : i=0 := Fin.ext h; subst i; exact h₀
  by_cases h' : i.val=k+3
  · have hi : i=Fin.last (k+3) := Fin.ext h'; subst i; exact h₁
  simpa only [body,slice,show 1+(i.val-1)=i.val by omega,Fin.eta] using congrFun he ⟨i.val-1,by omega⟩

theorem light_packing {W : Type} [Fintype W] [Nonempty W] {F : Frame} {k L D : ℕ} (G : SimpleGraph W) [DecidableRel G.Adj]
    {b C : ℝ} (hb : 0≤b) (hC : 0<C)
    (hub : ∀ {X : Type} [Fintype X] (J : SimpleGraph X) [DecidableRel J.Adj], ¬ F.Occurs J → (J.edgeFinset.card : ℝ) ≤ C*(Fintype.card X : ℝ)^(1+b))
    (hR : F.Rigid) (hn : ¬F.Anchored k G) (hd : ∀ v, G.degree v ≤ D)
    (S : Finset (Tuple W (k+3))) (hs : ∀ p∈S, Valid G p) (hl : Light S (k+1) L) :
    ∃ m : ℕ, S.card ≤ Fintype.card W^2 * ((k+4)^(k+4)*(L+k*(L*L))) * m ∧ (m : ℝ) ≤ C*(2*D : ℝ)^(1+b) := by
  classical
  obtain ⟨col,R,hRS,hcol,hRc⟩ := color_family S (fun p hp => (hs _ hp).1)
  let xy (p : Tuple W (k+3)) := (first p,last p)
  obtain ⟨⟨x,y⟩,_,hP⟩ := exists_large_fiber (s := R) (t := (univ : Finset (W×W))) (f := xy) univ_nonempty (fun _ _ => mem_univ _)
  let P := R.filter (fun p => xy p=(x,y))
  have hp {p} (h : p∈P) : p∈S := hRS (mem_filter.mp h).1
  have hx {p} (h : p∈P) : first p=x := congrArg Prod.fst (mem_filter.mp h).2
  have hy {p} (h : p∈P) : last p=y := congrArg Prod.snd (mem_filter.mp h).2
  have hpi {p q} (h : p∈P) (h' : q∈P) := body_inj ((hx h).trans (hx h').symm) ((hy h).trans (hy h').symm)
  let pair (p : Tuple W (k+3)) := (first (body p),last (body p))
  let Clash (p q : Tuple W (k+3)) := pair p=pair q ∨ ∃ i : Fin k, inner (body p) i=inner (body q) i
  obtain ⟨I,hI,hIc,hind⟩ := pack P Clash (fun _ => Or.inl rfl) (fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun ⟨i,e⟩ => Or.inr ⟨i,e.symm⟩))
    (L+k*(L*L)) (by
      intro p hpp Q hQ hcl
      let A := Q.filter (fun q => pair p=pair q)
      let B := Q.filter (fun q => pair p≠pair q)
      have ha : A.card ≤ L := by
        refine le_trans ?_ (hl 1 (k+1) (by omega) (by omega) le_rfl (pair p).1 (pair p).2)
        apply count_maps (f := body)
        · intro q hh; obtain ⟨hm,he⟩ := mem_filter.mp hh; exact mem_ends.mpr ⟨mem_img.mpr ⟨q,hp (hQ hm),rfl⟩,congrArg Prod.fst he.symm,congrArg Prod.snd he.symm⟩
        · intro q hq q' hq'; exact hpi (hQ (mem_filter.mp hq).1) (hQ (mem_filter.mp hq').1)
      have hb' : B.card ≤ k*(L*L) := by
        have h := count_cover (s := B) (idx := (univ : Finset (Fin k))) (fun i => B.filter (fun q => inner (body q) i=inner (body p) i)) (M := L*L) (by
          intro q hq; obtain ⟨hm,he⟩ := mem_filter.mp hq; obtain ⟨i,hi⟩ := (hcl q hm).resolve_left he
          exact ⟨i,mem_univ _,mem_filter.mpr ⟨hq,hi.symm⟩⟩) (by
          intro i _; let pos : Fin (k+3+1) := ⟨1+(i.val+1),by omega⟩
          have hs {q} (hq : q∈B.filter (fun q => inner (body q) i=inner (body p) i)) := hQ (mem_filter.mp (mem_filter.mp hq).1).1
          exact split_count (S := S) (fun q hq => hp (hs hq)) x (inner (body p) i) y pos
            (hl _ _ _ (by dsimp [pos];omega) (by dsimp [pos];omega)) (hl _ _ _ (by dsimp [pos];omega) (by dsimp [pos];omega))
            (fun q hq => ⟨hx (hs hq),(mem_filter.mp hq).2,hy (hs hq)⟩))
        simpa using h
      have he : A.card+B.card=Q.card := card_filter_add_card_filter_not ..
      exact he ▸ Nat.add_le_add ha hb')
  let T := img I body
  have hcount : I.card ≤ T.card := count_maps (f := body) (fun _ hi => mem_img.mpr ⟨_,hi,rfl⟩) (fun _ hi _ hj => hpi (hI hi) (hI hj))
  have hmain : S.card ≤ Fintype.card W^2 * ((k+4)^(k+4)*(L+k*(L*L))) * T.card := by
    have hP' : R.card ≤ (Fintype.card W * Fintype.card W)*P.card := by simpa only [card_univ,Fintype.card_prod] using hP
    exact hRc.trans ((Nat.mul_le_mul_right _ (hP'.trans (Nat.mul_le_mul_left _ (hIc.trans (Nat.mul_le_mul_right _ hcount))))).trans_eq (by ring))
  refine ⟨T.card,hmain,?_⟩
  by_cases hem : T.Nonempty
  · obtain ⟨q,hq⟩ := hem; obtain ⟨p₀,h₀,_⟩ := mem_img.mp hq
    have hcp (p) (h : p∈P) (i) := hcol p (mem_filter.mp h).1 i
    let c (w : W) := (col w).val
    refine private_bound hb hC hub hR hn hd T ?_ x y c ?_ ?_ ?_ ?_ ?_ ?_
    · rintro _ h; obtain ⟨p,hp',rfl⟩ := mem_img.mp h; exact (hs _ (hp (hI hp'))).slice _ _ _
    · rw [←hx (hI h₀)]; exact congrArg Fin.val (hcp _ (hI h₀) 0)
    · rw [←hy (hI h₀)]; exact congrArg Fin.val (hcp _ (hI h₀) (Fin.last _))
    · rintro _ h; obtain ⟨p,hi,rfl⟩ := mem_img.mp h; intro i; exact (congrArg Fin.val (hcp _ (hI hi) ⟨1+i.val,by omega⟩)).trans (Nat.add_comm ..)
    · rintro _ h; obtain ⟨p,hi,rfl⟩ := mem_img.mp h; rw [←hx (hI hi),←hy (hI hi)]
      refine ⟨(hs _ (hp (hI hi))).2 0,?_⟩
      convert ((hs _ (hp (hI hi))).2 (Fin.last (k+2))).symm using 2 <;> apply congrArg p <;> apply Fin.ext <;> simp [body,slice,last] <;> omega
    · rintro _ h _ h'; obtain ⟨p,hi,rfl⟩ := mem_img.mp h; obtain ⟨q,hj,rfl⟩ := mem_img.mp h'; intro he
      exact congrArg body (by by_contra hn; exact hind _ hi _ hj hn (Or.inl he))
    · rintro _ h _ h'; obtain ⟨p,hi,rfl⟩ := mem_img.mp h; obtain ⟨q,hj,rfl⟩ := mem_img.mp h'; intro i j he
      have hc := (hcp p (hI hi) ⟨1+(i.val+1),by omega⟩).symm.trans ((congrArg col he).trans (hcp q (hI hj) ⟨1+(j.val+1),by omega⟩))
      obtain rfl : i=j := Fin.ext (by have hh := congrArg Fin.val hc; change 1+(i.val+1)=1+(j.val+1) at hh;omega)
      exact congrArg body (by by_contra hn; exact hind _ hi _ hj hn (Or.inr ⟨i,he⟩))
  · rw [not_nonempty_iff_eq_empty.mp hem]; simp; positivity
end E571.UpperProof
