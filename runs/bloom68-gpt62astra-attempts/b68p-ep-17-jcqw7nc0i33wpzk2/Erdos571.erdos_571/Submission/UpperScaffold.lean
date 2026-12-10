import Submission.UpperEmbed
import Submission.UpperChain
import Submission.UpperFan

namespace E571.UpperProof
open Finset
variable {W : Type} {F : Frame} {G : SimpleGraph W} {k j : ℕ}

/-- Enough budget to concatenate all links of a route in a fully reserved layout. -/
def budget (F : Frame) (k j : ℕ) := reserve F k + (k+2) + (k+1)*(j+3)
def width (F : Frame) (k j : ℕ) := budget F k j + Fintype.card F.V + 3
def fanCost (F : Frame) (k j : ℕ) := j*(Fintype.card F.V + 1) + (Fintype.card F.V + j*(reserve F k + 1))

theorem embedIn {α β : Type} [Fintype α] (s : Finset β) (h : Fintype.card α ≤ s.card) :
    ∃ f : α ↪ β, ∀ x, f x ∈ s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_iff_card_le.mpr (show Fintype.card α ≤ Fintype.card s by simpa using h)
  exact ⟨f.trans (Function.Embedding.subtype _),fun x => (f x).2⟩

theorem two_core {x y : W} {a b : F.V ↪ W} (hxy : x ≠ y) (hxa : ∀ v, G.Adj x (a v))
    (hyb : ∀ v, G.Adj y (b v)) (hxb : ∀ v, x ≠ b v) (hya : ∀ v, y ≠ a v) (hab : ∀ u v, a u ≠ b v) :
    ∃ C : Core F G, (∀ v, F.col v = false → C.f (.inr v) = a v) ∧ (∀ v, F.col v = true → C.f (.inr v) = b v) := by
  let pole (s : Bool) := bif s then y else x
  let old (v : F.V) := bif F.col v then b v else a v
  refine ⟨mkCore pole old ?_ ?_ ?_ ?_,?_,?_⟩
  · intro s t; cases s <;> cases t <;> simp [pole,hxy,hxy.symm]
  · intro u v; cases h : F.col u <;> cases h' : F.col v <;> simp [old,h,h',hab,Ne.symm (hab _ _)]
  · intro s v; cases s <;> cases h : F.col v <;> simp [old,pole,h,(hxa v).ne,(hyb v).ne,hxb,hya]
  · intro v; cases h : F.col v <;> simp [pole,old,h,hxa,hyb]
  · intro v h; change old v = _; simp [old,h]
  · intro v h; change old v = _; simp [old,h]

theorem scaffold [Fintype W] [DecidableRel G.Adj] {D : ℕ} (hd : ∀ v, G.degree v ≤ D) (hj : 0<j) (hjl : j≤k+1)
    (S : Bool → Finset W) (hsize : ∀ s, width F k j ≤ (S s).card)
    (hanchor : ∀ s, ∃ (x : W) (A : Finset W), A ⊆ S s ∧ Fintype.card F.V ≤ A.card ∧ ∀ v∈A, G.Adj x v)
    (hlink : ∀ u∈S false, ∀ z∈S true, Robust G j u z (budget F k j))
    (hmany : ∀ u∈S false, ∃ P : Finset (Tuple W j), (∀ p∈P, Valid G p ∧ first p=u ∧ last p∈S true) ∧ fanCost F k j * D^(j-1) < P.card) : F.Anchored k G := by
  classical
  let l := k+1
  let n := l/j-1
  let r := l%j
  have hdiv : n+1 = l/j := by have := (Nat.div_pos (show j≤l from hjl) hj); dsimp [n];omega
  have hr : r<j := Nat.mod_lt _ hj
  have hal : (n+1)*j+r = k+1 := by rw [hdiv,Nat.mul_comm]; exact Nat.div_add_mod ..
  have hnl : n+1 ≤ k+1 := hdiv.le.trans (Nat.div_le_self ..)
  obtain ⟨x,A,hA,hAc,hxa⟩ := hanchor (turn (n+1) true)
  obtain ⟨va,hva⟩ := embedIn A hAc
  let T₀ := insert x (univ.image va)
  have htc : T₀.card ≤ Fintype.card F.V + 1 := by
    exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq (by simp)) _)
  obtain ⟨u,hu,hu'⟩ := exists_mem_notMem_of_card_lt_card (show T₀.card < (S false).card by have := hsize false; unfold width at this; omega)
  obtain ⟨P,hp,hpc⟩ := hmany u hu
  have hfc : j*T₀.card+(Fintype.card F.V+r*(reserve F k+1)) ≤ fanCost F k j :=
    Nat.add_le_add (Nat.mul_le_mul_left _ htc) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr.le) _)
  obtain ⟨y,hy,B,hBc,hB⟩ := fan hd P u (S true) T₀ (Fintype.card F.V) (reserve F k+1) hp hu' hr
    ((Nat.mul_le_mul_right _ hfc).trans_lt hpc)
  obtain ⟨vb,hvb⟩ := embedIn B hBc
  have hxT : x ∈ T₀ := mem_insert_self ..
  have haT (v) : va v ∈ T₀ := mem_insert_of_mem (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
  have hab (v w) : va v ≠ vb w := fun e => (hB _ (hvb w)).2.1 (e ▸ haT v)
  obtain ⟨C,h0,h1⟩ := two_core (x:=x) (y:=y) (a:=va) (b:=vb) (fun e => hy (e ▸ hxT)) (fun v => hxa _ (hva v)) (fun v => (hB _ (hvb v)).1)
    (fun v e => (hB _ (hvb v)).2.1 (e ▸ hxT)) (fun v e => hy (e ▸ haT v)) hab
  apply anchored_robust C; intro e
  rw [h0 _ (F.src_col e),h1 _ (F.dst_col e)]
  let a := va (F.src e); let b := vb (F.dst e)
  intro T hT
  obtain ⟨q,hq,hqb,hqz,ha⟩ := (hB b (hvb _)).2.2 (insert a T) ((card_insert_le ..).trans (Nat.add_le_add_right hT _))
  let Q := reverse q
  have hQa : a ∉ verts Q := by
    intro hm; obtain ⟨i,ei⟩ := mem_verts.mp hm; change q i.rev = a at ei
    have hn (i : Fin (r+1)) : q i ≠ a := Fin.cases (fun eq => hab _ _ (eq.symm.trans hqb)) (fun t eq => ha t (eq ▸ mem_insert_self ..)) i
    exact hn _ ei
  have hQT (i : Fin (r+1)) (hi : i.val < r) : Q i ∉ T := by
    have hrev : i.rev.val = r-i.val := by simp [Fin.rev]
    let t : Fin r := ⟨i.rev.val-1,by omega⟩
    have he : t.succ = i.rev := Fin.ext (by simp [t];omega)
    change q i.rev ∉ T; rw [←he]; exact fun hm => ha _ (mem_insert_of_mem hm)
  have hz : a ≠ last q := fun eq => hQa (mem_verts.mpr ⟨0,(first_reverse q).trans eq.symm⟩)
  have hb : (T ∪ verts Q).card + (n+1)*(j+3) ≤ budget F k j := by
    have hqle : r+1 ≤ k+2 := by omega
    exact Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hT ((card_verts Q).trans hqle))) (Nat.mul_le_mul_right _ hnl)
  have hl := chain (fun s => (show budget F k j < width F k j by unfold width; omega).trans_le (hsize s)) hlink n true (hA (hva (F.src e))) hqz hz _ hb
  have hf := link_onto hq.reverse (first_reverse q) ((last_reverse q).trans hqb) hQa hQT hl
  rwa [hal] at hf
end E571.UpperProof
