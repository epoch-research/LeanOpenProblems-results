import Submission.PureCubeModel

/-! Relabeling the four columns preserves both cube tests and both counts. -/
namespace Erdos1020.Blocks.Cube.Pure
open Finset

def tailPerm (p : Equiv.Perm (Fin 4)) (i : Fin 4) : Equiv.Perm (Fin 3) :=
  (finSuccAboveEquiv i).trans ((p.subtypeEquiv (fun j => show j ≠ i ↔ p j ≠ p i by simp)).trans
    (finSuccAboveEquiv (p i)).symm)
lemma tailPerm_apply (p : Equiv.Perm (Fin 4)) (i : Fin 4) (j : Fin 3) :
    (p i).succAbove (tailPerm p i j) = p (i.succAbove j) := by
  change ((finSuccAboveEquiv (p i)) (tailPerm p i j)).val = _
  simp [tailPerm,finSuccAboveEquiv_apply]

def coord {n : ℕ} (p : Equiv.Perm (Fin n)) := p.arrowCongr (Equiv.refl (Fin 4))
@[simp] lemma coord_apply {n} (p : Equiv.Perm (Fin n)) (a : Fin n → Fin 4) (j : Fin n) :
    coord p a j = a (p.symm j) := rfl
@[simp] lemma coord_symm_apply {n} (p : Equiv.Perm (Fin n)) (a : Fin n → Fin 4) (j : Fin n) :
    (coord p).symm a j = a (p j) := rfl

def permG (p : Equiv.Perm (Fin 4)) (G : Finset Cell) := G.map (coord p).toEmbedding
def permM (p : Equiv.Perm (Fin 4)) (M : Fin 4 → Finset Tail) (j : Fin 4) :=
  (M (p.symm j)).map (coord (tailPerm p (p.symm j))).toEmbedding

private lemma insert_perm (p : Equiv.Perm (Fin 4)) (i : Fin 4) (a : Tail) (z : Fin 4) :
    (coord p).symm ((p i).insertNth z a) = i.insertNth z ((coord (tailPerm p i)).symm a) := by
  ext j; cases j using Fin.succAboveCases i
  · simp
  · rename_i k; simp [← tailPerm_apply p i k]

theorem perm_valid {G M} (v : Valid G M) (p : Equiv.Perm (Fin 4)) : Valid (permG p G) (permM p M) := by
  have GI (x : Cell) : x ∈ permG p G ↔ (coord p).symm x ∈ G := mem_map_equiv
  have MI (i : Fin 4) (a : Tail) : a ∈ permM p M (p i) ↔ (coord (tailPerm p i)).symm a ∈ M i := by
    simp only [permM,Equiv.symm_apply_apply,mem_map_equiv]
  constructor
  · intro x hx y le; exact (GI _).2 (v.up _ ((GI _).1 hx) _ (fun j => le (p j)))
  · intro j a ha b le; obtain ⟨i,rfl⟩ := p.surjective j
    exact (MI i _).2 (v.down i _ ((MI i _).1 ha) _ (fun k => le (tailPerm p i k)))
  · intro j a ha hd k; obtain ⟨i,rfl⟩ := p.surjective j
    obtain ⟨k,rfl⟩ := (tailPerm p i).surjective k
    exact v.minima i (fun t => (coord (tailPerm p i)).symm (a t))
      (fun t => (MI i _).1 (ha t)) (fun c => hd (tailPerm p i c)) k
  · intro j a ha z; obtain ⟨i,rfl⟩ := p.surjective j
    rw [GI,insert_perm]; exact v.fiber _ _ ((MI i _).1 ha) _
  · intro j a ha w hd hne; obtain ⟨i,rfl⟩ := p.surjective j
    obtain ⟨t,ht⟩ := v.diag i _ ((MI i _).1 ha) (fun t => (coord p).symm (w t))
      (fun c => hd (p c)) (by intro t c; rw [← insert_perm]; exact hne t (p c))
    exact ⟨t,(GI _).2 ht⟩

@[simp] theorem permG_card (p : Equiv.Perm (Fin 4)) (G : Finset Cell) : (permG p G).card = G.card := card_map ..
@[simp] theorem permM_sum (p : Equiv.Perm (Fin 4)) (M : Fin 4 → Finset Tail) :
    ∑ j, (permM p M j).card = ∑ i, (M i).card := by simp only [permM,card_map]; exact p.symm.sum_comp (fun i => (M i).card)

end Erdos1020.Blocks.Cube.Pure
