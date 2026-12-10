import Submission.Interfaces

/-! Concatenating a cyclically indexed family of disjoint physical paths makes *one*
simple cycle. This lemma includes a single long block and allows length-zero blocks. -/
namespace EG.Ct
open SimpleGraph Finset
open scoped Classical
noncomputable section

def rot : {n : ℕ} → Equiv.Perm (Fin n)
  | 0 => Equiv.refl _
  | _+1 => Equiv.addRight 1

theorem rot_val {n : ℕ} (i : Fin n) : (rot i).val = if i.val+1 < n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change (i+1).val = _
    rw [Fin.val_add_one]
    split_ifs <;> simp_all [Fin.ext_iff] <;> omega

variable {V : Type*} {G : SimpleGraph V}
structure Block (G : SimpleGraph V) where
  a : V
  b : V
  p : G.Walk a b
  path : p.IsPath

namespace Block
variable {n : ℕ} (B : Fin n → Block G)

def bridge (i : Fin n) := s((B i).b,(B (rot i)).a)

/-- Linearize the ring at its last bridge. `long` rules out loops and doubled edges. -/
theorem close (hn : 0 < n) (conn : ∀ i, G.Adj (B i).b (B (rot i)).a)
    (separate : ∀ i j, i ≠ j → ∀ v ∈ (B i).p.support, v ∉ (B j).p.support)
    (long : 3 ≤ n + (B ⟨0,hn⟩).p.length) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ ∀ e,
      e ∈ p.edges ↔ ∃ i, e ∈ (B i).p.edges ∨ e = bridge B i := by
  let z : Fin n := ⟨0,hn⟩
  have go (k : ℕ) (hk : k < n) : ∃ p : G.Walk (B z).a (B ⟨k,hk⟩).b,
      p.IsPath ∧ k + (B z).p.length ≤ p.length ∧
      (∀ v, v ∈ p.support ↔ ∃ i : Fin n, i.val ≤ k ∧ v ∈ (B i).p.support) ∧
      (∀ e, e ∈ p.edges ↔ (∃ i : Fin n, i.val ≤ k ∧ e ∈ (B i).p.edges) ∨
        ∃ i : Fin n, i.val < k ∧ e = bridge B i) := by
    induction k with
    | zero =>
      refine ⟨(B z).p,(B z).path,by omega,?_,?_⟩
      · intro v; constructor
        · exact fun h => ⟨z,le_rfl,h⟩
        · rintro ⟨i,hi,h⟩; rwa [show i = z from Fin.ext (by change i.val = 0; omega)] at h
      · intro e; constructor
        · exact fun h => Or.inl ⟨z,le_rfl,h⟩
        · rintro (⟨i,hi,h⟩|⟨i,hi,_⟩)
          · rwa [show i = z from Fin.ext (by change i.val = 0; omega)] at h
          · omega
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      let j : Fin n := ⟨k+1,hk⟩
      have nxt : rot i = j := Fin.ext (by rw [rot_val,if_pos hk])
      obtain ⟨p,hp,hL,hS,hE⟩ := ih i.isLt
      have c : G.Adj (B i).b (B j).a := nxt ▸ conn i
      let q := p.append (.cons c (B j).p)
      have su : q.support = p.support ++ (B j).p.support := by simp [q,Walk.support_append]
      have ed (e) : e ∈ q.edges ↔ e ∈ p.edges ∨ e = bridge B i ∨ e ∈ (B j).p.edges := by
        simp [q,bridge,nxt,i]
      refine ⟨q,(Walk.isPath_def _).mpr ?_,?_,?_,?_⟩
      · rw [su,List.nodup_append]
        refine ⟨hp.support_nodup,(B j).path.support_nodup,?_⟩
        intro v hv w hw eq
        obtain ⟨l,hl,hh⟩ := (hS v).1 hv
        exact separate l j (fun he => by simpa [he,j] using hl) _ hh (eq ▸ hw)
      · simp only [q,Walk.length_append,Walk.length_cons]; omega
      · intro v; rw [su,List.mem_append,hS]; constructor
        · rintro (⟨l,hl,h⟩|h)
          · exact ⟨l,by omega,h⟩
          · exact ⟨j,le_rfl,h⟩
        · rintro ⟨l,hl,h⟩; by_cases hh : l.val ≤ k
          · exact Or.inl ⟨l,hh,h⟩
          · exact Or.inr ((show l = j from Fin.ext (by dsimp [j]; omega)) ▸ h)
      · intro e; rw [ed,hE]; constructor
        · rintro ((⟨l,hl,h⟩|⟨l,hl,h⟩)|h|h)
          · exact Or.inl ⟨l,by omega,h⟩
          · exact Or.inr ⟨l,by omega,h⟩
          · exact Or.inr ⟨i,by simp [i],h⟩
          · exact Or.inl ⟨j,le_rfl,h⟩
        · rintro (⟨l,hl,h⟩|⟨l,hl,h⟩)
          · by_cases hh : l.val ≤ k
            · exact Or.inl (Or.inl ⟨l,hh,h⟩)
            · exact Or.inr (Or.inr ((show l = j from Fin.ext (by dsimp [j]; omega)) ▸ h))
          · by_cases hh : l.val < k
            · exact Or.inl (Or.inr ⟨l,hh,h⟩)
            · exact Or.inr (Or.inl ((show l = i from Fin.ext (by dsimp [i]; omega)) ▸ h))
  let last : Fin n := ⟨n-1,by omega⟩
  have wrap : rot last = z := Fin.ext (by simp [rot_val,last,z, show ¬(n-1+1<n) by omega])
  obtain ⟨p,hp,hL,_,hE⟩ := go _ last.isLt
  have c : G.Adj (B last).b (B z).a := wrap ▸ conn last
  refine ⟨_,.cons c p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hp,?_⟩,?_⟩
  · simp only [Walk.length_cons]; dsimp [last,z] at hL; omega
  · intro e
    simp only [Walk.edges_cons,List.mem_cons,hE]
    have eq : bridge B last = s((B last).b,(B z).a) := by rw [bridge, wrap]
    rw [← eq]
    constructor
    · rintro (h|⟨l,_,h⟩|⟨l,_,h⟩)
      · exact ⟨last,Or.inr h⟩
      · exact ⟨l,Or.inl h⟩
      · exact ⟨l,Or.inr h⟩
    · rintro ⟨l,h|h⟩
      · exact Or.inr (Or.inl ⟨l,by dsimp [last]; omega,h⟩)
      · by_cases hh : l = last
        · exact Or.inl (hh ▸ h)
        · exact Or.inr (Or.inr ⟨l,by have := Fin.val_ne_of_ne hh; dsimp [last] at *; omega,h⟩)
end Block
end
end EG.Ct
