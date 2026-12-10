import Submission.Proof.FiberSweepMovie

/-! Compiling an actual multiple contact to adjacent edits. The old tape
remains a prefix of the movie (all previously captured marks are still
available). No enumeration or simple-crossing assumption on the order change. -/
namespace Research104.FiberSweep
noncomputable section
open scoped Classical
variable {G : Type*} [Fintype G]

private theorem bubble (pre l r : List G) (a : G) (nd : (l++a::r).Nodup) (m : Movie G (pre++(l++a::r))) (p : ℝ) :
    ∃ m' : Movie G (pre++(a::(l++r))), m.states ⊆ m'.states ∧ m'.budget p = m.budget p + l.length*(3*p) := by
  induction l generalizing pre with
  | nil => exact ⟨m,fun _ h => h,by simp⟩
  | cons b l ih =>
    have old : pre++(b::l++a::r)=(pre++[b])++(l++a::r) := by simp
    have nd' := (List.nodup_cons.mp nd).2
    have transport {u v : List G} (h : u=v) (m : Movie G u) :
        ∃ m' : Movie G v, m.states=m'.states ∧ m.budget p=m'.budget p := by subst v; exact ⟨m,rfl,rfl⟩
    obtain ⟨m₀,st₀,b₀⟩ := transport old m
    obtain ⟨m₁,st₁,b₁⟩ := ih (pre++[b]) nd' m₀
    obtain ⟨m₂,st₂,b₂⟩ := transport (show (pre++[b])++a::(l++r)=pre++b::a::(l++r) by simp) m₁
    have nd₂ : (b::a::(l++r)).Nodup := (List.perm_middle.cons b).nodup_iff.mp nd
    let m' := m₂.step (Edit.swap pre b a (l++r) nd₂)
    refine ⟨m',?_,?_⟩
    · rw [st₀] ; exact st₁.trans ((st₂ ▸ Finset.subset_insert ..) : m₁.states ⊆ m'.states)
    · simp only [m',Movie.budget,Edit.cost,←b₂,b₁,←b₀,List.length_cons,Nat.cast_add,Nat.cast_one]; ring

private theorem cast_movie {u v : List G} (h : u=v) (m : Movie G u) (p : ℝ) :
    ∃ m' : Movie G v, m.states=m'.states ∧ m.budget p=m'.budget p := by subst v; exact ⟨m,rfl,rfl⟩

/-- Prescribed before/after orders on the SAME block. Charged at most
`3 p * choose k 2`, even for simultaneous tangencies or a full reversal. -/
theorem collision_script (p : ℝ) (hp : 0≤p) (pre u v post : List G) (pe : u.Perm v) (nd : (u++post).Nodup)
    (m : Movie G (pre++(u++post))) : ∃ m' : Movie G (pre++(v++post)), m.states ⊆ m'.states ∧
      m'.budget p ≤ m.budget p + (v.length.choose 2 : ℕ)*(3*p) := by
  induction v generalizing u pre with
  | nil => obtain rfl := List.Perm.eq_nil pe; exact ⟨m,fun _ h => h,by simp⟩
  | cons a v ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem (pe.mem_iff.mpr (List.mem_cons_self ..))
    obtain ⟨m₀,st₀,b₀⟩ := cast_movie (show pre++((l++a::r)++post)=pre++(l++a::(r++post)) by simp) m p
    obtain ⟨m₁,st₁,b₁⟩ := bubble pre l (r++post) a (by simpa using nd) m₀ p
    obtain ⟨m₂,st₂,b₂⟩ := cast_movie (show pre++(a::(l++(r++post)))=(pre++[a])++((l++r)++post) by simp) m₁ p
    have per : (l++r).Perm v := (List.perm_middle.symm.trans pe).cons_inv
    have nd' : ((l++r)++post).Nodup := by
      exact (List.perm_middle.append_right post).nodup_iff.mp nd |>.of_cons
    obtain ⟨m₃,st₃,b₃⟩ := ih (pre++[a]) (l++r) per nd' m₂
    obtain ⟨out,st,b⟩ := cast_movie (show (pre++[a])++(v++post)=pre++((a::v)++post) by simp) m₃ p
    refine ⟨out,?_,?_⟩
    · rw [st₀,←st]; exact st₁.trans (st₂ ▸ st₃)
    · have len : (l.length:ℝ) ≤ v.length := by exact_mod_cast (by have := per.length_eq; simp at this; omega : l.length≤v.length)
      rw [←b] ; simp only [List.length_cons,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
      rw [←b₂,b₁,←b₀] at b₃; nlinarith [mul_le_mul_of_nonneg_right len (by positivity : 0≤3*p)]

end
end Research104.FiberSweep
