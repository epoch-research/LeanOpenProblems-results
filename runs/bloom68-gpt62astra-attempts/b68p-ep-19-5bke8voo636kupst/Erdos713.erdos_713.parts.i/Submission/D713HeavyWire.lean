import Submission.D713DeckDefs

/-! Coordinates on the routed grid, measured from routers toward terminals.
Only the first and last coordinates are identified between distinct legs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Heavy.Wire
open SimpleGraph Finset Function D713.Route
open scoped Classical
noncomputable section
variable {V Z : Type*} {J : SimpleGraph V} {l : Labels V Z} {T : Finset V} {r : ℕ}
variable (net : Grid J l T r 7 8)

abbrev leg (i : Fin 7) (j : Fin 8) := ((net.fan j).p i).reverse

def vertex (i : Fin 7) (j : Fin 8) (k : ℕ) := (leg net i j).getVert k

theorem length_leg (i j) : (leg net i j).length = r := by rw [Walk.length_reverse,(net.fan j).len]
@[simp] theorem start (i j) : vertex net i j 0 = net.router i := Walk.getVert_zero _
@[simp] theorem finish (i j) : vertex net i j r = (net.fan j).t := by
  unfold vertex; simpa only [length_leg] using (leg net i j).getVert_length

theorem consecutive (i j) {k : ℕ} (hk : k < r) : J.Adj (vertex net i j k) (vertex net i j (k+1)) :=
  (leg net i j).adj_getVert_succ (by rwa [length_leg])

theorem step_inj (i j) {k t : ℕ} (hk : k ≤ r) (ht : t ≤ r) (eqn : vertex net i j k = vertex net i j t) : k = t := by
  apply ((net.fan j).valid i).1.reverse.getVert_injOn _ _ eqn <;> change _ ≤ (leg net i j).length <;> rwa [length_leg]

theorem named (i j k) : Sum.inl (vertex net i j k) ∈ names l ((net.fan j).p i) := by
  rw [← names_rev]; simp only [names,inl_mem_disjSum,List.mem_toFinset]; exact (leg net i j).getVert_mem_support k

inductive Pos (r : ℕ) where
  | point (i : Fin 7)
  | terminal (j : Fin 8)
  | inner (i : Fin 7) (j : Fin 8) (k : {t : ℕ // 0 < t ∧ t < r})

def loc (r : ℕ) (i : Fin 7) (j : Fin 8) (k : ℕ) : Pos r :=
  if h : k = 0 then .point i else if h' : k < r then .inner i j ⟨k,Nat.pos_of_ne_zero h,h'⟩ else .terminal j

def place : Pos r → V
  | .point i => net.router i
  | .terminal j => (net.fan j).t
  | .inner i j k => vertex net i j k

theorem place_loc (i j) {k} (hk : k ≤ r) : place net (loc r i j k) = vertex net i j k := by
  unfold loc; split_ifs with h h'
  · subst k; exact (start net i j).symm
  · rfl
  · obtain rfl : k = r := by omega
    exact (finish net i j).symm

/-- Translate the grid's names-level collision rule to normalized coordinates. -/
theorem loc_eq (hr : 0 < r) {i i' j j' k k'} (hk : k ≤ r) (hk' : k' ≤ r)
    (eqn : vertex net i j k = vertex net i' j' k') : loc r i j k = loc r i' j' k' := by
  by_cases same : (i,j)=(i',j')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rw [step_inj net i j hk hk' eqn]
  · have col := net.collision hr same (named net i j k) (eqn ▸ named net i' j' k')
    rcases col with ⟨rfl,e⟩|⟨rfl,e⟩
    · have a := Sum.inl.inj e
      have h := step_inj net i j hk le_rfl (a.trans (finish net i j).symm)
      have h' := step_inj net i' j hk' le_rfl (eqn.symm.trans (a.trans (finish net i' j).symm))
      simp only [h,h',loc,dif_neg hr.ne',dif_neg (lt_irrefl r)]
    · have a := Sum.inl.inj e
      have h := step_inj net i j hk (Nat.zero_le r) (a.trans (start net i j).symm)
      have h' := step_inj net i j' hk' (Nat.zero_le r) (eqn.symm.trans (a.trans (start net i j').symm))
      simp [h,h',loc]

theorem loc_surj (hr : 0 < r) (x : Pos r) : ∃ i j k, k ≤ r ∧ loc r i j k = x := by
  cases x with
  | point i => exact ⟨i,0,0,Nat.zero_le _,by simp [loc]⟩
  | terminal j => exact ⟨0,j,r,le_rfl,by simp [loc,hr.ne']⟩
  | inner i j k => exact ⟨i,j,k,k.2.2.le,by simp [loc,k.2.1.ne',k.2.2]⟩

theorem place_inj (hr : 0 < r) : Injective (place net) := by
  intro x y e; obtain ⟨i,j,k,hk,rfl⟩ := loc_surj hr x; obtain ⟨i',j',k',hk',rfl⟩ := loc_surj hr y
  rw [place_loc net _ _ hk, place_loc net _ _ hk'] at e
  exact loc_eq net hr hk hk' e

end
end D713.Pack.Heavy.Wire
