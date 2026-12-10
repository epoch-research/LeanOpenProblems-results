import Submission.EG184.Pure184Chunks

/-! Physical cyclic templates. Each row is a whole edge or a whole two-path.
Alternate reversal, including the wrap, is possible since the chunk has even size. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184
open CycleJobs184
variable {V C : Type*}

structure Pattern (V : Type*) where
  T : Ports V
  gaps : Finset (Fin T.k)

structure Pattern.Fits (P : Pattern V) (f : V → C) (H : Finset V) (E : Finset (Sym2 V)) (K : ℕ) : Prop where
  three : 3 ≤ P.T.k
  cap : P.T.k ≤ K
  ordinary : ∀ e, (∃ i, i ∉ P.gaps ∧ P.T.pair i = e) ↔ e ∈ E
  charge : ∀ i, ∃ e ∈ E, P.T.port i ∈ e
  gap : ∀ i ∈ P.gaps, f (P.T.port i) = f (P.T.port (i+1)) ∧ P.T.port i ∉ H ∧ P.T.port (i+1) ∉ H

private theorem val_next {n : ℕ} [NeZero n] (i : Fin n) : (i+1).val = (i.val+1)%n :=
  congrArg Fin.val (Fin.add_ofNat i 1)

private theorem within {k d : ℕ} [NeZero (k*(d+1))] (i : Fin k) (a : Fin d) :
    finProdFinEquiv (i,a.castSucc) + 1 = finProdFinEquiv (i,a.succ) := by
  apply Fin.ext; rw [val_next, Nat.mod_eq_of_lt]
  · change a.val + (d+1)*i.val + 1 = a.val+1+(d+1)*i.val; omega
  · have lt := (finProdFinEquiv (i,a.succ)).isLt
    change a.val + (d+1)*i.val + 1 < _
    change a.val+1+(d+1)*i.val < _ at lt; omega

private theorem across {k d : ℕ} [NeZero k] [NeZero (k*(d+1))] (i : Fin k) :
    finProdFinEquiv (i,Fin.last d) + 1 = finProdFinEquiv (i+1,(0 : Fin (d+1))) := by
  apply Fin.ext; rw [val_next]
  change (d + (d+1)*i.val + 1) % (k*(d+1)) = 0+(d+1)*(i+1).val
  rw [zero_add,val_next,show d+(d+1)*i.val+1 = (i.val+1)*(d+1) by ring,
    Nat.mul_mod_mul_right, Nat.mul_comm]

private theorem opposite {k : ℕ} [NeZero k] (hk : 2 ∣ k) (i : Fin k) :
    (i+1).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  rw [val_next]; rw [Nat.mod_mod_of_dvd _ hk]; omega

private theorem rectangle {k d K : ℕ} [NeZero k] (size : 3 ≤ k*(d+1)) (cap : k*(d+1) ≤ K)
    (row : Fin k → Fin (d+1) → V) (inj : Function.Injective fun p : Fin k × Fin (d+1) ↦ row p.1 p.2)
    (f : V → C) (H : Finset V) (E : Finset (Sym2 V))
    (stock : ∀ e, (∃ (i : Fin k) (a : Fin d), s(row i a.castSucc,row i a.succ) = e) ↔ e ∈ E)
    (hit : ∀ i a, ∃ e ∈ E, row i a ∈ e)
    (wrap : ∀ i, f (row i (Fin.last d)) = f (row (i+1) 0) ∧ row i (Fin.last d) ∉ H ∧ row (i+1) 0 ∉ H) :
    ∃ P : Pattern V, P.Fits f H E K := by
  classical
  let T : Ports V := ⟨k*(d+1),by omega,finProdFinEquiv.symm.toEmbedding.trans ⟨_,inj⟩⟩
  let slot : Fin k × Fin (d+1) → Fin T.k := finProdFinEquiv
  have port (i : Fin k) (a : Fin (d+1)) : T.port (slot (i,a)) = row i a := by simp [slot,T]
  let gaps : Finset (Fin T.k) := Finset.univ.image fun i : Fin k ↦ slot (i,Fin.last d)
  have hg (i : Fin k) (a : Fin (d+1)) : slot (i,a) ∈ gaps ↔ a = Fin.last d := by
    constructor
    · intro h; obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
      exact (congrArg Prod.snd (finProdFinEquiv.injective eq)).symm
    · rintro rfl; exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have internal (i : Fin k) (a : Fin d) : T.pair (slot (i,a.castSucc)) = s(row i a.castSucc,row i a.succ) := by
    unfold Ports.pair; rw [show slot (i,a.castSucc)+1 = slot (i,a.succ) from within i a,port,port]
  refine ⟨⟨T,gaps⟩,size,cap,fun e ↦ Iff.trans ?_ (stock e),?_,?_⟩
  · constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv.surjective z : ∃ p, slot p = z)
      have ne : a ≠ Fin.last d := fun h ↦ hz ((hg i a).mpr h)
      obtain ⟨b,rfl⟩ := Fin.eq_castSucc_of_ne_last ne
      exact ⟨i,b,(internal i b).symm.trans he⟩
    · rintro ⟨i,a,he⟩; exact ⟨slot (i,a.castSucc),fun h ↦ Fin.castSucc_ne_last a ((hg i _).mp h),(internal i a).trans he⟩
  · intro z; obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv.surjective z : ∃ p, slot p = z)
    exact port i a ▸ hit i a
  · intro z hz; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    change f (T.port _) = _ ∧ _; rw [show slot (i,Fin.last d)+1 = slot (i+1,0) from across i,port,port]
    exact wrap i

private def dim : (C × C) ⊕ C → ℕ | .inl _ => 1 | .inr _ => 2
private def left : (C × C) ⊕ C → C | .inl p => p.1 | .inr c => c
private def right : (C × C) ⊕ C → C | .inl p => p.2 | .inr c => c

private theorem raw (f : V → C) (H : Finset V) (t : Tile V) (good : t.Good f H)
    {key : (C × C) ⊕ C} (hk : t.key f = key) :
    ∃ v : Fin (dim key + 1) ↪ V,
      (∀ a, v a ∈ t.verts) ∧ f (v 0) = left key ∧ f (v (Fin.last _)) = right key ∧
      v 0 ∉ H ∧ v (Fin.last _) ∉ H ∧
      ∀ e, (∃ a : Fin (dim key), s(v a.castSucc,v a.succ) = e) ↔ e ∈ t.edges := by
  classical
  subst key
  cases t with
  | edge x y =>
    obtain ⟨hn,hx,hy⟩ := good
    let v : Fin 2 ↪ V := ⟨![x,y],by intro a b he; fin_cases a <;> fin_cases b <;> simp_all⟩
    refine ⟨v,?_,rfl,rfl,hx,hy,?_⟩
    · intro a; change Fin 2 at a; fin_cases a <;> simp [v,Tile.verts] <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (.inl rfl) | exact Or.inr (.inr rfl)
    · intro e; change (∃ a : Fin 1, s(v a.castSucc,v a.succ) = e) ↔ _
      simp [Fin.exists_fin_succ,v,Tile.edges,eq_comm] <;> rfl
  | fork x h y =>
    obtain ⟨hn,hx,hy,hh,hxy⟩ := good
    have xh : x ≠ h := fun e ↦ hx (e ▸ hh)
    have yh : y ≠ h := fun e ↦ hy (e ▸ hh)
    let v : Fin 3 ↪ V := ⟨![x,h,y],by intro a b he; fin_cases a <;> fin_cases b <;> simp_all⟩
    refine ⟨v,?_,rfl,hxy.symm,hx,hy,?_⟩
    · intro a; change Fin 3 at a; fin_cases a <;> simp [v,Tile.verts] <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (.inl rfl) | exact Or.inr (.inr rfl)
    · intro e; change (∃ a : Fin 2, s(v a.castSucc,v a.succ) = e) ↔ _
      simp [Fin.exists_fin_succ,v,Tile.edges,eq_comm] <;> rfl

/-- Realize one homogeneous chunk as a ring on distinct physical ports. -/
theorem pattern_of_chunk {A : Type*} (U : Finset A) (tile : A → Tile V) (f : V → C) (H : Finset V)
    (hpos : U.card ≠ 0) (even : 2 ∣ U.card) (good : ∀ a ∈ U, (tile a).Good f H)
    (hk : ∃ key, ∀ a ∈ U, (tile a).key f = key)
    (dis : (U : Set A).PairwiseDisjoint fun a ↦ (tile a).verts) :
    ∃ P : Pattern V, P.Fits f H (U.biUnion fun a ↦ (tile a).edges) (3*U.card) := by
  classical
  letI : NeZero U.card := ⟨hpos⟩
  obtain ⟨key,hkey⟩ := hk
  let obj (i : Fin U.card) := (U.equivFin.symm i).val
  have mem (i) : obj i ∈ U := (U.equivFin.symm i).prop
  choose v vin vl vr hnl hnr ve using fun i ↦ raw f H (tile (obj i)) (good _ (mem i)) (hkey _ (mem i))
  let pos (i : Fin U.card) (a : Fin (dim key+1)) := if i.val%2=0 then a else a.rev
  let row (i : Fin U.card) (a : Fin (dim key+1)) := v i (pos i a)
  have sz : 2 ≤ U.card := by omega
  have wid : dim key = 1 ∨ dim key = 2 := by cases key <;> simp [dim]
  have size : 3 ≤ U.card*(dim key+1) := by rcases wid with h|h <;> rw [h] <;> omega
  have cap : U.card*(dim key+1) ≤ 3*U.card := by rcases wid with h|h <;> rw [h] <;> omega
  have same (i : Fin U.card) (e : Sym2 V) : (∃ a : Fin (dim key), s(row i a.castSucc,row i a.succ)=e) ↔ e ∈ (tile (obj i)).edges := by
    rw [←ve i]; by_cases hi : i.val%2=0
    · simp [row,pos,hi]
    · simp only [row,pos,hi,if_false,Fin.rev_castSucc,Fin.rev_succ]
      constructor <;> rintro ⟨a,ha⟩ <;> refine ⟨a.rev,?_⟩ <;> simpa only [Fin.rev_rev,Sym2.eq_swap (a := v i _) (b := v i _)] using ha
  apply rectangle size cap row _ f H _
  · intro e; constructor
    · rintro ⟨i,a,ha⟩; exact Finset.mem_biUnion.mpr ⟨obj i,mem i,(same i e).mp ⟨a,ha⟩⟩
    · intro he; obtain ⟨a,ha,he⟩ := Finset.mem_biUnion.mp he
      let i := U.equivFin ⟨a,ha⟩
      have eq : obj i = a := by simp [obj,i]
      obtain ⟨b,hb⟩ := (same i e).mpr (eq.symm ▸ he); exact ⟨i,b,hb⟩
  · intro i a
    obtain ⟨e,he,hv⟩ := (tile (obj i)).incident (vin i (pos i a))
    exact ⟨e,Finset.mem_biUnion.mpr ⟨obj i, mem i, he⟩,hv⟩
  · intro i; by_cases hi : i.val%2=0
    · have hj : (i+1).val%2 ≠ 0 := fun h ↦ (opposite even i).mp h hi
      simp only [row,pos,hi,hj,if_true,if_false,Fin.rev_zero]; exact ⟨(vr i).trans (vr _).symm,hnr i,hnr _⟩
    · have hj := (opposite even i).mpr hi
      simp only [row,pos,hi,hj,if_true,if_false,Fin.rev_last]; exact ⟨(vl i).trans (vl _).symm,hnl i,hnl _⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change row i a = row j b at eq
    have hij : i = j := by
      by_contra hn
      have ne : obj i ≠ obj j := fun eq ↦ hn (U.equivFin.symm.injective (Subtype.ext eq))
      have h : row i a ∈ (tile (obj j)).verts := eq.symm ▸ vin j (pos j b)
      exact Finset.disjoint_left.mp (dis (mem i) (mem j) ne) (vin i (pos i a)) h
    subst j; have hab := (v i).injective eq
    by_cases hi : i.val%2=0 <;> simp [pos,hi] at hab <;> simp [hab]

end EG184Work.Pure184
