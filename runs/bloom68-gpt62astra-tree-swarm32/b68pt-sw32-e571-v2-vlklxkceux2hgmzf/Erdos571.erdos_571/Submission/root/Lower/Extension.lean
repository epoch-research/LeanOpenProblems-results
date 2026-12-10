import Submission.Lower.Reindex

namespace Erdos571.Lower

abbrev ERoot (r : ℕ) := Fin r ⊕ Bool
abbrev EFree (a b k : ℕ) := Fin a ⊕ (Fin b × Fin (k - 1))
abbrev EEdge (a b k : ℕ) := (Fin b × Fin k) ⊕ Fin a

def extOld {r a b k : ℕ} : Fin r ⊕ Fin a → ERoot r ⊕ EFree a b k
  | .inl i => .inl (.inl i)
  | .inr i => .inr (.inl i)

def extPoint {r a b : ℕ} (P : Pattern r a b) (k : ℕ) (e : Fin b) (j : Fin (k+1)) :
    ERoot r ⊕ EFree a b k :=
  if h0 : j.val = 0 then extOld (P.src e) else if h : j.val = k then extOld (P.dst e)
  else Sum.inr (Sum.inr (e, ⟨j.val - 1, by omega⟩))

def extSrc {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool) (k : ℕ) :
    EEdge a b k → ERoot r ⊕ EFree a b k
  | .inl (e,i) => extPoint P k e i.castSucc
  | .inr i => .inl (.inr (col (.inr i)))

def extDst {r a b : ℕ} (P : Pattern r a b) (_col : Fin r ⊕ Fin a → Bool) (k : ℕ) :
    EEdge a b k → ERoot r ⊕ EFree a b k
  | .inl (e,i) => extPoint P k e i.succ
  | .inr i => .inr (.inl i)

noncomputable def extRidx (r : ℕ) : ERoot r ≃ Fin (r + 2) :=
  Fintype.equivFinOfCardEq (by simp [ERoot])
noncomputable def extAidx (a b k : ℕ) : EFree a b k ≃ Fin (a + (k-1)*b) :=
  Fintype.equivFinOfCardEq (by simp [EFree, mul_comm])
noncomputable def extEidx (a b k : ℕ) : EEdge a b k ≃ Fin (k*b + a) :=
  Fintype.equivFinOfCardEq (by simp [EEdge, mul_comm])

@[simp] theorem extOld_inj {r a b k : ℕ} {v w : Fin r ⊕ Fin a} :
    extOld (b:=b) (k:=k) v = extOld w ↔ v = w := by
  rcases v with i|i <;> rcases w with j|j <;> simp [extOld]

private theorem extOld_ne_mid {r a b k : ℕ} (v : Fin r ⊕ Fin a) (e : Fin b) (i : Fin (k-1)) :
    extOld (k:=k) v ≠ .inr (.inr (e, i)) := by rcases v <;> simp [extOld]
private theorem extOld_ne_anchor {r a b k : ℕ} (v : Fin r ⊕ Fin a) (z : Bool) :
    extOld (b:=b) (k:=k) v ≠ .inl (.inr z) := by rcases v <;> simp [extOld]

theorem extPoint_injective {r a b : ℕ} (P : Pattern r a b) (k : ℕ) (e : Fin b) :
    Function.Injective (extPoint P k e) := by
  intro i j hij
  apply Fin.ext
  dsimp only [extPoint] at hij
  split_ifs at hij with hi0 hj0 hjk hik hj0 hjk hj0 hjk
  all_goals
    first | omega | exfalso; exact P.loopless e (extOld_inj.mp hij) |
      exfalso; exact P.loopless e (extOld_inj.mp hij.symm) |
      exfalso; exact extOld_ne_mid _ _ _ hij | exfalso; exact extOld_ne_mid _ _ _ hij.symm |
      (simp_all [Fin.ext_iff]; omega)

private theorem extPoint_ne_anchor {r a b : ℕ} (P : Pattern r a b) (k : ℕ) (e : Fin b)
    (i : Fin (k+1)) (z : Bool) : extPoint P k e i ≠ .inl (.inr z) := by
  dsimp only [extPoint]
  split_ifs <;> first | exact extOld_ne_anchor _ _ | simp

private theorem extPoint_mid_owner {r a b : ℕ} (P : Pattern r a b) {k : ℕ} {e f : Fin b}
    {i j : Fin (k+1)} (hi : i.val ≠ 0) (hi' : i.val ≠ k)
    (h : extPoint P k e i = extPoint P k f j) : e = f := by
  dsimp only [extPoint] at h
  split_ifs at h
  all_goals
    first | contradiction | exfalso; exact extOld_ne_mid _ _ _ h.symm |
      exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))

private theorem extSegment_inj {r a b k : ℕ} (P : Pattern r a b) (hk : 0 < k) {e f : Fin b}
    {i j : Fin k}
    (h : extPoint P k e i.castSucc = extPoint P k f j.castSucc ∧
           extPoint P k e i.succ = extPoint P k f j.succ ∨
         extPoint P k e i.castSucc = extPoint P k f j.succ ∧
           extPoint P k e i.succ = extPoint P k f j.castSucc) : e = f ∧ i = j := by
  by_cases hk1 : k = 1
  · subst k
    have hs (x : Fin b) (v : Fin 1) : extPoint P 1 x v.castSucc = extOld (P.src x) := by
      fin_cases v; rfl
    have hd (x : Fin b) (v : Fin 1) : extPoint P 1 x v.succ = extOld (P.dst x) := by
      fin_cases v; rfl
    exact ⟨P.simple e f (by simpa only [hs, hd, extOld_inj] using h), Subsingleton.elim _ _⟩
  have hef : e = f := by
    by_cases hi : i.val = 0
    · have hn : i.succ.val ≠ 0 := by exact Nat.succ_ne_zero _
      have hn' : i.succ.val ≠ k := by change i.val+1 ≠ k; omega
      rcases h with ⟨-,h'⟩|⟨-,h'⟩ <;> exact extPoint_mid_owner P hn hn' h'
    · have hn' : i.castSucc.val ≠ k := Nat.ne_of_lt i.isLt
      rcases h with ⟨h',-⟩|⟨h',-⟩ <;> exact extPoint_mid_owner P hi hn' h'
  subst f
  refine ⟨rfl, ?_⟩
  rcases h with ⟨h',-⟩|⟨h',h''⟩
  · exact Fin.ext (congrArg (fun x : Fin (k+1) => x.val) (extPoint_injective P k e h'))
  · have t1 := congrArg Fin.val (extPoint_injective P k e h')
    have t2 := congrArg Fin.val (extPoint_injective P k e h'')
    simp only [Fin.val_castSucc, Fin.val_succ] at t1 t2
    omega

theorem ext_loopless {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool) (k : ℕ)
    (f : EEdge a b k) : extSrc P col k f ≠ extDst P col k f := by
  rcases f with ⟨e,i⟩|f
  · intro h
    have hi := congrArg Fin.val (extPoint_injective P k e h)
    simp at hi
  · simp [extSrc, extDst]

theorem ext_simple {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool) (k : ℕ)
    (hk : 0 < k) (u v : EEdge a b k)
    (h : extSrc P col k u = extSrc P col k v ∧ extDst P col k u = extDst P col k v ∨
         extSrc P col k u = extDst P col k v ∧ extDst P col k u = extSrc P col k v) :
    u = v := by
  rcases u with ⟨e,i⟩|i <;> rcases v with ⟨f,j⟩|j
  · obtain ⟨rfl,rfl⟩ := extSegment_inj P hk h
    rfl
  · rcases h with ⟨h',-⟩|⟨-,h'⟩ <;> exact (extPoint_ne_anchor P k e _ _ h').elim
  · rcases h with ⟨h',-⟩|⟨h',-⟩ <;> exact (extPoint_ne_anchor P k f _ _ h'.symm).elim
  · rcases h with ⟨-,h'⟩|⟨h',-⟩
    · simp [extDst] at h'; subst j; rfl
    · simp [extSrc, extDst] at h'

theorem ext_interior {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool) (k : ℕ)
    (hk : 0 < k) (u : EEdge a b k) : ∃ v : EFree a b k,
    extSrc P col k u = .inr v ∨ extDst P col k u = .inr v := by
  rcases u with ⟨e,i⟩|i
  · by_cases hk1 : k = 1
    · subst k; fin_cases i
      obtain ⟨v,hv | hv⟩ := P.interior e
      · refine ⟨.inl v, Or.inl ?_⟩
        change extOld (P.src e) = _; simp [hv, extOld]
      · refine ⟨.inl v, Or.inr ?_⟩
        change extOld (P.dst e) = _; simp [hv, extOld]
    · by_cases h0 : i.val = 0
      · have ht : i.val+1 ≠ k := by omega
        dsimp only [extDst, extPoint, Fin.val_succ]
        simp [ht]
      · dsimp only [extSrc, extPoint, Fin.val_castSucc]
        simp [h0, Nat.ne_of_lt i.isLt]
  · exact ⟨.inl i, Or.inr rfl⟩

/-- Replace each edge by a path of length `k`, and attach each original
nonroot vertex to the new root indexed by its color. -/
noncomputable def Pattern.extension {r a b : ℕ} (P : Pattern r a b) (col : Fin r ⊕ Fin a → Bool)
    (k : ℕ) (hk : 0 < k) : Pattern (r+2) (a+(k-1)*b) (k*b+a) :=
  Pattern.reindex (extSrc P col k) (extDst P col k) (ext_loopless P col k)
    (ext_simple P col k hk) (ext_interior P col k hk) (extRidx r) (extAidx a b k) (extEidx a b k)

end Erdos571.Lower
