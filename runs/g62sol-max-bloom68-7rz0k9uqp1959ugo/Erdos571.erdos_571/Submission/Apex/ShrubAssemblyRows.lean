import Submission.Apex.ShrubAssemblyPaths
import Submission.Apex.EnlargedCopy

/-! Concatenating the remainder leg and the uniform links, then reversing the
rows to match the orientation of `BalanceOldEdge`. -/

namespace Apex.ShrubAssemblyAux

open Function SimpleGraph Erdos571Rooted
open scoped Classical

noncomputable section

set_option autoImplicit false

variable {V W : Type*} [Fintype V] {F : SimpleGraph V} {χ : ProperColoring F}
  {G : SimpleGraph W} {q r d : ℕ} {T : Frame F χ q r G}

namespace Links

variable (P : Links T d) (hd : 0 < d)

/-- Coordinate `n` is measured from B. A boundary is stored at the start of
its next segment, with the last boundary stored as the A original. -/
private def atPos (e : BalanceOldEdge F χ) (n : ℕ) : W :=
  if hn : n < r then (T.leg e).vertex ⟨n, by omega⟩
  else if hb : n < r + d*q then
    (P.path (e, ⟨(n-r)/d, (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm q d]; omega)⟩)).vertex
      ⟨(n-r)%d, (Nat.mod_lt _ hd).trans (Nat.lt_succ_self d)⟩
  else T.mark (.inl e.val.1)

private theorem at_end (e : BalanceOldEdge F χ) :
    P.atPos hd e (r+d*q) = T.mark (.inl e.val.1) := by
  simp only [atPos, dif_neg (show ¬r+d*q < r by omega), dif_neg (Nat.lt_irrefl _)]

private theorem at_link_lt (e : BalanceOldEdge F χ) (i : Fin q) (a : Fin (d+1))
    (ha : a.val < d) : P.atPos hd e (r+(a.val+d*i.val)) = (P.path (e,i)).vertex a := by
  have hmul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at hmul
  have hbound : r+(a.val+d*i.val) < r+d*q := by omega
  simp only [atPos, dif_neg (show ¬r+(a.val+d*i.val) < r by omega), dif_pos hbound]
  apply congrArg₂ (fun (j : Fin q) (b : Fin (d+1)) ↦ (P.path (e,j)).vertex b) <;> apply Fin.ext
  · simp only [Nat.add_sub_cancel_left, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt ha, Nat.zero_add]
  · simp only [Nat.add_sub_cancel_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem at_knot (e : BalanceOldEdge F χ) (i : Fin q) :
    P.atPos hd e (r+d*i.val) = T.knot e i.castSucc := by
  have he := P.at_link_lt hd e i 0 hd
  simpa only [Fin.val_zero, Nat.zero_add, P.start (e,i)] using he

private theorem at_leg (hq : 0 < q) (e : BalanceOldEdge F χ) (a : Fin (r+1)) :
    P.atPos hd e a.val = (T.leg e).vertex a := by
  by_cases ha : a.val < r
  · simp only [atPos, dif_pos ha]
  · have h : a = Fin.last r := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
    subst a
    have h₀ := P.at_knot hd e ⟨0,hq⟩
    change P.atPos hd e (r+d*0) = T.knot e 0 at h₀
    simpa only [Fin.val_last, Nat.mul_zero, Nat.add_zero, Frame.knot_zero] using h₀

private theorem at_link (e : BalanceOldEdge F χ) (i : Fin q) (a : Fin (d+1)) :
    P.atPos hd e (r+(a.val+d*i.val)) = (P.path (e,i)).vertex a := by
  by_cases ha : a.val < d
  · exact P.at_link_lt hd e i a ha
  · have h : a = Fin.last d := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
    subst a
    rw [P.finish (e,i)]
    have hs : r+((Fin.last d).val+d*i.val) = r+d*(i.val+1) := by
      simp only [Fin.val_last, Nat.mul_succ]
      omega
    rw [hs]
    by_cases hi : i.val+1 < q
    · exact P.at_knot hd e ⟨i.val+1,hi⟩
    · have hval : i.val+1 = q := by have := i.isLt; omega
      have he : i.succ = Fin.last q := Fin.ext hval
      have hq : 0 < q := i.isLt.pos
      rw [hval, he, P.at_end, Frame.knot_last _ hq]

private theorem at_zero (hq : 0 < q) (e : BalanceOldEdge F χ) :
    P.atPos hd e 0 = T.mark (.inl e.val.2) :=
  (P.at_leg hd hq e 0).trans (T.leg_start e)

/-- Euclidean division indexes the uniform blocks after the remainder leg. -/
private theorem block_lt (hd : 0 < d) {n : ℕ} (hrn : r ≤ n) (hn : n < r+d*q) :
    (n-r)/d < q :=
  (Nat.div_lt_iff_lt_mul hd).2 (by rw [Nat.mul_comm q d]; omega)

private theorem at_step (hq : 0 < q) (e : BalanceOldEdge F χ) (n : ℕ)
    (hn : n < r+d*q) : G.Adj (P.atPos hd e n) (P.atPos hd e (n+1)) := by
  by_cases hnr : n < r
  · let a : Fin r := ⟨n,hnr⟩
    have he := (T.leg e).step a
    rw [← P.at_leg hd hq e a.castSucc, ← P.at_leg hd hq e a.succ] at he
    exact he
  · let i : Fin q := ⟨(n-r)/d, block_lt hd (by omega) hn⟩
    let a : Fin d := ⟨(n-r)%d, Nat.mod_lt _ hd⟩
    have he := (P.path (e,i)).step a
    rw [← P.at_link hd e i a.castSucc, ← P.at_link hd e i a.succ] at he
    have hn' : r+(a.val+d*i.val) = n := by
      change r+((n-r)%d+d*((n-r)/d)) = n
      rw [Nat.mod_add_div]
      omega
    have hs : r+(a.succ.val+d*i.val) = n+1 := by simp only [Fin.val_succ]; omega
    rwa [show a.castSucc.val = a.val from rfl, hn', hs] at he

/-- Interior row coordinates are either fixed private marks or strict
interior positions of labelled links. Neither old endpoint is in this type. -/
private abbrev Inner (E : Type*) (q r d : ℕ) :=
  ((E × Fin r) ⊕ (E × Fin q)) ⊕ ((E × Fin q) × {i : Fin (d+1) // 0 < i.val ∧ i.val < d})

private def innerVertex : Inner (BalanceOldEdge F χ) q r d → W
  | .inl a => T.mark (.inr (.inr a))
  | .inr (a,i) => (P.path a).vertex i.val

private theorem link_ne_mark (a : BalanceOldEdge F χ × Fin q) {i : Fin (d+1)}
    (h₀ : 0 < i.val) (h₁ : i.val < d) (m : Mark V (BalanceOldEdge F χ) q r) :
    (P.path a).vertex i ≠ T.mark m := by
  intro h
  exact Finset.disjoint_left.mp (P.avoids a) ((P.path a).mem_inside h₀ h₁) (h.symm ▸ T.mark_mem m)

private theorem innerVertex_injective : Injective P.innerVertex := by
  rintro (a | ⟨a,i⟩) (b | ⟨b,j⟩) h
  · exact congrArg Sum.inl (Sum.inr.inj (Sum.inr.inj (T.mark.injective h)))
  · exact (P.link_ne_mark b j.property.1 j.property.2 _ h.symm).elim
  · exact (P.link_ne_mark a i.property.1 i.property.2 _ h).elim
  · by_cases hab : a = b
    · subst b
      have hi : i = j := Subtype.ext ((P.path a).vertex.injective h)
      subst j
      rfl
    · have hm := (P.path b).mem_inside j.property.1 j.property.2
      change (P.path a).vertex i.val = (P.path b).vertex j.val at h
      exact (Finset.disjoint_left.mp (P.disjoint hab) ((P.path a).mem_inside i.property.1 i.property.2)
        (h.symm ▸ hm)).elim

private theorem innerVertex_ne_old (a : Inner (BalanceOldEdge F χ) q r d) (v : V) :
    P.innerVertex a ≠ T.mark (.inl v) := by
  rcases a with a | ⟨a,i⟩
  · intro h
    cases T.mark.injective h
  · exact P.link_ne_mark a i.property.1 i.property.2 _

private theorem innerVertex_ne_apex (a : Inner (BalanceOldEdge F χ) q r d) (b : Bool) :
    P.innerVertex a ≠ T.mark (.inr (.inl b)) := by
  rcases a with a | ⟨a,i⟩
  · intro h
    cases Sum.inr.inj (T.mark.injective h)
  · exact P.link_ne_mark a i.property.1 i.property.2 _

/-- Each private label recovers its edge and B-coordinate. -/
private def coords {E : Type*} : Inner E q r d → E × ℕ
  | .inl (.inl (e,i)) => (e,i.val+1)
  | .inl (.inr (e,i)) => (e,r+d*i.val)
  | .inr ((e,i),a) => (e,r+(a.val.val+d*i.val))

private theorem at_inner (hq : 0 < q) (e : BalanceOldEdge F χ) (n : ℕ)
    (h₀ : 0 < n) (hn : n < r+d*q) :
    ∃ a : Inner (BalanceOldEdge F χ) q r d, coords a = (e,n) ∧ P.atPos hd e n = P.innerVertex a := by
  by_cases hnr : n ≤ r
  · let i : Fin r := ⟨n-1, by omega⟩
    have hi : i.val+1 = n := by dsimp [i]; omega
    refine ⟨.inl (.inl (e,i)), ?_, ?_⟩
    · change (e,i.val+1) = (e,n)
      rw [hi]
    · have h := P.at_leg hd hq e i.succ
      rw [show i.succ.val = n from hi, T.leg_succ] at h
      exact h
  · let i : Fin q := ⟨(n-r)/d, block_lt hd (by omega) hn⟩
    have hmod : (n-r)%d < d := Nat.mod_lt _ hd
    let a : Fin (d+1) := ⟨(n-r)%d, hmod.trans (Nat.lt_succ_self _)⟩
    have hn' : r+(a.val+d*i.val) = n := by
      change r+((n-r)%d+d*((n-r)/d)) = n
      rw [Nat.mod_add_div]
      omega
    by_cases ha : a.val = 0
    · have hi : 0 < i.val := by
        by_contra! h
        have hi : i.val = 0 := Nat.eq_zero_of_le_zero h
        rw [hi, Nat.mul_zero, ha] at hn'
        omega
      have hpos : r+d*i.val = n := by omega
      refine ⟨.inl (.inr (e,i)), ?_, ?_⟩
      · change (e,r+d*i.val) = (e,n)
        rw [hpos]
      · rw [← hpos, P.at_knot, T.knot_middle e i hi]
        rfl
    · refine ⟨.inr ((e,i),⟨a,Nat.pos_of_ne_zero ha,hmod⟩), ?_, ?_⟩
      · change (e,r+(a.val+d*i.val)) = (e,n)
        rw [hn']
      · have h := P.at_link_lt hd e i a hmod
        rwa [hn'] at h

private theorem rev_inside_bounds {k : ℕ} (i : Fin k) :
    0 < i.castSucc.succ.rev.val ∧ i.castSucc.succ.rev.val < k+1 := by
  simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  have := i.isLt
  omega

/-- Finish the model by reading each B-to-A row in reverse. -/
def model {k : ℕ} (hq : 0 < q) (hlen : r + d*q = k+1) : EnlargedModel F χ k G where
  old := ⟨fun v ↦ T.mark (.inl v), fun _ _ h ↦ Sum.inl.inj (T.mark.injective h)⟩
  apex := ⟨fun c ↦ T.mark (.inr (.inl c)), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (T.mark.injective h))⟩
  apex_ne_old := by
    intro b v h
    cases T.mark.injective h
  short := T.short
  row e i := P.atPos hd e i.rev.val
  row_first e := by
    rw [Fin.rev_zero, Fin.val_last, ← hlen, P.at_end]
    rfl
  row_last e := by
    change P.atPos hd e (Fin.last (k+1)).rev.val = _
    rw [Fin.rev_last]
    exact P.at_zero hd hq e
  row_adj e i := by
    change G.Adj (P.atPos hd e i.castSucc.rev.val) (P.atPos hd e i.succ.rev.val)
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (P.at_step hd hq e i.rev.val (by rw [hlen]; exact i.rev.isLt)).symm
  inside_injective := by
    rintro ⟨e,i⟩ ⟨f,j⟩ h
    have hi := rev_inside_bounds i
    have hj := rev_inside_bounds j
    obtain ⟨a,ha,hav⟩ := P.at_inner hd hq e _ hi.1 (by rw [hlen]; exact hi.2)
    obtain ⟨b,hb,hbv⟩ := P.at_inner hd hq f _ hj.1 (by rw [hlen]; exact hj.2)
    have hab := P.innerVertex_injective (hav.symm.trans (h.trans hbv))
    subst b
    have hpos := ha.symm.trans hb
    have hij := Fin.rev_injective (Fin.ext (congrArg Prod.snd hpos))
    have hef : e = f := congrArg (fun x : BalanceOldEdge F χ × ℕ ↦ x.1) hpos
    exact Prod.ext hef (Fin.castSucc_inj.mp (Fin.succ_inj.mp hij))
  inside_ne_old := by
    intro e i v h
    have hi := rev_inside_bounds i
    obtain ⟨a,_,ha⟩ := P.at_inner hd hq e _ hi.1 (by rw [hlen]; exact hi.2)
    exact P.innerVertex_ne_old a v (ha.symm.trans h)
  inside_ne_apex := by
    intro e i c h
    have hi := rev_inside_bounds i
    obtain ⟨a,_,ha⟩ := P.at_inner hd hq e _ hi.1 (by rw [hlen]; exact hi.2)
    exact P.innerVertex_ne_apex a c (ha.symm.trans h)

end Links

end

end Apex.ShrubAssemblyAux
