import Submission.Upper.IntervalCaps

/-! # Geometry interface for joins

The only possible cap/batch overlaps are the credited labels
(`left_overlap`, `right_overlap`). `borrowed_from_left` records the unique
possible borrower of a hub label, independent of previous cuts. `next_iff`
and `private_iff` describe the classified component using just nominal slots
and physical coordinates; no host typing or packing witness occurs here. -/

namespace Erdos571.Hub.Interval
open Finset SimpleGraph Batch
variable {h k : ℕ} (B : Interval h) {a : Hubs h → ℕ} (hk : 2 ≤ k)

@[simp] theorem shortName_left (p : B.left) : B.shortName (a:=a) hk B.l = B.leftNear p hk := dif_pos ⟨rfl,p⟩
@[simp] theorem shortName_right (p : B.right) (ns : ¬B.both) : B.shortName (a:=a) hk B.r = B.rightNear p hk := by
  rw [shortName,dif_neg (fun q ↦ ns ⟨q.2,p,q.1.symm⟩),dif_pos ⟨rfl,p⟩]
theorem shortName_original {i : Hubs h} (pl : ¬(i = B.l ∧ B.left)) (pr : ¬(i = B.r ∧ B.right)) :
    B.shortName (a:=a) hk i = Hub.short i := by rw [shortName,dif_neg pl,dif_neg pr]

@[simp] theorem termWire_true {t : Term a} (p : ¬B.switched t) : B.termWire t = .inr t := dif_neg p
@[simp] theorem termWire_borrowed {t : Term a} (p : B.switched t) : B.termWire t = .inl (B.rightEdge p.1.2.1) := dif_pos p
@[simp] theorem termName_true {t : Term a} (p : ¬B.switched t) : B.termName (k:=k) t = terminal t := by simp [termName,p,dst]
@[simp] theorem termName_borrowed {t : Term a} (p : B.switched t) :
    B.termName (k:=k) t = hub (B.rightEdge p.1.2.1).succ := by simp [termName,p,dst]

theorem borrowed_from_left {t : Term a} {i : Hubs h} (eq : B.termName (k:=k) t = hub i) :
    B.switched t ∧ ∃ e : Fin h, t.1 = e.castSucc ∧ i = e.succ := by
  by_cases p : B.switched t
  · rw [B.termName_borrowed p] at eq; exact ⟨p,B.rightEdge p.1.2.1,p.2.1,(Sum.inl.inj (Sum.inr.inj eq)).symm⟩
  · rw [B.termName_true p] at eq; contradiction

/-- Even in different cuts, borrowing the same far hub means using the very
same original zero-index terminal at the hub immediately to its left. -/
theorem same_borrower {A : Interval h} {t u : Term a} {y : Hubs h}
    (ht : B.termName (k:=k) t = hub y) (hu : A.termName (k:=k) u = hub y) : t = u := by
  obtain ⟨st,e,se,ye⟩ := B.borrowed_from_left ht
  obtain ⟨su,f,sf,yf⟩ := A.borrowed_from_left hu
  obtain rfl : e = f := Fin.succ_injective _ (ye.symm.trans yf)
  rcases t with ⟨i,t⟩; rcases u with ⟨j,u⟩
  obtain rfl : i = j := se.trans sf.symm
  exact congrArg (Sigma.mk i) (Fin.ext (st.2.2.trans su.2.2.symm))

/-- A switched short is internal to precisely the cut wire used for its
credit. The position is measured in the original backbone orientation. -/
theorem short_mid_origin {i : Hubs h} {l : Link a} {j : Fin (k-1)} (he : B.shortName hk i = mid l j) :
    (∃ p : B.left, i = B.l ∧ l = .inl (B.leftEdge p) ∧ j = lastMid hk) ∨
    (∃ p : B.right, ¬B.both ∧ i = B.r ∧ l = .inl (B.rightEdge p) ∧ j = firstMid hk) := by
  unfold shortName at he; split at he <;> rename_i pl
  · have eq := Sum.inr.inj (Sum.inr.inj he.symm)
    exact Or.inl ⟨pl.2,pl.1,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · split at he <;> rename_i pr
    · have eq := Sum.inr.inj (Sum.inr.inj he.symm)
      exact Or.inr ⟨pr.2,fun hd ↦ pl ⟨pr.1.trans hd.2.2.symm,hd.1⟩,pr.1,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · contradiction

@[simp] theorem place_label (r : B.Label a) : B.place hk (.inl r) = B.labelName hk r := rfl
@[simp] theorem place_hub (i : B.BH) : B.place (a:=a) hk (.inr (.inl i)) = hub i.val := rfl
@[simp] theorem place_mid (w : B.Long a) (j : Fin (k-1)) : B.place hk (.inr (.inr (w,j))) = mid (B.wire w) j := rfl
@[simp] theorem label_short (i : B.BH) : B.labelName (a:=a) hk (.inl i) = B.shortName hk i.val := rfl
@[simp] theorem label_terminal (t : B.TT a) : B.labelName hk (.inr t) = B.termName t.val := rfl

private theorem cap_label {v : Role a k} (hc : v ∈ B.leftCap ∨ v ∈ B.rightCap) (hr : v ∈ B.roles hk) :
    ∃ u, B.labelName hk u = v := by
  apply (B.mem_roots hk).mp; rw [← B.frozen_inter_roles hk]
  exact mem_inter.mpr ⟨(B.mem_frozen hk).mpr (Or.inr hc),hr⟩

theorem left_overlap {v : Role a k} : v ∈ B.leftCap ∧ v ∈ B.roles hk ↔ ∃ p : B.left, v = B.leftNear p hk := by
  constructor
  · rintro ⟨hc,hr⟩; obtain ⟨u,rfl⟩ := B.cap_label hk (Or.inl hc) hr
    rcases u with i|t
    · change B.shortName hk i.val ∈ B.leftCap at hc; change ∃ p, B.shortName hk i.val = _
      unfold shortName at *; split at hc <;> rename_i q
      · exact ⟨q.2,dif_pos q⟩
      · split at hc
        · exact False.elim ((not_lt_of_ge B.le) hc)
        · exact False.elim ((not_lt_of_ge (B.mem_inside.mp i.property).1) hc)
    · change B.termName t.val ∈ B.leftCap at hc
      by_cases p : B.switched t.val
      · rw [B.termName_borrowed p] at hc; exact False.elim ((not_lt_of_ge (B.le.trans (B.rightEdge_lt _).le)) hc)
      · rw [B.termName_true p] at hc; exact False.elim ((not_lt_of_ge (B.mem_inside.mp (B.mem_terms.mp t.property)).1) hc)
  · rintro ⟨p,rfl⟩; exact ⟨B.leftEdge_lt p,B.roots_subset_roles hk (B.leftNear_root hk p)⟩

theorem right_overlap {v : Role a k} : v ∈ B.rightCap ∧ v ∈ B.roles hk ↔
    (∃ p : B.right, ¬B.both ∧ v = B.rightNear p hk) ∨
    (∃ p : B.borrow a, v = hub (B.rightEdge p.1.2.1).succ) := by
  constructor
  · rintro ⟨hc,hr⟩; obtain ⟨u,rfl⟩ := B.cap_label hk (Or.inr hc) hr
    rcases u with i|t
    · change B.shortName hk i.val ∈ B.rightCap at hc; simp only [label_short]
      unfold shortName at hc; split at hc <;> rename_i q
      · exact False.elim (Set.disjoint_left.mp B.caps_disjoint (show B.leftNear (a:=a) q.2 hk ∈ B.leftCap from B.leftEdge_lt _) hc)
      · split at hc <;> rename_i p
        · have ns : ¬B.both := fun hd ↦ q ⟨p.1.trans hd.2.2.symm,hd.1⟩
          exact Or.inl ⟨p.2,ns,(congrArg (B.shortName hk) p.1).trans (B.shortName_right hk p.2 ns)⟩
        · exact False.elim ((not_lt_of_ge (B.mem_inside.mp i.property).2) hc)
    · change B.termName t.val ∈ B.rightCap at hc; simp only [label_terminal]
      by_cases p : B.switched t.val
      · have hb : B.borrow a := ⟨p.1,(congrArg a p.2.1) ▸ t.val.2.pos⟩
        exact Or.inr ⟨hb,B.termName_borrowed p⟩
      · rw [B.termName_true p] at hc; exact False.elim ((not_lt_of_ge (B.mem_inside.mp (B.mem_terms.mp t.property)).2) hc)
  · rintro (⟨p,ns,rfl⟩|⟨p,rfl⟩)
    · exact ⟨Or.inr ⟨rfl,ns⟩,B.roots_subset_roles hk (B.rightNear_root hk p ns)⟩
    · exact ⟨B.rightEdge_lt _,B.roots_subset_roles hk (B.borrowed_root hk p)⟩

theorem miss_right_disjoint (p : B.miss a) : Disjoint (B.rightCap (a:=a) (k:=k)) ↑(B.roles (a:=a) hk) := by
  apply Set.disjoint_left.mpr; intro v hv hr
  rcases (B.right_overlap hk).mp ⟨hv,hr⟩ with ⟨_,ns,_⟩|⟨hb,_⟩
  · exact ns p.1
  · exact (Nat.ne_of_gt hb.2) p.2

/-- Whether the nominal (unoriented) link has a batch hub in `C`. In
particular the outside stop of a borrowed arm is NOT a second batch hub. -/
def incident (C : Finset (Role a k)) : B.Long a → Prop
  | .inl i => hub (B.coreEdge i).castSucc ∈ C ∨ hub (B.coreEdge i).succ ∈ C
  | .inr t => hub t.val.1 ∈ C

theorem private_iff (C : Finset (Role a k)) (v : Role a k) : (B.shape hk).Private C v ↔
    v ∈ C ∨ ∃ w : B.Long a, B.incident C w ∧ ∃ j : Fin (k-1), mid (B.wire w) j = v := by
  constructor
  · rintro (hv|⟨c,hs,n,hn,hnk,rfl⟩); exact Or.inl hv
    rw [B.shape_arm,B.out_zero] at hs
    rcases c with ⟨i,_|_⟩|t
    · refine Or.inr ⟨.inl i,Or.inl hs,⟨n-1,by omega⟩,?_⟩
      simp [outArm,hnk.le,atPos,hn.ne',hnk]
    · refine Or.inr ⟨.inl i,Or.inr hs,⟨k-n-1,by omega⟩,?_⟩
      simp [outArm,hnk.le,atPos,show k-n ≠ 0 by omega,show k-n < k by omega]
    · refine Or.inr ⟨.inr t,hs,⟨n-1,by omega⟩,?_⟩
      simp [outArm,hnk.le,atPos,hn.ne',hnk]
  · rintro (hv|⟨w,hi,j,rfl⟩); exact Or.inl hv
    have hj : j.val+1 < k := by omega
    rcases w with i|t
    · rcases hi with hi|hi
      · refine Or.inr ⟨.inl (i,false),?_,j.val+1,by omega,hj,?_⟩
        · simpa only [shape_arm,out_zero,origin,incident] using hi
        · simp [outArm,hj.le]
      · refine Or.inr ⟨.inl (i,true),?_,k-(j.val+1),by omega,by omega,?_⟩
        · simpa only [shape_arm,out_zero,origin,incident] using hi
        · simp [outArm,Nat.sub_sub_self hj.le]
    · refine Or.inr ⟨.inr t,?_,j.val+1,by omega,hj,?_⟩
      · simpa only [shape_arm,out_zero,origin,incident] using hi
      · simp [outArm,hj.le]

/-- Arithmetic forms for a downstream interval-growth test. -/
theorem u_eq : B.u = B.r.val - B.l.val + 1 := by
  rw [u,inside,Fin.card_Icc]; have hle : B.l.val ≤ B.r.val := B.le; omega

theorem card_terms (a : Hubs h → ℕ) : (B.terms a).card = ∑ i ∈ B.inside, a i := by
  have eq : B.terms a = B.inside.sigma (fun i ↦ (univ : Finset (Fin (a i)))) := by
    ext t; simp only [mem_terms,mem_sigma,mem_univ,and_true]
  simp [eq,card_sigma]

theorem z_eq (a : Hubs h → ℕ) : B.z a = B.r.val - B.l.val + ∑ i ∈ B.inside, a i := by
  rw [z,internal,Fin.card_Ico,B.card_terms]

theorem miss_parameters (p : B.miss a) : B.u = 1 ∧ B.z a = 0 ∧ B.Y a = 1 := by
  have hr := p.1.2.2
  have hz : B.z a = 0 := by simp [B.z_eq,inside,hr,p.2]
  exact ⟨by simp [B.u_eq,hr],hz,by simp [Y,hz,U₀,p]⟩

end Erdos571.Hub.Interval
