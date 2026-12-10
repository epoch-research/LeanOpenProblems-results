import Submission.SeedAPI

/-! Subdivide every edge by `h` private vertices and add one rooted pin for
    each original side, with spokes to the original nonroots on that side. -/

namespace TurEx.Seed
open SimpleGraph

namespace Transform

private abbrev Inner (T : Seed) (h : ℕ) := T.V ⊕ (T.E × Fin h)
private abbrev Vert (T : Seed) (h : ℕ) := Bool ⊕ Inner T h
private abbrev Edge (T : Seed) (h : ℕ) := T.U ⊕ (T.E × Fin (h+1))

private def path (T : Seed) (h : ℕ) (e : T.E) : Fin (h+2) → Inner T h :=
  stretch (.inl (T.left e)) (.inl (T.right e)) (fun i ↦ .inr (e,i))

@[simp] private lemma path_zero (T : Seed) (h : ℕ) (e : T.E) :
    path T h e 0 = .inl (T.left e) := by simp [path, stretch]

@[simp] private lemma path_last (T : Seed) (h : ℕ) (e : T.E) :
    path T h e (Fin.last (h+1)) = .inl (T.right e) := by
  change path T h e (Fin.last h).succ = _
  simp [path, stretch]

@[simp] private lemma path_mid (T : Seed) (h : ℕ) (e : T.E) (i : Fin h) :
    path T h e i.castSucc.succ = .inr (e,i) := by simp [path, stretch]

/-- Either the segment is the entire edge, or one of its ends is private. -/
private lemma segment_cases {h : ℕ} (j : Fin (h+1)) :
    (j.castSucc = 0 ∧ j.succ = Fin.last (h+1)) ∨
    (∃ i : Fin h, j.castSucc = i.castSucc.succ) ∨
    (∃ i : Fin h, j.succ = i.castSucc.succ) := by
  cases h with
  | zero =>
    have hj : j = 0 := Fin.ext (by simp)
    subst j; exact Or.inl ⟨rfl, rfl⟩
  | succ h =>
    exact Fin.cases (Or.inr (Or.inr ⟨0, rfl⟩)) (fun i ↦ Or.inr (Or.inl ⟨i, rfl⟩)) j

/-- The old lefts occur at level zero, the old rights at level `h+1`. -/
private def level (T : Seed) (h : ℕ) : Inner T h → ℕ
  | .inl v => if T.side v then h+1 else 0
  | .inr (_,i) => i.val+1

@[simp] private lemma level_path (T : Seed) (h : ℕ) (e : T.E) (j : Fin (h+2)) :
    level T h (path T h e j) = j.val := by
  refine Fin.cases (by simp [level,T.sl]) (fun k ↦ ?_) j
  refine Fin.lastCases ?_ (fun i ↦ by simp [level]) k
  change level T h (path T h e (Fin.last (h+1))) = h+1
  simp [level,T.sr]

private def parity : ℕ → Bool
  | 0 => false
  | n+1 => !(parity n)

private def side (T : Seed) (h : ℕ) : Vert T h → Bool
  | .inl b => !(parity (if b then h+1 else 0))
  | .inr x => parity (level T h x)

private def root (T : Seed) (h : ℕ) : Vert T h → Bool
  | .inl _ => true
  | .inr (.inl v) => T.root v
  | .inr (.inr _) => false

/-- Endpoints before orienting by the new colors. -/
private def src (T : Seed) (h : ℕ) : Edge T h → Vert T h
  | .inl u => .inl (T.side u)
  | .inr (e,j) => .inr (path T h e j.castSucc)

private def dst (T : Seed) (h : ℕ) : Edge T h → Vert T h
  | .inl u => .inr (.inl u.val)
  | .inr (e,j) => .inr (path T h e j.succ)

private lemma flip (T : Seed) (h : ℕ) (e : Edge T h) :
    side T h (dst T h e) = !(side T h (src T h e)) := by
  rcases e with u | ⟨e,j⟩
  · simp [src,dst,side,level]
  · simp [src,dst,side,parity]

private lemma raw_noRR (T : Seed) (h : ℕ) (e : Edge T h) :
    root T h (src T h e) = false ∨ root T h (dst T h e) = false := by
  rcases e with u | ⟨e,j⟩
  · exact Or.inr u.property
  · rcases segment_cases j with ⟨hs,hd⟩ | ⟨i,hs⟩ | ⟨i,hd⟩
    · simpa [src,dst,hs,hd,root] using T.noRR e
    · left; simp [src,hs,root]
    · right; simp [dst,hd,root]

private lemma segment_inj (T : Seed) (h : ℕ) {e f : T.E} {i j : Fin (h+1)}
    (hs : path T h e i.castSucc = path T h f j.castSucc)
    (hd : path T h e i.succ = path T h f j.succ) : (e,i) = (f,j) := by
  have hij : i = j := Fin.ext (by simpa using congrArg (level T h) hs)
  subst j
  refine Prod.ext ?_ rfl
  change e = f
  rcases segment_cases i with ⟨hs',hd'⟩ | ⟨k,hs'⟩ | ⟨k,hd'⟩
  · apply T.uniqueEdge
    exact Prod.ext (by simpa [hs'] using hs) (by simpa [hd'] using hd)
  · simpa [hs'] using hs
  · simpa [hd'] using hd

private lemma raw_unique (T : Seed) (h : ℕ) (a b : Edge T h) :
    ((src T h a = src T h b ∧ dst T h a = dst T h b) ∨
     (src T h a = dst T h b ∧ dst T h a = src T h b)) → a = b := by
  rcases a with u | ⟨e,i⟩ <;> rcases b with v | ⟨f,j⟩
  · rintro (⟨_,hd⟩ | ⟨hs,_⟩)
    · exact congrArg Sum.inl (Subtype.ext (by simpa [dst] using hd))
    · cases hs
  · rintro (⟨hs,_⟩ | ⟨hs,_⟩) <;> cases hs
  · rintro (⟨hs,_⟩ | ⟨_,hd⟩)
    · cases hs
    · cases hd
  · rintro (⟨hs,hd⟩ | ⟨hs,hd⟩)
    · exact congrArg Sum.inr (segment_inj T h (Sum.inr.inj hs) (Sum.inr.inj hd))
    · have h₁ := congrArg (level T h) (Sum.inr.inj hs)
      have h₂ := congrArg (level T h) (Sum.inr.inj hd)
      simp [Fin.val_succ] at h₁ h₂
      omega

private def lhs (T : Seed) (h : ℕ) (e : Edge T h) : Vert T h :=
  if side T h (src T h e) then dst T h e else src T h e

private def rhs (T : Seed) (h : ℕ) (e : Edge T h) : Vert T h :=
  if side T h (src T h e) then src T h e else dst T h e

end Transform

open Transform

/-- Stretch the old edges, retain the old roots, and attach the two new rooted pins. -/
def transf (T : Seed) (h : ℕ) : Seed where
  V := Vert T h
  E := Edge T h
  side := side T h
  root := Transform.root T h
  left := lhs T h
  right := rhs T h
  sl e := by cases he : side T h (src T h e) <;> simp [lhs,Transform.flip,he]
  sr e := by cases he : side T h (src T h e) <;> simp [rhs,Transform.flip,he]
  uniqueEdge := by
    intro e f heq
    have he := Prod.mk.inj heq
    apply raw_unique T h
    cases hi : side T h (src T h e) <;> cases hj : side T h (src T h f) <;>
      simp only [lhs,rhs,hi,hj,ite_true,ite_false,Bool.false_eq_true] at he
    · exact Or.inl he
    · exact Or.inr he
    · exact Or.inr he.symm
    · exact Or.inl he.symm
  noRR e := by
    cases he : side T h (src T h e) <;> simp only [lhs,rhs,he,Bool.false_eq_true,ite_false,ite_true]
    · exact raw_noRR T h e
    · exact (raw_noRR T h e).symm

namespace Transform

private def nonroots (T : Seed) (h : ℕ) : (T.transf h).U ≃ T.U ⊕ (T.E × Fin h) where
  toFun
    | ⟨.inl _, hf⟩ => nomatch hf
    | ⟨.inr (.inl v), hv⟩ => .inl ⟨v,hv⟩
    | ⟨.inr (.inr p), _⟩ => .inr p
  invFun
    | .inl u => ⟨.inr (.inl u.val),u.property⟩
    | .inr p => ⟨.inr (.inr p),rfl⟩
  left_inv := by rintro ⟨b | (v | p),hv⟩ <;> first | rfl | cases hv
  right_inv := by rintro (u | p) <;> rfl

end Transform

lemma transf_a (T : Seed) (h : ℕ) : (T.transf h).a = T.a+h*T.b := by
  simpa [Nat.mul_comm] using Fintype.card_congr (nonroots T h)

lemma transf_b (T : Seed) (h : ℕ) : (T.transf h).b = (h+1)*T.b+T.a := by
  change Fintype.card (T.U ⊕ (T.E × Fin (h+1))) = _
  simp [Nat.mul_comm, Nat.add_comm]

namespace Transform

private abbrev Reach (P : Pat) : P.V → P.V → Prop :=
  Relation.EqvGen (fun x y ↦ ∃ e, x = P.left e ∧ y = P.right e)

private lemma reach_raw (T : Seed) (h : ℕ) (e : Edge T h) :
    Reach (T.transf h).toPat (src T h e) (dst T h e) := by
  have he : Reach (T.transf h).toPat (lhs T h e) (rhs T h e) := .rel _ _ ⟨e,rfl,rfl⟩
  cases hc : side T h (src T h e) <;>
    simp only [lhs,rhs,hc,Bool.false_eq_true,ite_false,ite_true] at he
  · exact he
  · exact .symm _ _ he

private lemma reach_prefix (T : Seed) (h : ℕ) (e : T.E) (j : Fin (h+2)) :
    Reach (T.transf h).toPat (.inr (.inl (T.left e))) (.inr (path T h e j)) := by
  refine Fin.induction ?_ (fun k ih ↦ ?_) j
  · rw [path_zero]; exact .refl _
  · exact .trans _ _ _ ih (reach_raw T h (.inr (e,k)))

private lemma lift_reach (T : Seed) (h : ℕ) {x y : T.V} (p : Reach T.toPat x y) :
    Reach (T.transf h).toPat (.inr (.inl x)) (.inr (.inl y)) := by
  induction p with
  | rel x y he =>
    obtain ⟨e,rfl,rfl⟩ := he
    simpa using reach_prefix T h e (Fin.last (h+1))
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ p q => exact .trans _ _ _ p q

private lemma has_edge {T : Seed} (hT : T.Nice) : Nonempty T.E := by
  by_contra hempty
  have heq : ∀ x y, Reach T.toPat x y → x = y :=
    Relation.EqvGen.eqvGen_le (r' := Eq) (fun _ _ ⟨e,_,_⟩ ↦ (hempty ⟨e⟩).elim)
  obtain ⟨u,hu⟩ := hT.2.2 false
  obtain ⟨v,hv⟩ := hT.2.2 true
  have hh := congrArg T.side (heq u v (hT.1 u v))
  simp [hu,hv] at hh

end Transform

lemma transf_nice {T : Seed} (hT : T.Nice) (h : ℕ) : (T.transf h).Nice := by
  refine ⟨?_,hT.2.1.map (fun r ↦ ⟨.inr (.inl r.val),r.property⟩),?_⟩
  · have near (x : Vert T h) : ∃ v : T.V, Reach (T.transf h).toPat x (.inr (.inl v)) := by
      rcases x with b | (v | ⟨e,i⟩)
      · obtain ⟨u,hu⟩ := hT.2.2 b
        exact ⟨u, by simpa [src,dst,hu] using reach_raw T h (.inl u)⟩
      · exact ⟨v,.refl _⟩
      · refine ⟨T.left e, .symm _ _ ?_⟩
        simpa using reach_prefix T h e i.castSucc.succ
    intro x y
    obtain ⟨u,hu⟩ := near x
    obtain ⟨v,hv⟩ := near y
    exact .trans _ _ _ hu (.trans _ _ _ (lift_reach T h (hT.1 u v)) (.symm _ _ hv))
  · intro b
    cases b with
    | false =>
      obtain ⟨u,hu⟩ := hT.2.2 false
      refine ⟨⟨.inr (.inl u.val),u.property⟩,?_⟩
      change parity (if T.side u then h+1 else 0) = false
      simp [hu,parity]
    | true =>
      cases h with
      | zero =>
        obtain ⟨u,hu⟩ := hT.2.2 true
        refine ⟨⟨.inr (.inl u.val),u.property⟩,?_⟩
        change parity (if T.side u then 1 else 0) = true
        simp [hu,parity]
      | succ n =>
        obtain ⟨e⟩ := has_edge hT
        exact ⟨⟨.inr (.inr (e,(0 : Fin (n+1)))),rfl⟩,rfl⟩

namespace Transform

private def roots (T : Seed) (h : ℕ) : (T.transf h).R ≃ Bool ⊕ T.R where
  toFun
    | ⟨.inl b, _⟩ => .inl b
    | ⟨.inr (.inl v), hv⟩ => .inr ⟨v,hv⟩
    | ⟨.inr (.inr _), hf⟩ => nomatch hf
  invFun
    | .inl b => ⟨.inl b,rfl⟩
    | .inr v => ⟨.inr (.inl v.val),v.property⟩
  left_inv := by rintro ⟨b | (v | p),hv⟩ <;> first | rfl | cases hv
  right_inv := by rintro (b | v) <;> rfl

/-- Distribute the copy index over nonroots and group the positions by their
    roles in the routing: pins, old power vertices, and edge-copy interiors. -/
private def regroup {A B C D I J : Type} :
    ((A ⊕ B) ⊕ (I × (C ⊕ (D × J)))) ≃ A ⊕ ((B ⊕ (I × C)) ⊕ ((I × D) × J)) where
  toFun
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl (.inl b))
    | .inr (i,.inl c) => .inr (.inl (.inr (i,c)))
    | .inr (i,.inr (d,j)) => .inr (.inr ((i,d),j))
  invFun
    | .inl a => .inl (.inl a)
    | .inr (.inl (.inl b)) => .inl (.inr b)
    | .inr (.inl (.inr (i,c))) => .inr (i,.inl c)
    | .inr (.inr ((i,d),j)) => .inr (i,.inr (d,j))
  left_inv := by rintro ((a | b) | ⟨i, c | ⟨d,j⟩⟩) <;> rfl
  right_inv := by rintro (a | ((b | ⟨i,c⟩) | ⟨⟨i,d⟩,j⟩)) <;> rfl

private def slots (T : Seed) (t h : ℕ) :
    PV (T.transf h) t ≃ Bool ⊕ (PV T t ⊕ ((Fin t × T.E) × Fin h)) :=
  (Equiv.sumCongr (roots T h) (Equiv.prodCongr (Equiv.refl (Fin t)) (nonroots T h))).trans regroup

@[simp] private lemma slots_hub (T : Seed) (h : ℕ) {t : ℕ} (i : Fin t) (b : Bool) :
    slots T t h (pin i (.inl b)) = .inl b := rfl

@[simp] private lemma slots_old (T : Seed) (h : ℕ) {t : ℕ} (i : Fin t) (v : T.V) :
    slots T t h (pin i (.inr (.inl v))) = .inr (.inl (pin (T := T) i v)) := by
  by_cases hv : T.root v = true
  · have hv' : (T.transf h).root (.inr (.inl v)) = true := hv
    simp only [pin,dif_pos hv,dif_pos hv']; rfl
  · have hv' : ¬ (T.transf h).root (.inr (.inl v)) = true := hv
    simp only [pin,dif_neg hv,dif_neg hv']; rfl

@[simp] private lemma slots_mid (T : Seed) (h : ℕ) {t : ℕ} (i : Fin t) (e : T.E) (j : Fin h) :
    slots T t h (pin i (.inr (.inr (e,j)))) = .inr (.inr ((i,e),j)) := rfl

private lemma routed_path {T : Seed} {t h : ℕ} {W : Type} {G : SimpleGraph W}
    (r : Routing (T.power t) h G) (i : Fin t) (e : T.E) (j : Fin (h+2)) :
    r.pos (slots T t h (pin i (.inr (path T h e j)))) =
      stretch (r.pos (.inr (.inl (pin (T := T) i (T.left e)))))
        (r.pos (.inr (.inl (pin (T := T) i (T.right e)))))
        (fun k : Fin h ↦ r.pos (.inr (.inr ((i,e),k)))) j := by
  refine Fin.cases (by simp [stretch]; rfl) (fun k ↦ ?_) j
  refine Fin.lastCases ?_ (fun a ↦ by simp [stretch]; rfl) k
  rw [show (Fin.last h).succ = Fin.last (h+1) from rfl, path_last, slots_old]
  change _ = stretch _ _ _ (Fin.last h).succ
  simp [stretch]; rfl

end Transform

/-- A routing already provides distinct positions for all vertices of the new
    power; in particular old roots are shared, with no choice of a copy index. -/
lemma transf_occ {T : Seed} (t h : ℕ) {W : Type} {G : SimpleGraph W}
    (r : Routing (T.power t) h G) : ((T.transf h).power t).Occ G := by
  let f := (slots T t h).toEmbedding.trans r.pos
  refine ⟨f,?_⟩
  rintro ⟨i,e⟩
  change G.Adj (f (pin i (lhs T h e))) (f (pin i (rhs T h e)))
  suffices ha : G.Adj (f (pin i (src T h e))) (f (pin i (dst T h e))) by
    cases hc : side T h (src T h e) <;> simp only [lhs,rhs,hc,Bool.false_eq_true,ite_true,ite_false]
    · exact ha
    · exact ha.symm
  rcases e with u | ⟨e,j⟩
  · change G.Adj (r.pos (slots T t h (pin i (.inl (T.side u)))))
        (r.pos (slots T t h (pin i (.inr (.inl u.val)))))
    rw [slots_hub,slots_old]
    simpa [power] using r.spoke (pin (T := T) i u.val)
  · change G.Adj (r.pos (slots T t h (pin i (.inr (path T h e j.castSucc)))))
        (r.pos (slots T t h (pin i (.inr (path T h e j.succ)))))
    rw [routed_path r,routed_path r]
    exact r.body (i,e) j

end TurEx.Seed
