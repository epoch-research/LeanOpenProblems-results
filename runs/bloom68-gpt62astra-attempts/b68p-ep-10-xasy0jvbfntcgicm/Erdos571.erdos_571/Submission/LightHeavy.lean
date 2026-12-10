import Submission.LightGreedy

/-! The moment bounds pay for heavy subsegments. We label choices out of each vertex
by distinct elements of `Fin D`, so a subwalk, its backward prefix code and its
forward suffix code specify the full walk. -/

namespace Erdos571.LightPathCount

open scoped Classical

variable {X : Type} {G : SimpleGraph X}

private abbrev HeavySeq [Fintype X] (G : SimpleGraph X) (r M : ℕ) :=
  {w : WalkSeq G r // M < numWalk G r (w.val 0) (w.val (Fin.last r))}

/-- On heavy endpoint fibers the second moment pays `M` for each walk. -/
private theorem heavy_moment [Fintype X] (G : SimpleGraph X) (r M : ℕ) :
    M * Fintype.card (HeavySeq G r M) ≤ moment G r := by
  let ends (z : HeavySeq G r M) : X × X := (z.val.val 0, z.val.val (Fin.last r))
  have fiber (ab : X × X) : M * Fintype.card {z // ends z = ab} ≤ numWalk G r ab.1 ab.2 ^ 2 := by
    by_cases hab : M < numWalk G r ab.1 ab.2
    · let f (z : {z // ends z = ab}) : {w : WalkSeq G r // w.val 0 = ab.1 ∧ w.val (Fin.last r) = ab.2} :=
        ⟨z.val.val, congrArg Prod.fst z.property, congrArg Prod.snd z.property⟩
      have hf : Function.Injective f := by
        intro a b h
        apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z : {w : WalkSeq G r // w.val 0 = ab.1 ∧ w.val (Fin.last r) = ab.2} => z.val) h
      have hc : Fintype.card {z // ends z = ab} ≤ numWalk G r ab.1 ab.2 :=
        Fintype.card_le_of_injective f hf
      rw [pow_two]; exact Nat.mul_le_mul hab.le hc
    · have : IsEmpty {z // ends z = ab} := ⟨fun z => hab (by
        have h := z.val.property
        change M < numWalk G r (ends z.val).1 (ends z.val).2 at h
        rwa [z.property] at h)⟩
      simp
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv ends), Fintype.card_sigma, Finset.mul_sum]
  calc
    _ ≤ ∑ ab : X × X, numWalk G r ab.1 ab.2 ^ 2 := Finset.sum_le_sum fun ab _ => fiber ab
    _ = moment G r := Fintype.sum_prod_type _

/-- The subwalk between weakly ordered positions, including both endpoints. -/
private def seg {m : ℕ} (w : WalkSeq G m) (s t : Fin (m+1)) (hst : s ≤ t) :
    WalkSeq G (t.val-s.val) :=
  ⟨fun i => w.val ⟨s.val+i.val, by omega⟩, fun i => w.property ⟨s.val+i.val, by omega⟩⟩

private theorem seg_first {m : ℕ} (w : WalkSeq G m) {s t : Fin (m+1)} (h : s ≤ t) :
    (seg w s t h).val 0 = w.val s := rfl

private theorem seg_last {m : ℕ} (w : WalkSeq G m) {s t : Fin (m+1)} (h : s ≤ t) :
    (seg w s t h).val (Fin.last (t.val-s.val)) = w.val t :=
  congrArg w.val (Fin.ext (by change s.val+(t.val-s.val) = t.val; omega))

private theorem agree_on_seg {m : ℕ} {p q : WalkSeq G m} {s t : Fin (m+1)} {hst : s ≤ t}
    (h : seg p s t hst = seg q s t hst) (u : Fin (m+1)) (hu : s ≤ u) (hv : u ≤ t) :
    p.val u = q.val u := by
  let i : Fin (t.val-s.val+1) := ⟨u.val-s.val, by omega⟩
  have hi : (⟨s.val+i.val, by dsimp only [i]; omega⟩ : Fin (m+1)) = u :=
    Fin.ext (by dsimp only [i]; omega)
  calc
    p.val u = (seg p s t hst).val i := congrArg p.val hi.symm
    _ = (seg q s t hst).val i := congrArg (fun w : WalkSeq G _ => w.val i) h
    _ = q.val u := congrArg q.val hi

private def backwards {m : ℕ} (w : WalkSeq G m) : WalkSeq G m :=
  ⟨fun i => w.val i.rev, fun i => by
    change G.Adj (w.val i.castSucc.rev) (w.val i.succ.rev)
    rw [Fin.rev_castSucc, Fin.rev_succ]; exact (w.property i.rev).symm⟩

private theorem backwards_inj {m : ℕ} : Function.Injective (backwards (G := G) (m := m)) := by
  intro p q h
  apply Subtype.ext; funext i
  simpa only [backwards, Fin.rev_rev] using congrArg (fun w : WalkSeq G m => w.val i.rev) h

private def code {D r : ℕ} (lab : ∀ v, G.neighborSet v ↪ Fin D) (w : WalkSeq G r) : Fin r → Fin D :=
  fun i => lab (w.val i.castSucc) ⟨w.val i.succ, w.property i⟩

private theorem recover {D : ℕ} (lab : ∀ v, G.neighborSet v ↪ Fin D) {a b x y : X}
    (hab : a = b) (hx : G.Adj a x) (hy : G.Adj b y) (h : lab a ⟨x,hx⟩ = lab b ⟨y,hy⟩) : x = y := by
  subst b; exact congrArg Subtype.val ((lab a).injective h)

private theorem determined {D r : ℕ} (lab : ∀ v, G.neighborSet v ↪ Fin D) {p q : WalkSeq G r}
    (h0 : p.val 0 = q.val 0) (hc : code lab p = code lab q) : p = q := by
  apply Subtype.ext; funext i
  exact Fin.induction h0 (fun j hj => recover lab hj (p.property j) (q.property j) (congrFun hc j)) i

/-- For a fixed interval, record the heavy segment and at most `D` choices for each
edge outside the segment. -/
private theorem fixed_count [Fintype X] {m M D : ℕ} (lab : ∀ v, G.neighborSet v ↪ Fin D)
    (i j : Fin (m+1)) (hij : i ≤ j) :
    Fintype.card {w : WalkSeq G m // M < numWalk G (j.val-i.val) (w.val i) (w.val j)} ≤
      Fintype.card (HeavySeq G (j.val-i.val) M) * D^(i.val+(m-j.val)) := by
  let B := {w : WalkSeq G m // M < numWalk G (j.val-i.val) (w.val i) (w.val j)}
  let T := HeavySeq G (j.val-i.val) M × (Fin i.val → Fin D) × (Fin (m-j.val) → Fin D)
  let left (w : WalkSeq G m) := seg w 0 i (Fin.zero_le _)
  let right (w : WalkSeq G m) := seg w j (Fin.last m) (Fin.le_last _)
  let pack (w : B) : T :=
    (⟨seg w.val i j hij, by simpa only [seg_first, seg_last] using w.property⟩,
     code lab (backwards (left w.val)), code lab (right w.val))
  have hinj : Function.Injective pack := by
    intro p q he
    have hm : seg p.val i j hij = seg q.val i j hij := congrArg (fun z : T => z.1.val) he
    have hl : left p.val = left q.val := by
      apply backwards_inj; apply determined lab
      · simpa only [backwards, Fin.rev_zero, left, seg_last] using agree_on_seg hm i le_rfl hij
      · exact congrArg (fun z : T => z.2.1) he
    have hr : right p.val = right q.val := by
      apply determined lab
      · simpa only [right, seg_first] using agree_on_seg hm j hij le_rfl
      · exact congrArg (fun z : T => z.2.2) he
    apply Subtype.ext; apply Subtype.ext; funext u
    by_cases hu : u ≤ i
    · exact agree_on_seg hl u (Fin.zero_le _) hu
    by_cases hv : u ≤ j
    · exact agree_on_seg hm u (le_of_not_ge hu) hv
    · exact agree_on_seg hr u (le_of_not_ge hv) (Fin.le_last _)
  simpa only [B, T, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_add] using
    Fintype.card_le_of_injective pack hinj

/-- All nonlight walks, not necessarily simple. -/
abbrev BadSeq [Fintype X] (G : SimpleGraph X) (k M : ℕ) :=
  {w : WalkSeq G (k+3) // ¬ IsLight G k M w}

private def FailsAt [Fintype X] (G : SimpleGraph X) (k M : ℕ) (ij : Fin (k+4) × Fin (k+4))
    (w : WalkSeq G (k+3)) : Prop := ij.1 < ij.2 ∧ ij.2.val-ij.1.val ≤ k+1 ∧
      M < numWalk G (ij.2.val-ij.1.val) (w.val ij.1) (w.val ij.2)

private theorem bad_union [Fintype X] (G : SimpleGraph X) (k M : ℕ) :
    Fintype.card (BadSeq G k M) ≤ ∑ ij, Fintype.card {w // FailsAt G k M ij w} := by
  have hex (p : BadSeq G k M) : ∃ ij, FailsAt G k M ij p.val := by
    have hp := p.property
    simp only [IsLight, not_forall, not_le] at hp
    obtain ⟨i,j,hij,hr,hh⟩ := hp
    exact ⟨(i,j),hij,hr,hh⟩
  choose idx hidx using hex
  let T := Σ ij, {w // FailsAt G k M ij w}
  let pack (w : BadSeq G k M) : T := ⟨idx w, w.val, hidx w⟩
  have hinj : Function.Injective pack := fun _ _ h => Subtype.ext (congrArg (fun z : T => z.2.val) h)
  simpa only [T, Fintype.card_sigma] using Fintype.card_le_of_injective pack hinj

/-- Union bound for paths spoiled by one of the tested intervals. -/
theorem bad_count [Fintype X] [DecidableRel G.Adj] (k M C D : ℕ)
    (hd : ∀ v, G.degree v ≤ D)
    (hm : ∀ r, 1 ≤ r → r ≤ k+1 → moment G r ≤ C * Fintype.card X * D^r) :
    M * Fintype.card (BadSeq G k M) ≤ (k+4)^2 * (C * Fintype.card X * D^(k+3)) := by
  let lab (v : X) : G.neighborSet v ↪ Fin D := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [G.card_neighborSet_eq_degree, Fintype.card_fin]; exact hd v))
  have one (ij : Fin (k+4) × Fin (k+4)) :
      M * Fintype.card {w // FailsAt G k M ij w} ≤ C * Fintype.card X * D^(k+3) := by
    rcases ij with ⟨i,j⟩
    by_cases h : i < j ∧ j.val-i.val ≤ k+1
    · have hsub : Fintype.card {w // FailsAt G k M (i,j) w} ≤ Fintype.card
          {w : WalkSeq G (k+3) // M < numWalk G (j.val-i.val) (w.val i) (w.val j)} :=
        Fintype.card_subtype_mono _ _ fun _ hw => hw.2.2
      have hc := hsub.trans (fixed_count lab i j h.1.le)
      have he := (heavy_moment G (j.val-i.val) M).trans (hm _ (by have := h.1; omega) h.2)
      calc
        _ ≤ M * (Fintype.card (HeavySeq G (j.val-i.val) M) * D^(i.val+(k+3-j.val))) :=
          Nat.mul_le_mul_left _ hc
        _ = M * Fintype.card (HeavySeq G (j.val-i.val) M) * D^(i.val+(k+3-j.val)) :=
          (mul_assoc ..).symm
        _ ≤ (C * Fintype.card X * D^(j.val-i.val)) * D^(i.val+(k+3-j.val)) := Nat.mul_le_mul_right _ he
        _ = _ := by rw [mul_assoc, ← pow_add, show j.val-i.val+(i.val+(k+3-j.val)) = k+3 by
                      have := h.1; omega]
    · have : IsEmpty {w // FailsAt G k M (i,j) w} := ⟨fun z => h ⟨z.property.1,z.property.2.1⟩⟩
      simp
  calc
    _ ≤ M * ∑ ij, Fintype.card {w // FailsAt G k M ij w} := Nat.mul_le_mul_left _ (bad_union G k M)
    _ = ∑ ij, M * Fintype.card {w // FailsAt G k M ij w} := Finset.mul_sum ..
    _ ≤ ∑ _ : Fin (k+4) × Fin (k+4), C * Fintype.card X * D^(k+3) := Finset.sum_le_sum fun ij _ => one ij
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                            nsmul_eq_mul, Nat.cast_id, pow_two]

/-- Every simple sequence survives unless it belongs to the union just counted. -/
theorem split_simple [Fintype X] (G : SimpleGraph X) (k M : ℕ) :
    Fintype.card (SimpleSeq G (k+3)) ≤ Fintype.card (Survivor G k M) + Fintype.card (BadSeq G k M) := by
  calc
    _ ≤ Fintype.card {w : WalkSeq G (k+3) // (Function.Injective w.val ∧ IsLight G k M w) ∨
          ¬ IsLight G k M w} := by
      apply Fintype.card_subtype_mono
      intro w hw
      by_cases h : IsLight G k M w
      · exact Or.inl ⟨hw,h⟩
      · exact Or.inr h
    _ ≤ _ := Fintype.card_subtype_or _ _

end Erdos571.LightPathCount
