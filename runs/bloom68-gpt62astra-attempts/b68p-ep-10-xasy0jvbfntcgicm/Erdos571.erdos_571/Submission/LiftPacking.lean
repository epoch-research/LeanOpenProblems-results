import Submission.Defs

/-! Counting paths discarded by a maximal packing. A clash means that the branch
pair agrees, or that a middle vertex agrees at a fixed position. Colors will
ensure that middle vertices at different positions cannot agree. -/

namespace Erdos571.Lifting

open Function

variable {X : Type} {G : SimpleGraph X}

/-- Count a fiber of an existential predicate by allowing a choice of witness. -/
private theorem card_exists_le {A I : Type} [Fintype I] (r : I → A → Prop)
    [Fintype {u : A // ∃ i, r i u}] [∀ i, Fintype {u : A // r i u}] :
    Fintype.card {u : A // ∃ i, r i u} ≤ ∑ i, Fintype.card {u : A // r i u} := by
  let T := Σ i, {u : A // r i u}
  let f (v : {u : A // ∃ i, r i u}) : T := ⟨v.property.choose, v.val, v.property.choose_spec⟩
  have hf : Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : T => z.2.val) h)
  simpa only [T, Fintype.card_sigma] using Fintype.card_le_of_injective f hf

/-- Restrict a walk to the interval `[s,t]` of its positions. -/
private def seg {m : ℕ} (w : WalkSeq G m) (s t : Fin (m+1)) (h : s ≤ t) :
    WalkSeq G (t.val-s.val) :=
  ⟨fun i => w.val ⟨s.val+i.val, by omega⟩, fun i => w.property ⟨s.val+i.val, by omega⟩⟩

private theorem seg_last {m : ℕ} (w : WalkSeq G m) {s t : Fin (m+1)} (h : s ≤ t) :
    (seg w s t h).val (Fin.last (t.val-s.val)) = w.val t :=
  congrArg w.val (Fin.ext (by change s.val+(t.val-s.val) = t.val; omega))

private abbrev Between (n : ℕ) (x y : X) :=
  {w : WalkSeq G n // w.val 0 = x ∧ w.val (Fin.last n) = y}

private def record {m : ℕ} (w : WalkSeq G m) (s t : Fin (m+1)) (hst : s ≤ t) {x y : X}
    (hx : w.val s = x) (hy : w.val t = y) : Between (G := G) (t.val-s.val) x y :=
  ⟨seg w s t hst, hx, (seg_last w hst).trans hy⟩

private theorem seg_agree {m : ℕ} {p q : WalkSeq G m} {s t : Fin (m+1)} {h : s ≤ t}
    (he : seg p s t h = seg q s t h) (u : Fin (m+1)) (hu : s ≤ u) (hv : u ≤ t) :
    p.val u = q.val u := by
  let i : Fin (t.val-s.val+1) := ⟨u.val-s.val, by omega⟩
  have hi : (⟨s.val+i.val, by dsimp only [i]; omega⟩ : Fin (m+1)) = u :=
    Fin.ext (by dsimp only [i]; omega)
  calc
    p.val u = (seg p s t h).val i := congrArg p.val hi.symm
    _ = (seg q s t h).val i := congrArg (fun w : WalkSeq G _ => w.val i) he
    _ = q.val u := congrArg q.val hi

/-- The branch positions and the middle positions in a full apex-to-apex path. -/
def lp (k : ℕ) : Fin (k+4) := ⟨1, by omega⟩
def rp (k : ℕ) : Fin (k+4) := ⟨k+2, by omega⟩
def mp {k : ℕ} (i : Fin k) : Fin (k+4) := ⟨i.val+2, by omega⟩

variable [Fintype X] {k M : ℕ} {col : X → Fin (k+4)} {a b : X}
local notation "P" => GoodSeq G k M col a b

abbrev node (p : P) : Fin (k+4) → X := p.val.val
abbrev branches (p : P) : X × X := (node p (lp k), node p (rp k))

theorem color_node (p : P) (i : Fin (k+4)) : col (node p i) = i := p.property.2.2.1 i

open scoped Classical in
/-- The two omitted positions outside the branch segment are already fixed. -/
private theorem branch_count (p : P) : Fintype.card {q : P // branches q = branches p} ≤ M := by
  have h : lp k < rp k := by change 1 < k+2; omega
  let B := {q : P // branches q = branches p}
  let T := Between (G := G) ((rp k).val-(lp k).val) (node p (lp k)) (node p (rp k))
  let enc (u : B) : T := record u.val.val (lp k) (rp k) h.le
    (congrArg Prod.fst u.property) (congrArg Prod.snd u.property)
  have hinj : Injective enc := by
    intro u v he
    have hs : seg u.val.val (lp k) (rp k) h.le = seg v.val.val (lp k) (rp k) h.le :=
      congrArg (fun t : T => t.val) he
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext i
    by_cases hl : i < lp k
    · have hi : i = 0 := Fin.ext (by change i.val < 1 at hl; change i.val = 0; omega)
      subst i; exact u.val.property.1.trans v.val.property.1.symm
    by_cases hr : rp k < i
    · have hi : i = Fin.last (k+3) := Fin.ext (by change k+2 < i.val at hr; change i.val = k+3; omega)
      subst i; exact u.val.property.2.1.trans v.val.property.2.1.symm
    exact seg_agree hs i (le_of_not_gt hl) (le_of_not_gt hr)
  exact (Fintype.card_le_of_injective enc hinj).trans (p.property.2.2.2 (lp k) (rp k) h (by change k+2-1 ≤ k+1; omega))

open scoped Classical in
/-- Cutting at a middle position gives a prefix and a suffix, *both* light. -/
private theorem mid_count (p : P) (i : Fin k) :
    Fintype.card {q : P // node q (mp i) = node p (mp i)} ≤ M^2 := by
  let t := mp i
  let z := Fin.last (k+3)
  let B := {q : P // node q t = node p t}
  let T₁ := Between (G := G) (t.val-(0 : Fin (k+4)).val) a (node p t)
  let T₂ := Between (G := G) (z.val-t.val) (node p t) b
  let enc (v : B) : T₁ × T₂ :=
    (record v.val.val 0 t (Fin.zero_le _) v.val.property.1 v.property,
     record v.val.val t z (Fin.le_last _) v.property v.val.property.2.1)
  have hinj : Injective enc := by
    intro u v he
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext j
    by_cases hj : j ≤ t
    · exact seg_agree (h := Fin.zero_le t) (congrArg (fun z : T₁ × T₂ => z.1.val) he) j (Fin.zero_le _) hj
    · exact seg_agree (h := Fin.le_last t) (congrArg (fun z : T₁ × T₂ => z.2.val) he) j (le_of_not_ge hj) (Fin.le_last _)
  have hl : Fintype.card T₁ ≤ M := by
    change numWalk G _ a (node p t) ≤ M
    simpa only [p.property.1] using p.property.2.2.2 0 t
      (by change 0 < i.val+2; omega) (by change i.val+2-0 ≤ k+1; omega)
  have hr : Fintype.card T₂ ≤ M := by
    change numWalk G _ (node p t) b ≤ M
    simpa only [z, p.property.2.1] using p.property.2.2.2 t z
      (by change i.val+2 < k+3; omega) (by change k+3-(i.val+2) ≤ k+1; omega)
  calc
    _ ≤ Fintype.card (T₁ × T₂) := Fintype.card_le_of_injective enc hinj
    _ = Fintype.card T₁ * Fintype.card T₂ := Fintype.card_prod ..
    _ ≤ M ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hl hr

/-- Reflexive clash relation; the closed clash neighborhood includes the path itself. -/
abbrev Clash (p q : P) : Prop := branches q = branches p ∨ ∃ i : Fin k, node q (mp i) = node p (mp i)

private theorem clash_symm {p q : P} (h : Clash p q) : Clash q p := by
  rcases h with h | ⟨i,h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨i,h.symm⟩

open scoped Classical in
private theorem clash_count (p : P) : Fintype.card {q : P // Clash p q} ≤ M + k*M^2 := by
  have hmid : Fintype.card {q : P // ∃ i : Fin k, node q (mp i) = node p (mp i)} ≤ k*M^2 := calc
    _ ≤ ∑ i : Fin k, Fintype.card {q : P // node q (mp i) = node p (mp i)} :=
      card_exists_le (fun (i : Fin k) (q : P) => node q (mp i) = node p (mp i))
    _ ≤ ∑ _ : Fin k, M^2 := Finset.sum_le_sum fun i _ => mid_count p i
    _ = _ := by simp
  exact (Fintype.card_subtype_or (fun q : P => branches q = branches p)
    (fun q : P => ∃ i : Fin k, node q (mp i) = node p (mp i))).trans (Nat.add_le_add (branch_count p) hmid)

/-- Maximum cardinality gives maximality, so the closed neighborhoods of the
packed paths cover the full type. -/
theorem packing (G : SimpleGraph X) (k M : ℕ) (col : X → Fin (k+4)) (a b : X) :
    ∃ S : Finset (GoodSeq G k M col a b),
      (S : Set (GoodSeq G k M col a b)).Pairwise (fun p q => ¬ Clash p q) ∧
      Fintype.card (GoodSeq G k M col a b) ≤ S.card * (M+k*M^2) := by
  classical
  let A := GoodSeq G k M col a b
  let ok (S : Finset A) := (S : Set A).Pairwise (fun p q => ¬ Clash p q)
  let U := Finset.univ.filter ok
  have h0 : ∅ ∈ U := by simp [U, ok]
  obtain ⟨S,hS,hmax⟩ := U.exists_max_image Finset.card ⟨_, h0⟩
  have hs : ok S := (Finset.mem_filter.mp hS).2
  have covers (q : A) : ∃ p : S, Clash p.val q := by
    by_contra hn
    have h (p : S) : ¬ Clash p.val q := fun hh => hn ⟨p, hh⟩
    have hq : q ∉ S := fun hm => h ⟨q,hm⟩ (Or.inl rfl)
    have hnew : ok (insert q S) := by
      dsimp only [ok]; rw [Finset.coe_insert]
      exact Set.Pairwise.insert_of_notMem hq hs fun p hp =>
        ⟨fun hh => h ⟨p,hp⟩ (clash_symm hh), h ⟨p,hp⟩⟩
    have hh := hmax (insert q S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩)
    rw [Finset.card_insert_of_notMem hq] at hh; omega
  let includePath (q : A) : {q : A // ∃ p : S, Clash p.val q} := ⟨q, covers q⟩
  refine ⟨S, hs, ?_⟩
  calc
    _ ≤ Fintype.card {q : A // ∃ p : S, Clash p.val q} :=
      Fintype.card_le_of_injective includePath (fun _ _ h => congrArg Subtype.val h)
    _ ≤ ∑ p : S, Fintype.card {q : A // Clash p.val q} :=
      card_exists_le (fun (p : S) (q : A) => Clash p.val q)
    _ ≤ ∑ _ : S, (M+k*M^2) := Finset.sum_le_sum fun p _ => clash_count p.val
    _ = _ := by simp

end Erdos571.Lifting
